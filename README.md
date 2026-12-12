# Time-delay systems lab

An interactive, browser-based lab for teaching and researching **delay differential equations (DDEs)**. Type a system with delays, give it a history function, and follow it from simulation to characteristic roots, stability margins, stability charts, bifurcation diagrams and Lyapunov exponents.

It is a static web app: plain HTML, CSS and JavaScript with no build step, no dependencies and no server-side code. It runs from GitHub Pages, any static host, or straight from disk.

## Features

| View | What it shows |
|---|---|
| **Time series** | Solution with its history on [−τ<sub>max</sub>, 0], phase portraits including x(t) vs x(t−τ), a rotatable 3D delay embedding, and a classification (equilibrium, damped, periodic, aperiodic) |
| **Spectrum & margins** | Equilibria, linearization matrices A and B<sub>k</sub>, the characteristic equation, rightmost characteristic roots, one-parameter stability-margin scans (Hopf vs real crossings, ω, period, delay margin) and root loci |
| **Stability chart** | Two-parameter map coloured by the spectral abscissa, with the Re λ = 0 boundary (D-subdivision). Click to move the parameters |
| **Bifurcation** | Brute-force orbit diagram (maxima/minima of the attractor), equilibrium branch with stability and Hopf points, and an optional largest-Lyapunov-exponent curve |
| **Lyapunov & spectra** | Leading Lyapunov exponents, Kaplan–Yorke dimension, convergence plot, and an FFT power spectrum compared with the Hopf frequency ω/2π |
| **Theory notes** | A short primer and reading list |

Eight presets come with teaching notes: Mackey–Glass, Hutchinson (delayed logistic), the linear Hayes equation, a delayed oscillator with stability switches, Ikeda, a two-delay system, delayed predator–prey and delayed gene auto-repression.

## Writing a model

```
Equations (one per line):
x' = beta*x(t-tau)/(1 + x(t-tau)^n) - gamma*x

Parameters (name = value [min, max]):
beta = 0.2 [0, 0.5]
gamma = 0.1 [0.01, 0.3]
n = 10 [1, 20]
tau = 17 [0, 40]

History for t <= 0:
x = 0.5
```

- Derivatives can be written `x' = …` or `dx/dt = …`. Several equations and several delays are allowed.
- Delayed values are written `x(t - delay)`, where `delay` is a constant expression of parameters, e.g. `y(t - tau1 - tau2)`.
- Supported: `+ - * / ^`, `sin cos tan exp log ln log10 sqrt abs tanh sinh cosh atan asin acos atan2 min max pow sign floor H` (Heaviside), constants `pi` and `e`, and `t` for non-autonomous terms.
- Each parameter becomes a slider; the optional `[min, max]` sets its range.
- Press **Ctrl+Enter** (or **⌘+Enter**) to apply.

Not supported: state-dependent delays, distributed (integral) delays and neutral equations. Equilibria and spectra need an autonomous system (no explicit `t`).

## Numerical methods

- **Simulation:** fixed-step classical RK4 (the method of steps), with cubic Hermite interpolation of a ring buffer for delayed values. The step is capped at the smallest positive delay.
- **Equilibria:** damped Newton iteration from several seed points.
- **Linearization:** central finite differences.
- **Characteristic roots:** pseudospectral (Chebyshev) discretization of the infinitesimal generator (Breda, Maset & Vermiglio, 2005). The eigenvalues come from balancing, Householder reduction to Hessenberg form and the Francis double-shift QR iteration (Golub & Van Loan), and the leading roots are refined by Newton's method on det Δ(λ).
- **Margins and charts:** continuation of the equilibrium, then bisection on the spectral abscissa.
- **Bifurcation diagrams:** brute-force parameter sweep with optional warm start. Unstable periodic orbits are not computed; DDE-BIFTOOL does that.
- **Lyapunov exponents:** Benettin's method with Gram–Schmidt re-orthonormalization of separation vectors over the whole discretized history.

The implementation was checked against known results. The Hutchinson Hopf point is at rτ = π/2 with ω = r. The Hayes delay margin τ* = arccos(−a/b)/√(b²−a²) is matched (1.35102 for a = −0.5, b = −1.5). The stability-switch frequencies of the delayed oscillator agree with the analytic ones. Mackey–Glass at τ = 17 gives a Kaplan–Yorke dimension of about 2.1.

## Run locally

Open `index.html` in a browser. Everything works from `file://` except offline caching, which needs a web server:

```bash
python3 -m http.server 8000
# then open http://localhost:8000
```

## Publish on GitHub Pages

1. Create a new repository on GitHub, e.g. `time-delay-lab`.
2. Push this folder:
   ```bash
   git init
   git add .
   git commit -m "Initial commit"
   git branch -M main
   git remote add origin https://github.com/<your-user>/time-delay-lab.git
   git push -u origin main
   ```
3. In the repository, go to **Settings → Pages** and set **Source** to **GitHub Actions**. The included workflow (`.github/workflows/pages.yml`) deploys on every push to `main`.
   - Alternatively, choose **Deploy from a branch**, `main`, folder `/ (root)`. No workflow is needed then, and you can delete `.github/`.
4. The app goes live at `https://<your-user>.github.io/time-delay-lab/`.

## Install as an app / offline use

When served over HTTPS, as on GitHub Pages, the app has a web manifest and a service worker. Browsers can **install** it (Chrome or Edge: the install icon in the address bar; iOS Safari: Share → Add to Home Screen), and it keeps working offline after the first visit. After changing any file, bump `VERSION` in `sw.js` so returning visitors get the update.

The Geist fonts load from Google Fonts. Offline, the app falls back to the system font.

## Project layout

```
index.html              Page structure and text content
css/style.css           Styles (light and dark themes)
js/app.js               Parser, DDE solver, eigenvalue solver, plots and UI
assets/icon.svg         App icon
manifest.webmanifest    Install metadata
sw.js                   Offline cache (service worker)
.nojekyll               Tells GitHub Pages to serve files as-is
.github/workflows/      GitHub Pages deployment
```

## References

- J. K. Hale & S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*, Springer, 1993.
- H. Smith, *An Introduction to Delay Differential Equations with Applications to the Life Sciences*, Springer, 2011.
- T. Erneux, *Applied Delay Differential Equations*, Springer, 2009.
- W. Michiels & S.-I. Niculescu, *Stability, Control, and Computation for Time-Delay Systems*, SIAM, 2014.
- M. C. Mackey & L. Glass, Oscillation and chaos in physiological control systems, *Science* 197 (1977).
- J. D. Farmer, Chaotic attractors of an infinite-dimensional dynamical system, *Physica D* 4 (1982).
- D. Breda, S. Maset & R. Vermiglio, Pseudospectral differencing methods for characteristic roots of delay differential equations, *SIAM J. Sci. Comput.* 27 (2005).
- G. H. Golub & C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press, 2013.
- K. Engelborghs, T. Luzyanina & D. Roose, Numerical bifurcation analysis of delay differential equations using DDE-BIFTOOL, *ACM TOMS* 28 (2002).

## License

MIT. See [LICENSE](LICENSE). Edit the copyright line to your name or institution.

All code in this repository was written for this project and contains no third-party code. The numerical methods are standard published algorithms, cited above.
