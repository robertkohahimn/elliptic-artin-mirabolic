# An Affine Mirabolic Fixed-Field Sieve for the Non-CM Elliptic Artin Conjecture

**Author:** Minh Khoa Pham (`Independent researcher`) · **License:** CC BY 4.0  
**Preprint:** [`hexagon:2612.05278v1`](https://hexagonmath.org/abs/2612.05278)  
**Series Companion:** [`hexagon:2612.05006v1`](https://hexagonmath.org/abs/2612.05006) ([`koblitz-mirabolic-sieve`](https://github.com/robertkohahimn/koblitz-mirabolic-sieve))

## Headline Results (Pure Dedekind-Zeta ERH — Zero Artin Holomorphy, Zero Symmetric-Power RH)
1. **Optimal Affine Mirabolic Identity & Exact Mackey Spectral Floor (Theorem 1.1):** On $G_{\ell,1}^{\mathrm{aff}} = \mathbb{F}_\ell^2 \rtimes \mathrm{GL}_2(\mathbb{F}_\ell)$, a four-term pure-Dedekind identity cancels $|G_{\ell,1}^{\mathrm{aff}}|$ and the translation-field term $K_\ell$ identically, collapsing the Chebotarev $\ell^1$-weight from Serre's $\ell^4$ (and GRH+AHC's $\ell^2$) down to $W_1^{\mathrm{opt}}(\ell) = 2\ell + 1 + 2/\ell$. Exact Mackey classification of $\widehat{G_{\ell,1}^{\mathrm{aff}}}$ proves that for every prime $\ell \ge 2$, the spectral excess over the information-theoretic floor $\|\mathbf{1}_{\mathcal{C}_{\ell,1}^{\mathrm{aff}}}\|_{A(G_{\ell,1}^{\mathrm{aff}})}$ equals $4\ell\,\delta_1(\ell) < 4/(\ell - 1) \to 0$ (even against GRH+AHC). A general rank-$r$ six-term identity handles both cyclic and non-cyclic $(\mathbb{Z}/\ell\mathbb{Z})^2$ torsion with weight $W_r^{\mathrm{opt}}(\ell) = 2\ell^r + 2\ell + 1 + (2\ell + 2)/\ell^r$.
2. **Composite Level of Distribution $\theta = 1/4$ (Theorem 1.2):** Via Bashmakov–Ribet adelic entanglement and Deuring cyclic induction at $M_{E,P}$, the rank-$1$ index sequence $\{I_P(p)\}_{p \le x}$ satisfies level of distribution $\theta = 1/4$, lifting Serre's $\theta = 1/10$ and GRH+AHC's $\theta = 1/6$ under pure Dedekind-zeta ERH alone.
3. **Exact Non-CM Lang–Trotter Asymptotic for All Ranks $r \ge 7$ (Theorem 1.3):** Smashes Gupta–Murty's 36-year *Invent. Math.* GRH record ($r \ge 18$) by eleven full ranks — and surpasses even bridged GRH+AHC ($r \ge 10$ exact, $r \ge 9$ positive density) without AHC — proving
   $$\pi_{E,\Gamma}(x) = C_{E,\Gamma}\operatorname{Li}(x) + O_{E,\Gamma}\!\left(\frac{x}{(\log x)^{r+1}\log\log x}\right) \qquad (r \ge 7),$$
   together with the exact asymptotic for every fixed reduction index $I_\Gamma(p) = m \ge 1$.
4. **Full-Density Near-Primitive Index Hierarchy for Low Ranks $1 \le r \le 6$ (Theorem 1.4):** At $100\%$ full Lang–Trotter density $(C_{E,\Gamma} - o(1))\operatorname{Li}(x)$, establishes $\Omega(I_P(p)) \le 2$ ($P_2$) for classical single-point Lang–Trotter $r = 1$ (smashing GRH $P_6$ and bridged GRH+AHC $P_3$), full-density $P_2$ for $r = 2$ (with semiprime factors trapped in $x^{1/4 \pm o(1)}$), and full-density $P_1$ (exact generation or single prime index) for $r \in \{3, 4, 5, 6\}$, alongside a sharp spectral-floor barrier analysis at $r = 6$.
5. **Bashmakov–Ribet Entanglement & Positivity Criterion (Theorem 1.5):** Exact adelic Kummer entanglement level $M_{E,\Gamma}$ and necessary-and-sufficient criterion for $C_{E,\Gamma} > 0$.

## Repository Layout & Verification
- `main.tex` — Complete, self-contained, pure-ASCII `amsart` manuscript.
- `anc/verify_elliptic_artin_mirabolic.py` — Pure standard-library Python verification suite (**49,279 checks, 0 failures**, including 35-digit certified zeta-accelerated Euler products and direct group-element Mackey + Parseval checks). Run: `python3 anc/verify_elliptic_artin_mirabolic.py`
- `lean/EllipticArtinMirabolic.lean` & `lean/lean-toolchain` — Standalone core Lean 4.33.1 formalization (**28 audited theorems**, zero `sorry`, zero external imports, standard axioms only). Run: `cd lean && lean EllipticArtinMirabolic.lean`
- `hexagon_draft.json` — Hexagon API submission metadata.
