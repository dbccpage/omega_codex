# Total perturbation inequality for finite Weil Gram matrices

**AuthorityEffect:** None  
**Packet:** RH-PATH-A-ARITH / RH-CERT-LADDER  
**Status:** CONDITIONAL ANALYTIC INEQUALITY; no validated numerical certificate.

**PR #204 withdrawal.** The former decimal bounds for M4, arithmetic, poles,
and a positive exact minimum eigenvalue were not derived from the supplied
computations. The conclusion that the finite certificate was complete is
withdrawn. The inequality below is valid only when every named error is
proved for the same basis, parameters, and computed matrix.

## 1. Exact objects and polarization

Fix an integer N≥2. Let ψ_1,...,ψ_d be real even generators supported in
[-log N/2,log N/2], with regularity sufficient for the C_c² explicit formula.
For a real vector b set
\[
 g_b=\sum_j b_j\psi_j,\qquad F_b=g_b*g_b,\qquad q(b)=W_N(F_b).
\]
W_N is linear in F, while q is quadratic in b. Define the exact symmetric
matrix G by q(b)=bᵀGb. For
\(\mathcal B=\{e_j\}\cup\{e_j+e_k:j<k\}\),
\[
 G_{jj}=q(e_j),\qquad
 G_{jk}=\tfrac12[q(e_j+e_k)-q(e_j)-q(e_k)].
\]
The former notation W(e_j) was not evaluation of W on an admissible test
function until this generator-to-convolution map was specified.

For each b in B let q_num(b) be a particular real-valued numerical output
and assume a proved bound |q(b)−q_num(b)|≤E. Let G_tilde be the result of
**exact real** polarization of these q_num values. Each diagonal error is
at most E and each off-diagonal error is at most 3E/2, so
\[
 \|G-G_{\rm tilde}\|_\infty\le E+(d-1)3E/2=c_\star E,
 \qquad c_\star=(3d-1)/2.
\]
Symmetry gives ||E_mat||₁=||E_mat||∞ and
||E_mat||₂≤sqrt(||E_mat||₁||E_mat||∞), hence the same operator-norm bound.
This is the analytic row-sum argument; the Lean natural-number identity
alone does not encode it.

## 2. Complete directional error budget

In the fixed convention,
\[
 q(b)=2\left(\int g_b(x)e^{x/2}dx\right)^2
      -2\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt n}F_b(\log n)
      +\frac1\pi\int_0^\infty\varphi_b(t)\Psi(t)dt.
\]
The factor 2 in the even arithmetic sum is essential. The pole transform
here is a Laplace evaluation, not the unweighted Fourier value at zero.
A sufficient choice of E, after all directional bounds below are proved
uniformly over the **entire finite polarization set**, is
\[
 E=\Delta_{\rm quad}+\Delta_{\rm tail}
       +\Delta_{\rm eval}+\Delta_{\rm arith}+\Delta_{\rm poles}.
\]
Each symbol must bound an actual error, not a declared tuning allowance:

- **Quadrature:** if f_b(t)=φ_b(t)Ψ(t) is C⁴ and a proved M4 bounds
  sup_[0,T0]|f_b⁽⁴⁾| for every b, composite Simpson with an even panel count
  and h_t=T0/n_t gives Δ_quad≤T0 h_t⁴ M4/(180π). This bounds Simpson on
  exact sample values. A maximum of sampled fourth differences is not M4.
- **Tail:** if |φ_b(t)|≤K_tail t⁻⁸ and |Ψ(t)|≤log t+C0 for all t≥T0,
  then direct integration gives
  \[
   \Delta_{\rm tail}\le\frac{K_{\rm tail}}\pi
    \left(\frac{\log T_0+C_0}{7T_0^7}+\frac1{49T_0^7}\right).
  \]
  For T0≥1 the analytic global bound in `t_continuity_modulus.md` §4
  permits C0=6+log3. A sharper C0=2 requires a separate proof on its exact
  range. K_tail must be proved for the declared basis and directions.
- **Sample evaluation and summation:** Δ_eval bounds errors in all spectral
  sample values, special-function evaluation, Simpson weights, summation,
  and any numerical scaling. The analytic Simpson remainder does not
  include these errors automatically.
- **Arithmetic:** Δ_arith encloses the complete finite sum, including both
  arguments log n, transcendental coefficients Λ(n)/sqrt n, evaluation of
  F_b, and summation/rounding. An argument-width bound alone omits errors
  in the coefficients and evaluated polynomial pieces. An interval argument
  contributes Lip(F_b) times its maximal distance from the evaluated point,
  not automatically half its width. A valid general estimate is
  ||F_b'||∞≤||g_b'||∞||g_b||₁. Signed coefficient sums cannot replace
  absolute-value bounds uniformly.
- **Poles:** Δ_poles encloses both the Laplace integral (or a proved closed
  formula for it) and its squaring, including constants and rounding. A
  hand-specified decimal interval is not an evaluated enclosure.

## 3. Assembly and eigenvalue computation are additional errors

Let G_num be a real symmetric matrix represented by the stored floating
entries. Bound the actual polarization/assembly rounding by
\(\|G_{\rm num}-G_{\rm tilde}\|_2\le\Delta_{\rm asm}\).
If implementation outputs a nonsymmetric matrix, a declared symmetric
representative and the cost of that replacement are required.

Let λ_hat be the reported approximate eigenvalue and obtain a validated
bound λ_min(G_num)≥λ_hat−Δ_eig (or a validated lower bound directly, such
as by an interval positive-definiteness check). An unqualified call to a
floating eigensolver is not a proof that Δ_eig=0. The Rayleigh variational
inequality then gives
\[
 \boxed{\lambda_{\min}(G)\ge
 \lambda_{\rm hat}-\Delta_{\rm eig}-\Delta_{\rm asm}
 -c_\star(\Delta_{\rm quad}+\Delta_{\rm tail}+\Delta_{\rm eval}
                   +\Delta_{\rm arith}+\Delta_{\rm poles})}.
\]
A positive right-hand side, with every bound proved on these exact objects,
would certify this finite matrix only. It supplies no all-dimension,
full-slice, normalized continuum-infimum, or RH conclusion.

## 4. Withdrawn numerical application and remaining obligations

The earlier application used M4=3897.9218, Δ_arith=2.0e−14,
Δ_poles=1.1e−14, and concluded λ_min(G_exact)≥5.70e−8 at N=16, d=4.
**Those certificate claims are withdrawn.** No replacement certified
numerical lower bound is asserted by this proof edit. In particular the
previous total error budget omitted validated sample evaluation, assembly,
and eigenvalue errors, and did not prove the quoted component enclosures.

CP-02 must supply an actual continuum fourth-derivative majorant. CP-03
must supply computed interval arithmetic and pole values, and the ladder
must incorporate the remaining error terms above. Historical C045/C046/
C051 outputs remain historical computational records, not proofs of these
obligations. The symbolic inequality is preserved; its numerical premises
remain unproved unless separately evidenced in a new reviewed receipt.
