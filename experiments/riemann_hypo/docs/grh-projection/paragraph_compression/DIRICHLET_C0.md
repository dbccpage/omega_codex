# Degree-zero displacement for Dirichlet zeros

**Statement.** For a rational coordinate $\sigma$, put $D(u,v)=(u-v)^2$ and let $Z(r)$ mean $r=0$. Then $Z(D(\sigma,1/2))$ holds exactly when $\sigma=1/2$. For a finite list of rationals, the sum of those squares vanishes exactly when every entry equals $1/2$. At the same modulus four, the nonprincipal and principal residue functions give different period sums, respectively $0$ and $2$.

**Holds On (Terms).** The Lean module uses `Init`, rational coordinates, supplied finite lists, and explicit integer-valued residue functions. Its `Record` takes either a list of coordinates or a choice of cycle model and a scale. Its input contains no Dirichlet character or evidence that a coordinate is the real part of a zero. The separate `residueSum q χ` reads the supplied function at $1,\ldots,q$.

**Discharges / Extends.** `total_zero_iff_all_on_line` proves the list statement, `no_uniform_positive_gap` rules out a positive rational lower bound on the whole right half-line, and `same_flags_do_not_determine_readout` proves that a decoder from the two retained flags cannot recover both cycle values. The reflected pair and the cycle example already appear in the earlier sources. [Earlier reflection control](PrimeMomentDisplacement.lean) · [Earlier recovery collision](ErrorPaidOnce.lean)

**Counterexamples / Excluded Scope.** The detector is evaluated on supplied rationals. The missing result concerns zeros of actual complex Dirichlet $L$-functions at every height.

countermodel: The multisets $\{1/2,1/2\}$ and $\{1/4,3/4\}$ are both reflection-invariant with mean $1/2$. Their squared-displacement totals are $0$ and $1/8$.

obstructs: Reflection and mean alone cannot force support on the line. The coordinate $3/4$ supplies a counterexample to the unrestricted scalar implication. Identifying it with the real part of a Dirichlet zero would require additional evidence.

countermodel: The two cycle models retain the same recovery and reversal flags and give $0$ and $-1$ at the geometric scale $16^{3/4}=8$.

obstructs: A function of those flags alone must return the same value on both inputs. The cycle readout uses the separately supplied choice of numerator.

**Lean / Rust / Receipt Pointers.** [Lean declarations](DirichletC0.lean) · [Historical nine-row DDC trace](dirichlet_c0_ddc_trace.jsonl) · [Finite work packet and three proposals](f2) · [Rust verifier](../../../../../code/rust/wdp/ddc/agent_contract.rs)

## Rational detector

Over $\mathbb Q$, a square vanishes exactly when its argument vanishes. Thus $D(\sigma,1/2)=0$ exactly at $1/2$, and $\sigma>1/2$ gives a strictly positive square. Every term of `totalSqDisp` is nonnegative, so a zero total forces each term to vanish. Reflecting any coordinate preserves its square, and permuting the list preserves the sum.

The lower-bound question in `no_uniform_positive_gap` asks whether a single positive rational threshold works for all rational coordinates $\sigma>1/2$, with cost measured by $D(\sigma,1/2)$. Given $\varepsilon>0$, take $\delta=\varepsilon/(\varepsilon+1)$. Then $0<\delta<1$, $\delta<\varepsilon$, and $D(1/2+\delta,1/2)=\delta^2<\varepsilon$.

## What each control reads

| Input | Checked readout | Lean declaration |
| --- | --- | --- |
| Two supplied pairs of rational coordinates | Total squared displacement $0$ and $1/8$ | `quantity_separates_both_controls` |
| Keep or drop the numerator $1-8/u$, with the same denominator $1-16/u$ at $u=8$ | $0$ and $-1$ | `cycle_readouts_at_eight` |
| The two identical flag records | Every decoder gives the same answer on both | `same_flags_do_not_determine_readout` |
| $\chi_4$ and the principal function on the same four residues | Period sums $0$ and $2$ | `same_modulus_residue_control` |
| Principal function modulo eight | Period sum $4$ | `principal_mod_eight_sum` |
| Principal functions modulo two and one | The former vanishes at $2$, the latter equals $1$ there | `principal_mod_two_euler_marker` |
| Rational factor at a single argument | $1-1/2\ne0$ | `finite_euler_factor_nonzero` |
| Gaussian integer $i$ | $i^2=-1$, $i^3=\bar i=-i\ne i$ | `conjugate_character_differs` |
| $\chi_4$ at the primes through $20$ | Unweighted sum $-1$ | `chi4_prime_sum_to_twenty` |
| Naturals $49,56$ | Truncated subtraction gives $0$, absolute difference gives $7$ | `truncated_sub_is_not_D` |

In the cycle example $u=16^s$. The $8$ is a scale at $s=3/4$. The modulus in the principal residue sum is a separate input. The Gaussian calculation is a calculation on one value. The analytic functional equation relates a character to its conjugate. Likewise, the factor at one rational argument gives no analytic Euler-product identity. The finite $\mathbb F_2$ packet below is a separate cochain example.

## Open arithmetic implication

For every integer $q\ge1$, complex Dirichlet character $\chi\bmod q$, and $\rho=\beta+it$ with $0<\beta<1$, the independent route still needs to deduce $(\beta-1/2)^2=0$ from $L(\rho,\chi)=0$. The comparison target includes both zeta statements, both strip statements, and right-half-plane nonvanishing with the principal-character exception at $s=1$. The zeta zero statement excludes $s=1$ and the negative even integers from its hypotheses. The separate laboratory continuum claim remains open. [Frozen endpoint types](../../../lean4/grh-compact/src/Statements.lean) · [Five endpoint declarations](../../../lean4/grh-compact/src/Main.lean) · [Recorded external replay](../../grh-replay.md) · [Laboratory status](../../CURRENT_STATUS.md)

One sufficient target is a bound for the von Mangoldt weighted sum. Set $\psi_\chi(x)=\sum_{n\le x}\Lambda(n)\chi(n)$ and let $\delta_\chi$ be one for a principal character and zero otherwise. For each fixed $\chi$ and every $\varepsilon>0$, prove
$$
\left|\psi_\chi(x)-\delta_\chi x\right|
   \le C_{\chi,\varepsilon}x^{1/2+\varepsilon}
$$
for all sufficiently large $x$. The single-character version for $\chi_4$ is already a research target. The unweighted sum through $20$ supplies no such bound.

To see the direction of the implication, partial summation of the Euler product gives, for $\Re s>1$,
$$
-\frac{L'(s,\chi)}{L(s,\chi)}-\delta_\chi\frac{s}{s-1}
  =s\int_1^\infty(\psi_\chi(x)-\delta_\chi x)x^{-s-1}\,dx .
$$
The proposed estimate makes the integral holomorphic on $\Re s>1/2$ by choosing $\varepsilon$ below the distance of a compact subset from that line. A zero of order $m$ in that half-plane would give a pole of $-L'/L$ with residue $-m$. The specified principal term accounts for the pole of $L$ at $1$. This analytic argument is conditional on the estimate. Reflection and the finite Euler factors for imprimitive characters are also needed to recover the full endpoint statements. The present module proves the finite results above.

## Reproduction

The module pins Lean 4.33.0. Run the following from the repository root. The control lines report `displacement 0 1/8 readouts 0 -1` and `truncatedNat 0 detector 7`. The file prints the dependencies of all 38 named theorems. Seven use no axioms, one uses `propext` and `Quot.sound`, and thirty use those two and `Classical.choice`.

```sh
packet=experiments/riemann_hypo/docs/grh-projection/paragraph_compression
(cd "$packet" && lean -DwarningAsError=true DirichletC0.lean)
```

The deposited trace has a nine-row hash chain ending in `11fdbed1caa000da961b6c043b01511d5c22fc8b4bbe883b17ced29652bc9e2d`. It records the author's proposed descent in row eight. The Rust gate independently processes the three proposals against the fixed binary packet. The residual $(1,0)$ has distance one from the image of $d^0$ and nonzero $d^1$ image. The `R` proposal leaves it open. The gate routes the analytic import and carrier-changing `D` proposal to `OracleNeeded`. None of the three receipts grants promotion. The row hashes bind the recorded text to its order. [Row hash encoding](../../../../../code/rust/wdp/ddc/ddc_trace.rs)

```bash
set -euo pipefail
packet=experiments/riemann_hypo/docs/grh-projection/paragraph_compression
(cd "$packet" && sha256sum -c <<'SUMS'
0f090f18f25a4440d81119fb7c8bc289738efeac1b4023aa78e7de04a10b3311  dirichlet_c0_ddc_trace.jsonl
57529137e21751eb588d1caf2ade4663e6429b3286bcbd7ca552673249a2ff7c  f2/work.json
SUMS
)
for proposal in residual import descent; do
  cargo run --quiet --locked --offline --manifest-path code/rust/Cargo.toml \
    -p engine_wdp --bin dda_gate -- verify --work-packet "$packet/f2/work.json" \
    --proposal "$packet/f2/proposal_$proposal.json" |
    jq -e --arg name "$proposal" '
      .authority_effect == "None" and .promotion_allowed == false and
      (if $name == "residual" then
         .gate_verdict == "Pass" and .gtoc_classification == "OpenObstruction" and
         .per_defect[0].phi == 1 and .per_defect[0].gamma == 1 and
         .per_defect[0].operation_laws_verified == true
       else
         .gate_verdict == "OracleNeeded" and .gtoc_classification == "OracleNeeded" and
         (.oracle_reason | startswith(if $name == "import" then "external import requested:"
                                     else "unlicensed carrier-changing operation D" end))
       end)'
done
```
