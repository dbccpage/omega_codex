# MUSE-004 Campaign B — bounded-degree coboundary expanders vs PO quotient observability

AuthorityEffect: None. Zero hype. Labels: **VERIFIED** (proved/computed here, exact scope stated),
**RECOVERED** (read from source text; proof not independently verified), **CONDITIONAL**
(holds under stated hypotheses not discharged here), **SUPPLIED** (general/task-supplied, not in source).

This directory includes [the dependency DAG](dag_campaignB.json),
[`controls_b.py`](controls_b.py) (79 exact checks, exit 0), and
[`CampaignB.lean`](CampaignB.lean) (Init-only, exit 0 on 4.35.0 and the
repository pin 4.33.0). The printed dependencies are
`propext`, `Classical.choice`, and `Quot.sound`. The PDF and extraction
were kept in the campaign working directory.

## 1. External definitions recovered (RECOVERED)

Source fetched 2026-12-11: `openai/math@231fff3…/preprints/Bounded-degree-coboundary-expanders-in-every-dimension-September-24-2026/paper.pdf`
(sha256 `a1d15871…e4530`, 14 pp., 736 pdftotext lines). No fence needed; overview.tex entry 177 not used.

- **Coefficients: 𝔽₂ only.** All chains/cochains over 𝔽₂ unless specified. A real-coefficient
  version is *not* in this paper (SUPPLIED analogue: replace weighted Hamming norm by
  weighted ℓ¹ norm `Σ wᵢ(σ)|f(σ)|`; constants then depend on that choice — §3, RP² control
  shows 𝔽₂ vs ℚ expansion genuinely differ).
- **Weights/norm (1.1):** `Y` finite pure `s`-dimensional, `Y⁽ⁱ⁾` = faces with `i+1` vertices,
  `wᵢʸ(σ) = #{τ∈Y⁽ˢ⁾: σ⊆τ} / (C(s+1,i+1)·|Y⁽ˢ⁾|)`, `‖f‖_{Y,i} = Σ_{f(σ)≠0} wᵢʸ(σ)`.
  Normalized: `Σ_σ wᵢ(σ)=1`; equivalently sample a top face uniformly, then an `i`-face of it
  uniformly, `‖f‖` = probability `f≠0` there. This is **weighted Hamming**, not counting ℓ¹.
  Counting ℓ¹ differs by the per-degree weight scale; with bounded vertex degree each
  `i`-face lies in between 1 (purity) and `D` top faces, so weights are comparable to
  `1/|Y⁽ⁱ⁾|` up to factors depending on `s,i,D` (DERIVED here from (1.1); the paper's own
  skeleton comparison is (5.4)–(5.5), §5.3).
- **Coboundary/cocycles/coboundaries:** `(δᵢf)(τ)=Σ_{σ⊂τ,|σ|=i+1} f(σ)` in 𝔽₂;
  `Zⁱ(Y)=ker δᵢ`, `Bⁱ(Y)=im δ_{i−1}`, with **`B⁰` = constant functions** (reduced convention);
  `dist_{Y,i}(f,A)=min_{a∈A}‖f−a‖_{Y,i}`; `Hⁱ=Zⁱ/Bⁱ`.
- **Coboundary expansion (1.2):** `‖δᵢf‖_{X,i+1} ≥ ε·dist_{X,i}(f,Bⁱ(X))`.
  Paper's own obstruction note: `f∈Zⁱ∖Bⁱ` has `δf=0`, `dist>0`, so expansion **requires
  `Hⁱ=0`** (reduced at `i=0`); an inequality against `Zⁱ` alone allows nonzero cohomology.
- **Cosystolic:** paper uses only the distance-to-cocycles part, (5.1):
  `‖δᵢf‖_{Y,i+1} ≥ η·dist_{Y,i}(f,Zⁱ(Y))` (`0≤i<n−1`), citing Oppenheim–Valentiner-Branth
  [23, Thm 1.2] for `(n−1)`-skeleta of finite `n`-dimensional `n`-classical KMS complexes over
  `𝔽_q`. It states explicitly it does **not** need "the additional lower bound on nontrivial
  cosystoles". The full cosystolic definition (that systole bound) is therefore **not recovered**
  from this paper; any precise systole statement here would be SUPPLIED.
- **Main theorem (Thm 1.1, exact):** for every integer `d≥3` there exist `D<∞`, `ε>0`, and
  finite connected pure `d`-dimensional simplicial complexes `X_m` with `|X_m⁽⁰⁾|→∞`, every
  vertex in at most `D` faces of dimension `d`, and for every `f∈Cⁱ(X_m;𝔽₂)`,
  `‖δᵢf‖ ≥ ε·dist(f,Bⁱ(X_m))` for `0≤i<d`; constants independent of `m,i,f`.
  (With graph and 2-dimensional cases, abstract claims every positive dimension.)
- **Bounded-degree family:** `n=2d`, `N=2d+1`, `q` a sufficiently large odd prime (depending
  only on `N`), `k=𝔽_q`, `R=k[t]`, `U≤SL_N(R)` preimage of upper unitriangular group at `t=0`,
  `Hᵢ=⟨xⱼ:j≠i⟩` with `xᵢ=e_{i,i+1}(1)`, `x₀=e_{N,1}(t)`; `G_m=U/Γ_N(m)`,
  `T_m=CC(G_m;(Hᵢ))` (coset complex), `X_m=skel_d T_m`, `m≥2`. Degree/growth (§5.2):
  `M=q^{C(N,2)}`, every vertex in exactly `M` chambers of `T_m`,
  `D=M·C(N−1,d)`, `|X_m⁽⁰⁾|≥Nq^m/M→∞`. Final constant `ε=η/M` (§5.3).
- **Segments/DAG:** [`dag_campaignB.json`](dag_campaignB.json). §1 definitions+Thm 1.1; §2 congruence
  complexes; §3 infinite coset complex `L`, reduced `H̃ⱼ(L;𝔽₂)=0` (`j<n−1`) via affine twin
  building/codistance filtration; §4 cohomology vanishing for finite quotients (Morrow [21],
  Iwasa [10], odd-index transfer, odd-order averaging); §5 KMS quantitative input (5.1) +
  degree/growth + skeleton weight comparison ⇒ Thm 1.1. **All proof segments are RECOVERED
  text, not verified by this campaign.** (5.1) is EXTERNAL-CITED.

## 2. PO source recovered (RECOVERED)

`dbccpage/omega_codex`, `atlas/papers/003_projection_obstruction/010_projection_obstruction/`
listed via GitHub connector (main file `projection_obstruction.md`, 284932 bytes, blob
`92a09d77…`); §7.7 text read from the survey copy `~/workspace/po_muse004/survey/po_manuscript.md`
lines 3137–3188, cross-checked against `search_code` fragments of the same blob
("Theorem 7.9 (augmented quotient observability)", `ℓ:C¹→Y`, `ℓB=0`). No 429.

§7.7: finite real `C⁰—d₀→C¹—d₁→C²`, `d₁d₀=0`, `B=im d₀`, `Φ(ω)=dist(ω,B)`,
`ℓ:C¹→Y` linear into finite-dimensional normed `Y`, **`ℓB=0` required**.
**Thm 7.9:** `[ω]↦(d₁ω,ℓω)` injective on `C¹/B` ⟺ induced `ℓ` injective on
`H¹=ker d₁/B` ⟺ ∃ finite `K`: `Φ(ω)≤K(‖d₁ω‖+‖ℓω‖)` ∀ω. Proof in PO: kernel =
classes in `ker d₁∩ker ℓ`; injective linear map from finite-dimensional quotient has bounded
inverse; converse by zero-report classes. Explicit-constant route: lifts `R,S` with
`ω−Rd₁ω−Sℓω∈B` give `Φ≤‖R‖‖d₁ω‖+‖S‖‖ℓω‖`; lift norms need not be uniform across a family.
PO's own non-uniform example: `(b,x,y)`, `B=ℝ(1,0,0)`, `d_{1,n}=x/n`, `ℓ=y`, `Φ=|x|+|y|`,
injective every `n`, best `K=n`. PO's positive example: direct sums of `N` blocks
`d₁(b,x,y)=x`, `ℓ(b,x,y)=y`, sum norms, `Φ=‖d₁ω‖₁+‖ℓω‖₁`, **`K=1` ∀N, `dim H¹=N`**;
PO itself fences it: "explicit linear-complex family; it does not supply a geometric
projection-to-cochain adapter."

## 3. Augmented constant `h_{k,ℓ}` — analysis (VERIFIED parts labelled)

Definition (this campaign): `h_{k,ℓ} = inf_{ω∉Bᵏ} (‖dω‖+‖ℓω‖)/dist(ω,Bᵏ)`, with
`ℓBᵏ=0`, `dBᵏ=0` (i.e. `d²=0`) so numerator and denominator are quotient quantities.
If `Φ≡0` (quotient zero) the infimum is over the empty set: read `h=+∞`; the `K`-bound
holds trivially. With the paper's norms and coefficients, `h_{k,0}` is
the optimal expansion constant at degree `k`. The ε in (1.2) provides
a lower bound on it.

**Positivity ⟺ uniform quotient observability (VERIFIED, Lean).**
`CampaignB.pos_h_iff_finite_K`: for abstract `Φ,num:α→ℚ` with only nonnegativity hypotheses,
`(∃h>0, ∀x, h·Φx≤num x) ⟺ (∃K, ∀x, Φx≤K·num x)`. So `h>0` (as a uniform inequality) and
finite `K` are the same statement with `K=1/h`, `h=1/K` (the `K≤0` case forces `Φ≡0`).
No triangle/homogeneity/definiteness is needed for *this* equivalence; those axioms are what
make `Φ` a quotient norm and `num` a quotient seminorm in applications and are CONDITIONAL
hypotheses there, not proved in Lean. Also VERIFIED in Lean: bound ⇒ kernel condition
(`bound_implies_kernel`); `‖dω‖+‖ℓω‖=0⟺` both vanish (`aug_eq_zero_iff`); lift estimate
`Φ≤r‖dω‖+s‖ℓω‖` ⇒ `K=max r s` (`lift_bound`); one invisible class (`Φx>0`, report `0`)
kills every `h>0` (`invisible_kills_h`).

**Single complex vs family (CONDITIONAL — compactness not in Lean).**
For one finite-dimensional complex with `Φ` the quotient norm and `num` a seminorm factoring
through `Cᵏ/Bᵏ`: kernel condition (`num ω=0⇒Φ(ω)=0`, i.e. `ℓ` injective on `Hᵏ` given
`d²=0,ℓB=0`) makes `num` a *norm* on the finite-dimensional quotient; all norms there are
equivalent (unit sphere compact), so `h_{k,ℓ}>0` automatically. Conversely `h>0⇒` kernel
(VERIFIED above). Hence per-complex: `h>0 ⟺` kernel condition — this is PO Thm 7.9's content,
and its compactness/bounded-inverse step is **not** mechanized here. Over 𝔽₂ the same
per-complex automaticity is even more elementary (finitely many `f`, min of finitely many
positive ratios, given `Hᵏ=0`). **Uniformity across a family, `inf_m h^{(m)}>0`, is the entire
content** in both settings, and it does not follow from per-member positivity:
VERIFIED counterexample family (Python exact `h_n=1/n`, `n=1..8`, formula all `n`;
Lean `numBlock_kernel`, `numBlock_bound` with `K=n`, `no_uniform_h`): `(b,x,y)`,
`d_{1,n}=x/n`, `ℓ=y` (equivalently `d₁=x`, `ℓ_n=y/n`): kernel holds and `K=n` finite every
`n`, but no uniform `h>0`. Geometric-weight variant VERIFIED: `N` blocks,
`ℓ_j=2^{−j}y_j` gives `h_N=2^{−(N−1)}` exactly (witness last block + coordinatewise lower bound).

## 4. Python exact controls (VERIFIED, `fractions` only, 79 checks, exit 0)

Unnormalized ℓ¹ norms unless stated; `dist` to `Bᵏ` by exact subset-interpolation enumeration
(tiny dims) or dual-witness certificates (torus); `h` exact by dual-vertex + LP-vertex
enumeration over ℚ where stated exact, else exact bounds labelled.

| complex | degree | result |
|---|---|---|
| triangle cycle C₃ (unfilled) | k=1, ℓ=sum | `h=1` exact; `Φ(ω)=|Σω|` |
| triangle cycle | k=1, no ℓ | `h=0` exact (`H¹≠0`, cocycle invisible) |
| triangle cycle | k=0, B⁰=constants | `h₀=2` exact |
| square cycle C₄ (unfilled) | k=1, ℓ=sum / no ℓ | `h=1` / `h=0` exact |
| square cycle | k=0 | `h₀=1` exact |
| filled triangle (2-simplex), d₁=[1,1,1] | k=1, no ℓ | `H¹=0`, `h=1` exact (δ-expansion holds) |
| torus grid 2×2 (cellular, multiedges) | k=1, ℓ=(Σ_horiz,Σ_vert) | `dim H¹=2`; `1/3 ≤ h ≤ 1` (lift `K≤3`, `‖R‖=3,‖S‖=1`; candidate ratio 1). **Bounds, not exact.** |
| torus grid 3×3 | k=1, same ℓ | `dim H¹=2`; `3/16 ≤ h ≤ 1` (lift `K≤16/3`). **Bounds, not exact.** |
| torus 2×2/3×3 | k=1, no ℓ or one-component ℓ | `h=0` exact (constant horiz/vert cocycle, `dist=n²` by dual certificate) |
| direct sum N=1..4 blocks | k=1 | `dim H¹=N`, `Φ=Σ|x_j|+|y_j|=‖d₁ω‖₁+‖ℓω‖₁`, lift `K≤1`, ratio-1 witness ⇒ **`h=1`, `K=1` exact** |
| counterexample `d_{1,n}=x/n` (and `ℓ_n=y/n`) | n=1..8 | kernel each n, **`h_n=1/n` exact** ⇒ no uniform visibility |
| geometric weights `ℓ_j=2^{−j}y_j`, N=1..4 | | `h_N=2^{−(N−1)}` exact |
| cellular RP²: ℚ, d₀=0, d₁=[2] | k=1 | `H¹_ℚ=0`, `h=2` exact |
| cellular RP² over 𝔽₂ | k=1 | `d₁=0`, `H¹=𝔽₂`, `h=0` (f=1: δf=0, dist=1 Hamming) — **coefficient change breaks expansion** |
| filled triangle over 𝔽₂ | k=1 | `H¹=0` both coefficients (contrast: torsion is the mechanism above) |
| SECOND RED: block, `ℓ(b,x,y)=b+y` (`ℓB≠0`) | | witness `(−1,0,1)`: `Φ=1`, reports 0 ⇒ `h=0` |
| SECOND RED: scalar `ℓ=Σy_j`, N=2 | | witness `y=(1,−1)`: `Φ=2`, reports 0 ⇒ `h=0`; report dimension must grow with `dim H¹` |

Notes: torus `ℓ` vanishes on `B` (checked: total horiz/vert gradient sums telescope to 0);
constant horiz cochain is a cocycle with `dist=n²` (upper `‖ω‖₁=n²`, lower dual witness
horiz-indicator `u⊥B`, `‖u‖_∞=1`, `u·ω=n²`). Lift bounds are from an explicit rational
particular solution `R,S` (free variables 0, section via pivot columns); they are valid upper
bounds on `K`, not claimed optimal — hence torus `h` is bracketed, not computed.

## 5. Geometric realizability of the direct-sum example (CONDITIONAL/analogy)

- **As abstract cochain family: EXACT** (VERIFIED §4): `K=1`, `dim H¹=N`, all `N`.
- **As bounded-degree geometric family with augmented ℓ: CONDITIONAL, realizable in dimension 1.**
  `N` disjoint unfilled triangles: vertex degree 2, `H¹` dimension `N`, per-triangle circulation
  reports `ℓ_j` (bounded support, vanish on `B`), unnormalized ℓ¹: `Φ=Σ_j|circ_j|` by the same
  dual-witness argument as the torus, so `h=1`. Connecting the triangles by bridges keeps
  degree bounded, `dim H¹=N`, and `Φ≥Σ|circ_j|` (disjoint supports); the matching upper bound
  needs a global potential construction — stated here as CONDITIONAL, not computed.
  What breaks / must be priced:
  1. **It is not coboundary expansion.** `H¹=N≠0` ⇒ `h_{1,0}=0` exactly, however bounded the
     degree. The external theorem's complexes have `Hⁱ=0` for `i<d`; this family is the
     opposite regime (cohomology retained and read out by `ℓ`).
  2. **ℓ is external data with growing output dimension.** Injectivity on `H¹` forces
     `dim Y≥N` (scalar collapse control above: `h=0`). Each `ℓ_j` is local (one triangle), but
     there is no fixed finite-dimensional report, and `ℓ` is not a cochain of the complex.
  3. **Normalization must match.** With the paper's global normalized weights on `N` disjoint
     triangles, `Φ_norm=Σ_j|circ_j|/(3N)`; pairing with unnormalized `‖ℓ‖₁=Σ|circ_j|` gives
     `K=1/(3N)` (harmless direction), but the reverse mismatch (normalized `ℓ`, unnormalized
     `Φ`) degrades `K` by `N`. Uniformity is relative to declared normalizations on both sides.
  4. **Dimension/purity/connectedness:** disjoint union is disconnected and 1-dimensional;
     it says nothing about pure `d`-dimensional (`d≥3`) bounded-degree families, where the
     external construction (coset complexes, vanishing + cosystolic input) does the work.
- **Verdict: exact as linear algebra, conditional as bounded-degree geometry with a
  vector-valued external report, analogy only for coboundary expansion proper.**

## 6. Correspondence classification

| PO / Campaign B | external paper | class |
|---|---|---|
| `d₁:C¹→C²` | `δᵢ:Cⁱ→Cⁱ⁺¹` | EXACT form (PO fixes i=1; paper all i<d) |
| `B=im d₀`, `Φ=dist(ω,B)` | `Bⁱ`, `dist(f,Bⁱ)` | EXACT definitionally; norm differs (real ℓ¹ vs weighted Hamming 𝔽₂); `B⁰` convention differs (paper: constants) |
| `h_{k,0}` | `ε` in (1.2) | Optimal ratio bound, with `ε ≤ h_{k,0}` under matching norms and coefficients |
| `h_{k,ℓ}`, `ℓ` separating `Hᵏ` | — (no ℓ; instead `Hⁱ=0` proved) | GENERALIZATION here; obstruction shared EXACTLY (invisible cocycle kills both) |
| `K` in Thm 7.9 | `1/ε` | Reciprocal bound for identical data (Lean VERIFIED over ℚ) |
| `ker d₁`, dist-to-`Z` | `Zⁱ`, cosystolic (5.1) | EXACT; PO augments dist-to-`B` by `ℓ`, paper replaces `Z` by `B` via vanishing |
| uniformity of `K` across family | uniformity of `ε,D` across `X_m` | ANALOGY of content; mechanisms differ (PO: no degree/locality; paper: bounded degree + KMS + vanishing) |
| direct-sum `K=1`, `dim H¹=N` | expander family `X_m` | ANALOGY only (§5: H≠0, ℓ external, dim 1, disconnected) |
| real coefficients | 𝔽₂ | NOT interchangeable (RP² control VERIFIED) |
| unnormalized ℓ¹ | normalized weights (1.1) | CONDITIONAL (explicit factors; mismatch can cost `N`, §5.3) |
| PO projection-to-cochain adapter | KMS coset construction | NO correspondence claimed; PO itself fences the adapter as not supplied by the block example |

## 7. RGB cycle

- **RED (obstructions, VERIFIED):** δ-only expansion fails iff invisible cocycle exists
  (triangle/square/torus `h_{1,0}=0`); algebraic injectivity per member does not uniformize
  (`h_n=1/n`); coefficient change 𝔽₂ vs ℚ flips expansion (cellular RP² `h=0` vs `h=2`).
- **GREEN (positive, VERIFIED):** augmented `h=1` exact on cycles with circulation `ℓ`,
  filled triangle without `ℓ`, direct sums `N=1..4` (`K=1`, `dim H¹=N`); Lean scaling
  equivalence + kernel/lift/invisible-class lemmas + no-uniform-`h` family, core axioms only.
- **BLUE (synthesis):** `h_{k,ℓ}>0` uniform ⟺ finite uniform `K` ⟺ quotient observability;
  cosystolic dist-to-`Z` inequality + `ℓ` separating `Hᵏ` is the augmented analogue of
  dist-to-`Z` + `Hᵏ=0` replacing `Z` by `B`. Torus brackets `h∈[1/3,1]`, `[3/16,1]` via
  explicit lifts are the finite shadow of that synthesis.
- **SECOND RED (attacks on BLUE, VERIFIED where stated):** `ℓB≠0` destroys quotient
  well-definedness (`h=0` witness); scalar-collapsed `ℓ` destroys separation as `dim H¹`
  grows (`h=0` witness) — report dimension is a real cost; normalization mismatch costs a
  factor `N` (§5); torus `h` is only bracketed, not exact; compactness step of Thm 7.9 and
  the entire external proof are RECOVERED, not verified.

## 8. KWIK / KWIO

- **KWIK (known, with evidence):** external definitions/Thm 1.1/family as in §1 (RECOVERED
  text); PO §7.7/Thm 7.9/direct-sum/`x/n` examples as in §2 (RECOVERED); scaling equivalence,
  kernel necessity, lift bound, invisible-class obstruction, no-uniform-`h` family (Lean
  VERIFIED, exit 0); all §4 numbers (Python exact, 79 checks, exit 0).
- **KWIO (known unknowns / open):** external proof correctness (not checked); full cosystolic
  systole definition (not in paper); exact torus `h` values inside the brackets; optimal lift
  norms; connected higher-dimensional geometric realization with priced `ℓ` (§5 conditional);
  compactness/bounded-inverse formalization; whether any PO adapter
  realizes `ℓ` geometrically with bounded report dimension — PO fences this itself.

## 9. Fences

AuthorityEffect: None. No claim that PO and the external paper describe the same objects;
correspondences are classified in §6 and no stronger. External theorem is RECOVERED, not
verified. Torus `h` bounds are not exact values. `h_{k,ℓ}` positivity for a single complex
is CONDITIONAL on finite-dimensional norm equivalence (not mechanized). Python `dist`/`h`
enumeration is exact only at the stated tiny dimensions; torus distance uses dual certificates,
not enumeration. Lean checked under 4.35.0 and 4.33.0 in standalone Init-only mode.
