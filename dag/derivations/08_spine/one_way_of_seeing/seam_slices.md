
# One Way of Seeing — Phase 3: the seam slices with their Lean statements and proofs

Status: Phase 3 proposal, stop point 3. Nothing is built yet; every proof below is written to compile on Lean 4.33.0 core with the lemma set already exercised by the receipted modules of `O`, and is tagged by what it will be once checked. Native names only; upstream identifiers appear in backticks as quotations (rule C1).

## 0. Arithmetic representation (Declared)

| Item | Representation | Why |
|---|---|---|
| Scalars | `Int`, cleared denominators (house style, DER-52, DER-65). The host rational type is not used: it has no lemma library in core, and every proof below closes with `omega` or `decide` over `Int`. | Supplied: no `Rat` in the chain |
| Stagings on a sector type `S` | `Staging S := S → Int` with pointwise `vadd`, `vsub`, `vneg`, `vsmul`, `vzero`; the two-sector comparison `comparison u v := (vadd u v, vsub u v)` | glossary rows 2.1, 2.2, 5.2 |
| Two sectors | `S := Bool` (`false` = sector 1, `true` = sector 2); `e1 = (1, 0)`, `e2 = (0, 1)`, probes `fplus = (1, 1)`, `fminus = (1, −1)` written with `cond` so `decide` reduces them | glossary rows 3.1, 5.2 |
| Counting cost | `countCost u := iabs (u false) + iabs (u true)` with `iabs z := if 0 ≤ z then z else -z`; list form `costOn w L u := Σ_{i ∈ L} w i · iabs (u i)` | row 2.4 |
| Probes and the dual bound | `ProbeBound z := iabs (z false) ≤ 1 ∧ iabs (z true) ≤ 1`; list form `ProbeBoundOn w L z := ∀ i ∈ L, iabs (z i) ≤ w i`; pairing `Σ z i · u i` | rows 3.1, 3.2 |
| Readout tables | `prob4 e a b := 1 + a·b·e` is four times the table entry; "normalized" means the four entries sum to 4, "marginal 1/2" means a pair sums to 2 | row 5.3 |
| Capacity, independence | `cap : Staging S → Int`; `Independent cap u v := ∀ a b, 0 < b → b·(b·(4·cap u)) ≤ 4·cap (b•u + a•v)` (rational multiples `a / b` with the factor 4 carried through); for the counting cost the cost form `b·cost u ≤ cost (b•u + a•v)` is used (S3) | rows 4.3, 2.4 |
| `a + b√2` | `structure Rt2 (a b : Int)`; `rt2mul ⟨a,b⟩ ⟨c,d⟩ := ⟨ac + 2bd, ad + bc⟩`; `rt2conj ⟨a,b⟩ := ⟨a, −b⟩`; `rt2pos` decided by integer comparisons; the two-sector comparison on pair scalars is scaled by `sqrt2 := ⟨0,1⟩` instead of divided, so no `/2` appears | row 2.0; TFQ-0580 Supplied |

## 1. Slice table

| Slice | Native statement | Module and theorems | Upstream port (quoted identifiers) | Admitted or declared | Status |
|---|---|---|---|---|---|
| S1 counting cost | On a declared finite sector list without repeats, a cost that is disjoint-support additive, nonnegatively homogeneous, and sign-symmetric equals `Σ_i c (unitStage i) · iabs (u i)`; weights are constant along any cost-preserving relabeling | `Core`: `counting_cost_forced`, `cost_vzero`, `cost_head`, `decompose`, `weight_equal_along_relabeling` | atlas `gs003_coordinate_l1.lean` (`coord_real_l1_weighted_sum`, `orbit_weighted_l1_aggregation`, `orbit_uniform_l1_collapse`), restated over `List S` and `S → Int` | the sector list, the three cost laws | Derived |
| S2 counting account reaches 4 | `e1, e2` of cost 1, probes `fplus, fminus` within the bound: correlators `(1, 1, 1, −1)`, every table entry nonnegative, tables normalized, both marginals 1/2, `chsh = 4`, basis defect `+4`; the comparison changes the total cost by a pair-dependent factor | `Core`: `pairing_le_countCost`, `pr_correlators`, `pr_account_reaches_four`, `prob4_nonneg`, `prob4_normalized`, `prob4_marginal_left`, `prob4_marginal_right`, `basis_defect_four`, `comparison_changes_total` | `l1_effect_plus`, `l1_effect_minus`, `l1_pr_witness`, `l1_fails_parallelogram`, `probability_nonnegative`, `probability_normalized`, `marginal_alice`, `marginal_bob`; `cm01_l1_plane_pr_box.py` | the two-sector window, the readout prescription `prob4` | Witnessed (exact integers); the general table laws Derived |
| S3 one-way independence | `e1` is independent of `fminus` (for all rational `a/b`, `b ≤ iabs (b + a) + iabs a`), `fminus` is not independent of `e1` (`a = −1, b = 1`); `e1` has the certificate family `(1, s)`, `fminus` has the single certificate `(1, −1)` | `Core`: `e1_independent_of_fminus`, `fminus_not_independent_of_e1`, `e1_certificate_family`, `fminus_certificate_unique` | `l1_fails_birkhoff_james_symmetry` | the independence relation (row 4.2, Move 1) | Witnessed |
| S4 capacity violation | `BitClause e00 e01 e10 e11 := (e00 + e10)² + (e01 − e11)² ≤ 4`; the counting table `(1, 1, 1, −1)` gives 8 > 4, the all-agree table gives 4 ≤ 4; `(p + q)² ≤ 2 (p² + q²)` hence `BitClause → S² ≤ 8` | `Recovery`: `sq_sum_le_twice`, `chsh_sq_le_eight_of_bitClause`, `counting_table_violates_bitClause`, `all_agree_table_meets_bitClause`, `counting_account_violates_bitClause` | `pr_box_violates_informationCausality`, `local_box_informationCausality`, `chsh_sq_le_eight_of_informationCausality` | none beyond `Int` | Derived (integer inequality); tables Witnessed |
| S5 readout non-uniqueness | Quartic: on `(3, 4, 0)/5` the quartic total goes from `1348/2500` to `2402/2500` under the comparison while the quadratic total stays 1. Conjugate: the quadratic, conjugate, and midpoint readouts all sum to 1 on `c = ((−3 − 8√2)/17, (12 − 2√2)/17)` with sector weights `(137 ± 48√2)/289`, `(152 ∓ 48√2)/289`; the midpoint reads `1 + √2 ↦ 3` but `3 + 2√2 ↦ 17`; the conjugate reverses the sector order on `(√2 − 1, 1)`. The quadratic readout conserves the comparison total on all pair scalars and is `√2`-homogeneous; the conjugate and midpoint conserve it on the 625-pair grid | `Bridge`: `quartic_rival_not_conserved`, `conjugate_state_divergence`, `conjugate_readout_reverses_order`, `quadratic_readout_conserves`, `quadratic_readout_conserves_normalized`, `quadratic_readout_sqrt2_homogeneous`, `conservation_on_grid`, `conjugate_sqrt2_homogeneous_on_grid` | `quartic_rival_breaks_hadamard_conservation`, `qsqrt2_galois_conjugate_hadamard_conservation`, `qsqrt2_galois_conjugate_state_divergence`; `cm07_galois_conjugate_qsqrt2_readout.py` (625-pair grid) | the fixed embedding (which of `id`, conjugation reads the cost's order) | Witnessed by `decide`; the quadratic conservation and `√2`-homogeneity Derived; the embedding Declared |
| S6 reducible bookkeeping | Nonnegative pairs are self-dual under the pairing and split into two nonnegative pairs with zero pairing; an additive, sign-respecting, cost-preserving map of the two-sector counting account sends `e1, e2` to a signed permutation pair (eight cases) | `Core`: `nonneg_pairs_self_dual`, `nonneg_pair_splits`, `axis_of_unit_cost`, `signed_permutation_of_counting_invariant`, `counting_symmetries_are_signed_permutations` | `positive_orthant_self_dual`; the general-`n` signed-permutation fact | none (two sectors) | Derived (two sectors); general `n` Supplied |
| S7 the two moves | Over `cap : Staging S → Int`: `UpperHalf cap → Doubling cap → CapacityConservation cap`; from the law: `cap vzero = 0`, evenness, doubling, the polarized pairing `pol` is symmetric, additive in each argument, integer-homogeneous, with `pol u u = 4 cap u`; `4 cap (b•u + a•v)` expands; `Independent cap u v ↔ pol cap u v = 0` under nonnegativity, hence `Reciprocity cap`; for additive probes bounded by the capacity, the law gives `BitClause` and `S² ≤ 8`. `√2`-homogeneity is a separate clause `Sqrt2Homogeneous` | `Recovery`: `law_of_upper_half`, `cap_vzero`, `cap_vneg`, `cap_double`, `pol_symm`, `pol_double_right`, `pol_add_left`, `pol_add_right`, `pol_vzero_left`, `pol_vneg_left`, `pol_smul_nat`, `pol_smul_left`, `pol_smul_right`, `pol_self`, `cap_smul_sq`, `cap_expand`, `pol_eq_zero_of_independent`, `independent_of_pol_zero`, `independent_iff_pol_zero`, `reciprocity_of_law`, `bit_clause_of_law`, `chsh_sq_le_eight_of_law`; `Bridge`: `Sqrt2Homogeneous`, `quadratic_readout_is_sqrt2_homogeneous` | `UpperParallelogram`, `BitSymmetry`, `parallelogram_of_upperParallelogram`, `informationCausality_of_parallelogram`, `rac_quadratic_bound_of_parallelogram`, `birkhoff_james_symm_of_parallelogram`, `reconstructed_polarization` (the host-library reconstruction is not portable; the finite exact steps are) | the moves themselves enter as Declared Props; `Doubling` and `Nonneg` are declared hypotheses (derived for the quadratic capacity, derived from the law in `cap_double`); `Sqrt2Homogeneous` for an abstract law is priced as an admission | Derived where listed; moves Declared until S8 |
| S8 one mechanism | The two-sector quadratic capacity satisfies the law (componentwise it is DER-62's two-point identity, imported); DER-61's pairing is the polarization of its own self-pairing, and that self-pairing satisfies the law; no integer scalar squares to 2 and no integer scalar normalizes the shared part (DER-62's 2-adic obstruction, imported); the counting capacity fails the law; under the law the pairing IMG-03 asks for exists with symmetry, additivity, integer homogeneity and `pol u u = 4 cap u`. Outcome: IMG-03 is not discharged; the two moves are re-typed as priced OWE admissions (Phase 4) | `Bridge`: `quadCapacity_conserves`, `quadCapacity_nonneg`, `quadCapacity_reciprocity`, `gram_pairing_is_polarization`, `gram_capacity_conserves`, `no_integer_scalar_squares_to_two`, `shared_part_has_no_integer_normalizer`, `countCapacity_violates_law`, `pairing_from_law` | DER-62 `parseval_two_point_identity`, `int_two_mul_sq_ne_sq` (imported); DER-61 `observerPairing`, `dot`, `GroupHom.map_add`, `GroupHom.map_neg` (imported); DER-51 `dual_certificate_lower_bound` (native list form `pairingOn_le_costOn` in `Core`, linked by DAG edge, not by import) | `reciprocity_admission`, `capacity_conservation_admission`, `sqrt2_homogeneity_admission` (prices in Phase 4) | Derived where listed; OWED for the moves; IMG-03 stays IMAGINED with the written reason |
| B1 third-order sum | The third-order sum of the counting cost vanishes on nonnegative stagings, and the same cost reaches `S = 4`: a vanishing third-order sum does not give the ceiling | `Core`: `iabs_third_order_sum_zero`; `Bridge`: `counting_third_order_sum_zero` with `pr_account_reaches_four` | literature boundary, register entry (Supplied) | — | finite form Derived; literature claim Supplied |
| B2 weak positivity | A capacity satisfying the law, nonnegative on `e1`, `e2`, `e1 + e2`, has `cap (e1 − e2) = −2 < 0`: nonnegativity on events does not give a positive pairing | `Bridge`: `indefinite_capacity_conserves`, `weak_positivity_does_not_give_pairing` | literature boundary (Supplied) | — | finite form Derived; literature claim Supplied |
| B3 continuous rotation | No additive, sign-respecting, cost-preserving map of the counting account sends `e1` to `(1, 1)`; the cost-preserving symmetries of the two-sector counting account are the eight signed permutations (S6) | `Bridge`: `no_counting_symmetry_mixes_sectors`; `Core`: `counting_symmetries_are_signed_permutations` | the rotation premise of `so2_invariant_norm_sq_eq_euclidean` | — | Derived (two sectors); the continuous statement Supplied |

## 2. `O/lean4/OmegaCodex/Core.lean`

```lean
/-!
# One Way of Seeing — core: stagings, counting cost, probes, receipts

Lean 4.33.0 core only. Scalars are `Int`; rational quantities enter with cleared
denominators. A staging on a sector type `S` is a map `S → Int`. Two sectors are
the type `Bool` (`false` = sector 1, `true` = sector 2).

Slices: S1 (counting cost forced by disjoint-support additivity and symmetry on a
declared finite sector list), S2 (the two-sector counting account and its readout
tables), S3 (one-way independence), S6 (reducible bookkeeping), and the native
dual bound for probes on a sector list.
-/

namespace OmegaCodex.Core

/-! ## Scalars and stagings -/

/-- Absolute value as an `Int`-valued map, decided by the sign test. -/
def iabs (z : Int) : Int := if 0 ≤ z then z else -z

/-- A staging on the sector type `S`: one scalar per sector. -/
abbrev Staging (S : Type) := S → Int

def vadd {S : Type} (u v : Staging S) : Staging S := fun i => u i + v i
def vsub {S : Type} (u v : Staging S) : Staging S := fun i => u i - v i
def vneg {S : Type} (u : Staging S) : Staging S := fun i => - u i
def vsmul {S : Type} (t : Int) (u : Staging S) : Staging S := fun i => t * u i
def vzero {S : Type} : Staging S := fun _ => 0

/-- The two-sector comparison: the shared part and the differing part. -/
def comparison {S : Type} (u v : Staging S) : Staging S × Staging S := (vadd u v, vsub u v)

/-! ### Identities between stagings (each by extensionality and linear arithmetic) -/

theorem vadd_comm {S : Type} (u v : Staging S) : vadd u v = vadd v u := by
  funext i; simp only [vadd]; omega

theorem vsub_eq_neg_vsub {S : Type} (u v : Staging S) : vsub u v = vneg (vsub v u) := by
  funext i; simp only [vsub, vneg]; omega

theorem vsub_eq_vadd_vneg {S : Type} (u v : Staging S) : vsub u v = vadd u (vneg v) := by
  funext i; simp only [vsub, vadd, vneg]; omega

theorem vadd_vzero {S : Type} (u : Staging S) : vadd u vzero = u := by
  funext i; simp only [vadd, vzero]; omega

theorem vsub_vzero {S : Type} (u : Staging S) : vsub u vzero = u := by
  funext i; simp only [vsub, vzero]; omega

theorem vzero_vadd {S : Type} (v : Staging S) : vadd vzero v = v := by
  funext i; simp only [vadd, vzero]; omega

theorem vzero_vsub {S : Type} (v : Staging S) : vsub vzero v = vneg v := by
  funext i; simp only [vsub, vzero, vneg]; omega

theorem vadd_self {S : Type} (w : Staging S) : vadd w w = vsmul 2 w := by
  funext i; simp only [vadd, vsmul]; omega

theorem vsub_self {S : Type} (w : Staging S) : vsub w w = vzero := by
  funext i; simp only [vsub, vzero]; omega

theorem vadd_vneg_self {S : Type} (x : Staging S) : vadd x (vneg x) = vzero := by
  funext i; simp only [vadd, vneg, vzero]; omega

theorem vadd_vsub_self {S : Type} (u v : Staging S) :
    vadd (vadd u v) (vsub u v) = vsmul 2 u := by
  funext i; simp only [vadd, vsub, vsmul]; omega

theorem vsub_vadd_vsub {S : Type} (u v : Staging S) :
    vsub (vadd u v) (vsub u v) = vsmul 2 v := by
  funext i; simp only [vadd, vsub, vsmul]; omega

theorem vadd_vadd_right {S : Type} (w z : Staging S) :
    vadd (vadd w z) z = vadd w (vsmul 2 z) := by
  funext i; simp only [vadd, vsmul]; omega

theorem vsub_vadd_right {S : Type} (w z : Staging S) : vsub (vadd w z) z = w := by
  funext i; simp only [vadd, vsub]; omega

theorem vadd_vsub_right {S : Type} (w z : Staging S) : vadd (vsub w z) z = w := by
  funext i; simp only [vadd, vsub]; omega

theorem vsub_vsub_right {S : Type} (w z : Staging S) :
    vsub (vsub w z) z = vsub w (vsmul 2 z) := by
  funext i; simp only [vsub, vsmul]; omega

theorem vadd_vadd_vadd {S : Type} (x y z : Staging S) :
    vadd (vadd x z) (vadd y z) = vadd (vadd x y) (vsmul 2 z) := by
  funext i; simp only [vadd, vsmul]; omega

theorem vsub_vadd_vadd {S : Type} (x y z : Staging S) :
    vsub (vadd x z) (vadd y z) = vsub x y := by
  funext i; simp only [vadd, vsub]; omega

theorem vadd_vsub_vsub {S : Type} (x y z : Staging S) :
    vadd (vsub x z) (vsub y z) = vsub (vadd x y) (vsmul 2 z) := by
  funext i; simp only [vadd, vsub, vsmul]; omega

theorem vsub_vsub_vsub {S : Type} (x y z : Staging S) :
    vsub (vsub x z) (vsub y z) = vsub x y := by
  funext i; simp only [vsub]; omega

theorem vsmul_zero_cast {S : Type} (u : Staging S) : vsmul ((0 : Nat) : Int) u = vzero := by
  funext i
  show ((0 : Nat) : Int) * u i = 0
  have h : ((0 : Nat) : Int) = 0 := by omega
  rw [h, Int.zero_mul]

theorem vsmul_succ {S : Type} (n : Nat) (u : Staging S) :
    vsmul ((n + 1 : Nat) : Int) u = vadd (vsmul (n : Int) u) u := by
  funext i
  show ((n + 1 : Nat) : Int) * u i = (n : Int) * u i + u i
  have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [h, Int.add_mul, Int.one_mul]

theorem vsmul_neg {S : Type} (t : Int) (u : Staging S) : vsmul (-t) u = vneg (vsmul t u) := by
  funext i
  show -t * u i = -(t * u i)
  exact Int.neg_mul t (u i)

theorem four_sq (x : Int) : 2 * x * (2 * x) = 4 * (x * x) := by
  rw [Int.mul_assoc, Int.mul_comm x (2 * x), Int.mul_assoc 2 x x, ← Int.mul_assoc]
  omega

/-! ## S1: the counting cost is forced on a declared finite sector list -/

/-- The staging of one cut on sector `i`. -/
def unitStage {S : Type} [DecidableEq S] (i : S) : Staging S := fun j => if j = i then 1 else 0

/-- `u` vanishes outside the declared list. -/
def SupportedOn {S : Type} (L : List S) (u : Staging S) : Prop := ∀ j, j ∉ L → u j = 0

def DisjointSupport {S : Type} (u v : Staging S) : Prop := ∀ j, u j = 0 ∨ v j = 0

def DisjointAdditive {S : Type} (c : Staging S → Int) : Prop :=
  ∀ u v, DisjointSupport u v → c (vadd u v) = c u + c v

def NonnegHomogeneous {S : Type} (c : Staging S → Int) : Prop :=
  ∀ (k : Int) (u : Staging S), 0 ≤ k → c (vsmul k u) = k * c u

def SignSymmetric {S : Type} (c : Staging S → Int) : Prop := ∀ u, c (vneg u) = c u

/-- A declared sector list without repeats. -/
def NoRepeat {S : Type} : List S → Prop
  | [] => True
  | i :: L => i ∉ L ∧ NoRepeat L

/-- The counting cost with weights read off the cost on single cuts. -/
def weightedCount {S : Type} [DecidableEq S] (c : Staging S → Int) :
    List S → Staging S → Int
  | [], _ => 0
  | i :: L, u => c (unitStage i) * iabs (u i) + weightedCount c L u

theorem cost_vzero {S : Type} (c : Staging S → Int) (hA : DisjointAdditive c) :
    c vzero = 0 := by
  have h := hA vzero vzero (fun _ => Or.inl rfl)
  rw [vadd_vzero] at h
  omega

theorem cost_head {S : Type} [DecidableEq S] (c : Staging S → Int)
    (hH : NonnegHomogeneous c) (hS : SignSymmetric c) (x : Int) (i : S) :
    c (vsmul x (unitStage i)) = c (unitStage i) * iabs x := by
  unfold iabs
  split
  · rename_i h
    rw [hH x (unitStage i) h, Int.mul_comm]
  · rename_i h
    have hx : 0 ≤ -x := by omega
    have h1 : vsmul x (unitStage i) = vneg (vsmul (-x) (unitStage i)) := by
      funext j
      show x * unitStage i j = -(-x * unitStage i j)
      rw [Int.neg_mul, Int.neg_neg]
    rw [h1, hS, hH (-x) (unitStage i) hx, Int.mul_comm]

theorem decompose {S : Type} [DecidableEq S] (u : Staging S) (i : S) :
    u = vadd (vsmul (u i) (unitStage i)) (fun j => if j = i then 0 else u j) := by
  funext j
  show u j = u i * (if j = i then 1 else 0) + (if j = i then 0 else u j)
  by_cases h : j = i
  · rw [if_pos h, if_pos h, h, Int.mul_one, Int.add_zero]
  · rw [if_neg h, if_neg h, Int.mul_zero, Int.zero_add]

theorem disjoint_head_rest {S : Type} [DecidableEq S] (u : Staging S) (i : S) :
    DisjointSupport (vsmul (u i) (unitStage i)) (fun j => if j = i then 0 else u j) := by
  intro j
  by_cases h : j = i
  · right
    show (if j = i then 0 else u j) = 0
    rw [if_pos h]
  · left
    show u i * (if j = i then 1 else 0) = 0
    rw [if_neg h, Int.mul_zero]

theorem supported_rest {S : Type} [DecidableEq S] (L : List S) (i : S) (u : Staging S)
    (hu : SupportedOn (i :: L) u) :
    SupportedOn L (fun j => if j = i then 0 else u j) := by
  intro j hj
  show (if j = i then 0 else u j) = 0
  by_cases h : j = i
  · rw [if_pos h]
  · rw [if_neg h]
    apply hu
    intro hmem
    rcases List.mem_cons.mp hmem with h' | h'
    · exact h h'
    · exact hj h'

theorem weightedCount_congr {S : Type} [DecidableEq S] (c : Staging S → Int) :
    ∀ (L : List S) (u v : Staging S), (∀ j, j ∈ L → u j = v j) →
      weightedCount c L u = weightedCount c L v
  | [], _, _, _ => rfl
  | i :: L, u, v, h => by
      show c (unitStage i) * iabs (u i) + weightedCount c L u =
        c (unitStage i) * iabs (v i) + weightedCount c L v
      rw [h i List.mem_cons_self,
        weightedCount_congr c L u v (fun j hj => h j (List.mem_cons_of_mem i hj))]

/-- S1. Disjoint-support additivity, nonnegative homogeneity and sign symmetry force
the counting cost on every staging supported on a declared repeat-free sector list;
the weights are `c (unitStage i)`. -/
theorem counting_cost_forced {S : Type} [DecidableEq S] (c : Staging S → Int)
    (hA : DisjointAdditive c) (hH : NonnegHomogeneous c) (hS : SignSymmetric c) :
    ∀ (L : List S), NoRepeat L → ∀ u : Staging S, SupportedOn L u →
      c u = weightedCount c L u
  | [], _, u, hu => by
      have hz : u = vzero := by
        funext j
        exact hu j (fun h => nomatch h)
      show c u = 0
      rw [hz, cost_vzero c hA]
  | i :: L, hN, u, hu => by
      have hNL : i ∉ L ∧ NoRepeat L := hN
      have hdec := decompose u i
      have hadd := hA _ _ (disjoint_head_rest u i)
      have ih := counting_cost_forced c hA hH hS L hNL.2 _ (supported_rest L i u hu)
      have hcongr :
          weightedCount c L (fun j => if j = i then 0 else u j) = weightedCount c L u := by
        apply weightedCount_congr c L
        intro j hj
        have hji : j ≠ i := fun h => hNL.1 (h ▸ hj)
        exact if_neg hji
      have h1 : c u =
          c (vsmul (u i) (unitStage i)) + c (fun j => if j = i then 0 else u j) := by
        rw [← hadd, ← hdec]
      show c u = c (unitStage i) * iabs (u i) + weightedCount c L u
      rw [h1, cost_head c hH hS, ih, hcongr]

/-- S1 (weights). A cost invariant under a relabeling `σ` with inverse `τ` has equal
weights along the orbit: `c (unitStage (τ i)) = c (unitStage i)`. -/
theorem weight_equal_along_relabeling {S : Type} [DecidableEq S] (c : Staging S → Int)
    (σ τ : S → S) (hτσ : ∀ j, τ (σ j) = j) (hστ : ∀ j, σ (τ j) = j)
    (hinv : ∀ u, c (fun j => u (σ j)) = c u) (i : S) :
    c (unitStage (τ i)) = c (unitStage i) := by
  have h : (fun j => unitStage i (σ j)) = unitStage (τ i) := by
    funext j
    show (if σ j = i then 1 else 0) = (if j = τ i then 1 else 0)
    by_cases hj : j = τ i
    · have hσ : σ j = i := by rw [hj, hστ]
      rw [if_pos hσ, if_pos hj]
    · have hσ : ¬ σ j = i := fun h' => hj (by rw [← h', hτσ])
      rw [if_neg hσ, if_neg hj]
  rw [← h, hinv]

/-! ## Probes on a declared sector list: the dual bound -/

theorem sector_bound (z x w : Int) (hz : iabs z ≤ w) : z * x ≤ w * iabs x := by
  unfold iabs at hz ⊢
  split at hz <;> split
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w - z by omega) hxs
    rw [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul] at h
    omega
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w + z by omega) (show 0 ≤ -x by omega)
    rw [Int.mul_neg, Int.add_mul] at h
    rw [Int.mul_neg]
    omega
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w - z by omega) hxs
    rw [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul] at h
    omega
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w + z by omega) (show 0 ≤ -x by omega)
    rw [Int.mul_neg, Int.add_mul] at h
    rw [Int.mul_neg]
    omega

def pairingOn {S : Type} : List S → Staging S → Staging S → Int
  | [], _, _ => 0
  | i :: L, z, u => z i * u i + pairingOn L z u

def costOn {S : Type} (w : Staging S) : List S → Staging S → Int
  | [], _ => 0
  | i :: L, u => w i * iabs (u i) + costOn w L u

def ProbeBoundOn {S : Type} (w : Staging S) (L : List S) (z : Staging S) : Prop :=
  ∀ i, i ∈ L → iabs (z i) ≤ w i

/-- The dual bound on a declared sector list: a probe within the weights never reads
more than the counting cost (the list form of DER-51's certificate bound). -/
theorem pairingOn_le_costOn {S : Type} (w : Staging S) :
    ∀ (L : List S) (z u : Staging S), ProbeBoundOn w L z → pairingOn L z u ≤ costOn w L u
  | [], _, _, _ => Int.le_refl 0
  | i :: L, z, u, hz => by
      show z i * u i + pairingOn L z u ≤ w i * iabs (u i) + costOn w L u
      have h1 := sector_bound (z i) (u i) (w i) (hz i List.mem_cons_self)
      have h2 := pairingOn_le_costOn w L z u (fun j hj => hz j (List.mem_cons_of_mem i hj))
      omega

/-! ## S2: the two-sector counting account -/

def e1 : Staging Bool := fun b => cond b 0 1
def e2 : Staging Bool := fun b => cond b 1 0
def fplus : Staging Bool := fun _ => 1
def fminus : Staging Bool := fun b => cond b (-1) 1

def countCost (u : Staging Bool) : Int := iabs (u false) + iabs (u true)
def pairing (z u : Staging Bool) : Int := z false * u false + z true * u true
def ProbeBound (z : Staging Bool) : Prop := iabs (z false) ≤ 1 ∧ iabs (z true) ≤ 1

instance (z : Staging Bool) : Decidable (ProbeBound z) :=
  inferInstanceAs (Decidable (iabs (z false) ≤ 1 ∧ iabs (z true) ≤ 1))

/-- The readout sum `f u + f v + g u − g v` of two probes on two stagings. -/
def chsh (f g u v : Staging Bool) : Int := pairing f u + pairing f v + pairing g u - pairing g v

/-- Four times the readout table entry for correlator `e` and signs `a`, `b`. -/
def prob4 (e a b : Int) : Int := 1 + a * b * e

/-- The two-sector dual bound: a probe within the bound reads at most the cost. -/
theorem pairing_le_countCost (z u : Staging Bool) (hz : ProbeBound z) :
    pairing z u ≤ countCost u := by
  obtain ⟨hx, hy⟩ := hz
  have hx' : z false = 1 ∨ z false = 0 ∨ z false = -1 := by
    unfold iabs at hx; split at hx <;> omega
  have hy' : z true = 1 ∨ z true = 0 ∨ z true = -1 := by
    unfold iabs at hy; split at hy <;> omega
  unfold pairing countCost
  rcases hx' with h1 | h1 | h1 <;> rcases hy' with h2 | h2 | h2 <;> rw [h1, h2] <;>
    unfold iabs <;> split <;> split <;> omega

theorem countCost_e1 : countCost e1 = 1 := by decide
theorem countCost_e2 : countCost e2 = 1 := by decide
theorem countCost_fplus : countCost fplus = 2 := by decide
theorem countCost_fminus : countCost fminus = 2 := by decide
theorem probeBound_fplus : ProbeBound fplus := by decide
theorem probeBound_fminus : ProbeBound fminus := by decide

theorem pr_correlators :
    pairing fplus e1 = 1 ∧ pairing fminus e1 = 1 ∧ pairing fplus e2 = 1 ∧
      pairing fminus e2 = -1 := by
  decide

/-- S2. The counting account reaches the readout sum 4. -/
theorem pr_account_reaches_four : chsh fplus fminus e1 e2 = 4 := by decide

theorem prob4_normalized (e : Int) :
    prob4 e 1 1 + prob4 e 1 (-1) + prob4 e (-1) 1 + prob4 e (-1) (-1) = 4 := by
  simp only [prob4, Int.one_mul, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  omega

theorem prob4_marginal_left (e a : Int) : prob4 e a 1 + prob4 e a (-1) = 2 := by
  simp only [prob4, Int.mul_one, Int.mul_neg, Int.neg_mul]
  omega

theorem prob4_marginal_right (e b : Int) : prob4 e 1 b + prob4 e (-1) b = 2 := by
  simp only [prob4, Int.one_mul, Int.neg_mul]
  omega

theorem prob4_nonneg (e a b : Int) (he : iabs e ≤ 1) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) : 0 ≤ prob4 e a b := by
  unfold prob4
  unfold iabs at he
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [Int.one_mul, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg] <;>
    split at he <;> omega

/-- S2. The basis defect of the counting account is `+4`. -/
theorem basis_defect_four :
    countCost (vadd e1 e2) * countCost (vadd e1 e2) +
        countCost (vsub e1 e2) * countCost (vsub e1 e2) -
      2 * (countCost e1 * countCost e1 + countCost e2 * countCost e2) = 4 := by
  decide

/-- S2. The comparison changes the total cost by a pair-dependent factor. -/
theorem comparison_changes_total :
    countCost e1 + countCost e2 = 2 ∧
    countCost (vadd e1 e2) + countCost (vsub e1 e2) = 4 ∧
    countCost fplus + countCost fminus = 4 ∧
    countCost (vadd fplus fminus) + countCost (vsub fplus fminus) = 4 := by
  decide

theorem countCost_double (u : Staging Bool) : countCost (vsmul 2 u) = 2 * countCost u := by
  show iabs (2 * u false) + iabs (2 * u true) = 2 * (iabs (u false) + iabs (u true))
  unfold iabs
  split <;> split <;> split <;> split <;> omega

/-- The counting capacity: the counting cost paired with its own full-cost reading. -/
def countCapacity (u : Staging Bool) : Int := countCost u * countCost u

theorem countCapacity_doubling (u : Staging Bool) :
    countCapacity (vsmul 2 u) = 4 * countCapacity u := by
  unfold countCapacity
  rw [countCost_double]
  exact four_sq (countCost u)

/-! ## S3: one-way independence under the counting cost -/

/-- `u` is independent of `v`: no rational multiple `a / b` of `v` lowers the cost of `u`. -/
def Independent2 (u v : Staging Bool) : Prop :=
  ∀ a b : Int, 0 < b → b * countCost u ≤ countCost (vadd (vsmul b u) (vsmul a v))

theorem e1_independent_of_fminus : Independent2 e1 fminus := by
  intro a b hb
  show b * countCost e1 ≤ iabs (b * 1 + a * 1) + iabs (b * 0 + a * -1)
  rw [countCost_e1]
  simp only [Int.mul_one, Int.mul_zero, Int.mul_neg, Int.zero_add]
  unfold iabs
  split <;> split <;> omega

theorem fminus_not_independent_of_e1 : ¬ Independent2 fminus e1 := by
  intro h
  exact absurd (h (-1) 1 (by decide)) (by decide)

/-- `e1` is read at full cost by every probe `(1, s)` with `iabs s ≤ 1`: no isolation. -/
theorem e1_certificate_family (s : Int) (hs : iabs s ≤ 1) :
    ProbeBound (fun b => cond b s 1) ∧ pairing (fun b => cond b s 1) e1 = countCost e1 := by
  refine ⟨⟨?_, hs⟩, ?_⟩
  · show iabs 1 ≤ 1
    decide
  · show 1 * 1 + s * 0 = countCost e1
    rw [Int.mul_zero, countCost_e1]
    decide

/-- `fminus` is read at full cost by one probe only. -/
theorem fminus_certificate_unique (z : Staging Bool) (hz : ProbeBound z)
    (h : pairing z fminus = countCost fminus) : z = fminus := by
  obtain ⟨hx, hy⟩ := hz
  rw [countCost_fminus] at h
  change z false * 1 + z true * -1 = 2 at h
  rw [Int.mul_one, Int.mul_neg, Int.mul_one] at h
  funext b
  cases b
  · show z false = 1
    unfold iabs at hx hy
    split at hx <;> split at hy <;> omega
  · show z true = -1
    unfold iabs at hx hy
    split at hx <;> split at hy <;> omega

/-! ## S6: reducible bookkeeping -/

def NonnegPair (y : Staging Bool) : Prop := 0 ≤ y false ∧ 0 ≤ y true

instance (y : Staging Bool) : Decidable (NonnegPair y) :=
  inferInstanceAs (Decidable (0 ≤ y false ∧ 0 ≤ y true))

/-- Nonnegative pairs are self-dual under the pairing. -/
theorem nonneg_pairs_self_dual (y : Staging Bool) :
    (∀ x : Staging Bool, NonnegPair x → 0 ≤ pairing x y) ↔ NonnegPair y := by
  constructor
  · intro h
    have h1 := h e1 (by decide)
    have h2 := h e2 (by decide)
    change 0 ≤ 1 * y false + 0 * y true at h1
    change 0 ≤ 0 * y false + 1 * y true at h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨hy1, hy2⟩ x ⟨hx1, hx2⟩
    exact Int.add_nonneg (Int.mul_nonneg hx1 hy1) (Int.mul_nonneg hx2 hy2)

/-- A nonnegative pair splits into two nonnegative pairs with zero pairing. -/
theorem nonneg_pair_splits (y : Staging Bool) (hy : NonnegPair y) :
    NonnegPair (fun b => cond b 0 (y false)) ∧ NonnegPair (fun b => cond b (y true) 0) ∧
    y = vadd (fun b => cond b 0 (y false)) (fun b => cond b (y true) 0) ∧
    pairing (fun b => cond b 0 (y false)) (fun b => cond b (y true) 0) = 0 := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨⟨h1, by show (0 : Int) ≤ 0; decide⟩, ⟨by show (0 : Int) ≤ 0; decide, h2⟩, ?_, ?_⟩
  · funext b
    cases b
    · show y false = y false + 0
      omega
    · show y true = 0 + y true
      omega
  · show y false * 0 + 0 * y true = 0
    omega

theorem axis_of_unit_cost (p q : Int) (h : iabs p + iabs q = 1) :
    (p = 1 ∧ q = 0) ∨ (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = -1) := by
  unfold iabs at h
  split at h <;> split at h <;> omega

/-- The eight signed permutation pairs, from four cost values. -/
theorem signed_permutation_of_counting_invariant (p q r s : Int)
    (h1 : iabs p + iabs q = 1) (h2 : iabs r + iabs s = 1)
    (h3 : iabs (p + r) + iabs (q + s) = 2) (h4 : iabs (p + -r) + iabs (q + -s) = 2) :
    ((p = 1 ∨ p = -1) ∧ q = 0 ∧ r = 0 ∧ (s = 1 ∨ s = -1)) ∨
    (p = 0 ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧ s = 0) := by
  rcases axis_of_unit_cost p q h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases axis_of_unit_cost r s h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first
    | decide
    | (exact absurd h3 (by decide))
    | (exact absurd h4 (by decide))

/-- S6. An additive, sign-respecting, cost-preserving map of the two-sector counting
account sends `e1, e2` to a signed permutation pair. -/
theorem counting_symmetries_are_signed_permutations (T : Staging Bool → Staging Bool)
    (hT : ∀ u v, T (vadd u v) = vadd (T u) (T v)) (hN : ∀ u, T (vneg u) = vneg (T u))
    (hc : ∀ u, countCost (T u) = countCost u) :
    ((T e1 false = 1 ∨ T e1 false = -1) ∧ T e1 true = 0 ∧ T e2 false = 0 ∧
        (T e2 true = 1 ∨ T e2 true = -1)) ∨
    (T e1 false = 0 ∧ (T e1 true = 1 ∨ T e1 true = -1) ∧
        (T e2 false = 1 ∨ T e2 false = -1) ∧ T e2 true = 0) := by
  have h1 := hc e1
  have h2 := hc e2
  have h3 := hc (vadd e1 e2)
  have h4 := hc (vadd e1 (vneg e2))
  rw [hT] at h3
  rw [hT, hN] at h4
  have c1 : countCost e1 = 1 := by decide
  have c2 : countCost e2 = 1 := by decide
  have c3 : countCost (vadd e1 e2) = 2 := by decide
  have c4 : countCost (vadd e1 (vneg e2)) = 2 := by decide
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at h3
  rw [c4] at h4
  change iabs (T e1 false) + iabs (T e1 true) = 1 at h1
  change iabs (T e2 false) + iabs (T e2 true) = 1 at h2
  change iabs (T e1 false + T e2 false) + iabs (T e1 true + T e2 true) = 2 at h3
  change iabs (T e1 false + -T e2 false) + iabs (T e1 true + -T e2 true) = 2 at h4
  exact signed_permutation_of_counting_invariant _ _ _ _ h1 h2 h3 h4

/-! ## Boundary B1, one sector: the third-order sum of `iabs` on nonnegative values -/

theorem iabs_of_nonneg {z : Int} (h : 0 ≤ z) : iabs z = z := by
  unfold iabs
  rw [if_pos h]

theorem iabs_third_order_sum_zero (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    iabs (x + y + z) - iabs (x + y) - iabs (x + z) - iabs (y + z) +
      iabs x + iabs y + iabs z = 0 := by
  rw [iabs_of_nonneg (show 0 ≤ x + y + z by omega), iabs_of_nonneg (show 0 ≤ x + y by omega),
    iabs_of_nonneg (show 0 ≤ x + z by omega), iabs_of_nonneg (show 0 ≤ y + z by omega),
    iabs_of_nonneg hx, iabs_of_nonneg hy, iabs_of_nonneg hz]
  omega

end OmegaCodex.Core
```

## 3. `O/lean4/OmegaCodex/Recovery.lean`

```lean
import OmegaCodex.Core

/-!
# One Way of Seeing — recovery: the two moves over abstract comparison data

Comparison data: stagings `Staging S` (sectors `S`, scalars `Int`) with the
addition `vadd`, the two-sector comparison, and a capacity map
`cap : Staging S → Int`; the ordered target `Int` is declared. The two moves are
Props over this data. Everything derived here from the law uses the ordering of
`Int` only; no continuity enters.

Slices: S4 (the capacity bound as integer inequalities), S7 (upper half implies the
law; the law implies the bit clause and `S² ≤ 8`; the law implies reciprocity; the
polarized pairing is additive and integer-homogeneous).
-/

namespace OmegaCodex.Recovery

open OmegaCodex.Core

/-! ## S4: integer inequalities of the capacity bound -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem sq_sum_le_twice (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    have hsub : a - b = a + -b := Int.sub_eq_add_neg
    rw [hsub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- One witnessed bit is never read as two: `(2 E_I)² + (2 E_II)² ≤ 4` with
`2 E_I = e00 + e10` and `2 E_II = e01 − e11`. -/
def BitClause (e00 e01 e10 e11 : Int) : Prop :=
  (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4

instance (e00 e01 e10 e11 : Int) : Decidable (BitClause e00 e01 e10 e11) :=
  inferInstanceAs (Decidable ((e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4))

/-- S4. The bit clause gives `S² ≤ 8`. -/
theorem chsh_sq_le_eight_of_bitClause (e00 e01 e10 e11 : Int)
    (h : BitClause e00 e01 e10 e11) :
    (e00 + e01 + e10 - e11) * (e00 + e01 + e10 - e11) ≤ 8 := by
  have hs := sq_sum_le_twice (e00 + e10) (e01 - e11)
  have heq : e00 + e01 + e10 - e11 = (e00 + e10) + (e01 - e11) := by omega
  rw [heq]
  unfold BitClause at h
  omega

theorem counting_table_violates_bitClause : ¬ BitClause 1 1 1 (-1) := by decide

theorem all_agree_table_meets_bitClause : BitClause 1 1 1 1 := by decide

theorem counting_table_capacity_eight :
    ((1 + 1) * (1 + 1) + (1 - (-1)) * (1 - (-1)) : Int) = 8 ∧
      (1 + 1 + 1 - (-1) : Int) = 4 := by
  decide

/-- S4. The correlators of the counting account (S2) violate the bit clause. -/
theorem counting_account_violates_bitClause :
    ¬ BitClause (pairing fplus e1) (pairing fminus e1) (pairing fplus e2) (pairing fminus e2) := by
  decide

/-! ## S7: the two moves over abstract comparison data -/

def CapacityConservation {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, cap (vadd u v) + cap (vsub u v) = 2 * (cap u + cap v)

def UpperHalf {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, cap (vadd u v) + cap (vsub u v) ≤ 2 * (cap u + cap v)

def Doubling {S : Type} (cap : Staging S → Int) : Prop := ∀ u, cap (vsmul 2 u) = 4 * cap u

def Nonneg {S : Type} (cap : Staging S → Int) : Prop := ∀ u, 0 ≤ cap u

/-- Independence with cleared denominators: no rational multiple `a / b` of `v` lowers
the capacity of `u`; the factor 4 is carried on both sides. -/
def Independent {S : Type} (cap : Staging S → Int) (u v : Staging S) : Prop :=
  ∀ a b : Int, 0 < b → b * (b * (4 * cap u)) ≤ 4 * cap (vadd (vsmul b u) (vsmul a v))

def Reciprocity {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, Independent cap u v → Independent cap v u

/-- Four times the polarized pairing. -/
def pol {S : Type} (cap : Staging S → Int) (u v : Staging S) : Int :=
  cap (vadd u v) - cap (vsub u v)

/-- S7. The upper half of the law and doubling give the full law. -/
theorem law_of_upper_half {S : Type} {cap : Staging S → Int}
    (hU : UpperHalf cap) (hD : Doubling cap) : CapacityConservation cap := by
  intro u v
  have h1 := hU u v
  have h2 := hU (vadd u v) (vsub u v)
  rw [vadd_vsub_self, vsub_vadd_vsub, hD u, hD v] at h2
  omega

theorem cap_vzero {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap) :
    cap vzero = 0 := by
  have h := hL vzero vzero
  rw [vadd_vzero, vsub_vzero] at h
  omega

theorem cap_vneg {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (v : Staging S) : cap (vneg v) = cap v := by
  have h := hL vzero v
  rw [vzero_vadd, vzero_vsub, cap_vzero hL] at h
  omega

theorem cap_double {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w : Staging S) : cap (vsmul 2 w) = 4 * cap w := by
  have h := hL w w
  rw [vadd_self, vsub_self, cap_vzero hL] at h
  omega

theorem pol_symm {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (u v : Staging S) : pol cap u v = pol cap v u := by
  unfold pol
  rw [vadd_comm u v, vsub_eq_neg_vsub u v, cap_vneg hL]

theorem pol_double_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w z : Staging S) : pol cap w (vsmul 2 z) = 2 * pol cap w z := by
  have h1 := hL (vadd w z) z
  have h2 := hL (vsub w z) z
  rw [vadd_vadd_right, vsub_vadd_right] at h1
  rw [vadd_vsub_right, vsub_vsub_right] at h2
  unfold pol
  omega

theorem pol_add_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x y z : Staging S) : pol cap (vadd x y) z = pol cap x z + pol cap y z := by
  have h1 := hL (vadd x z) (vadd y z)
  have h2 := hL (vsub x z) (vsub y z)
  rw [vadd_vadd_vadd, vsub_vadd_vadd] at h1
  rw [vadd_vsub_vsub, vsub_vsub_vsub] at h2
  have h3 := pol_double_right hL (vadd x y) z
  unfold pol at h3 ⊢
  omega

theorem pol_add_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x y z : Staging S) : pol cap x (vadd y z) = pol cap x y + pol cap x z := by
  rw [pol_symm hL x (vadd y z), pol_add_left hL y z x, pol_symm hL y x, pol_symm hL z x]

theorem pol_vzero_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (z : Staging S) : pol cap vzero z = 0 := by
  unfold pol
  rw [vzero_vadd, vzero_vsub, cap_vneg hL]
  omega

theorem pol_vneg_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x z : Staging S) : pol cap (vneg x) z = - pol cap x z := by
  have h := pol_add_left hL x (vneg x) z
  rw [vadd_vneg_self, pol_vzero_left hL] at h
  omega

theorem pol_smul_nat {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x z : Staging S) :
    ∀ n : Nat, pol cap (vsmul (n : Int) x) z = (n : Int) * pol cap x z
  | 0 => by
      rw [vsmul_zero_cast, pol_vzero_left hL]
      have h0 : ((0 : Nat) : Int) = 0 := by omega
      rw [h0, Int.zero_mul]
  | n + 1 => by
      rw [vsmul_succ, pol_add_left hL, pol_smul_nat hL x z n]
      have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]

/-- S7. Integer homogeneity of the polarized pairing, without continuity. -/
theorem pol_smul_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (x z : Staging S) : pol cap (vsmul t x) z = t * pol cap x z := by
  rcases Int.natAbs_eq t with h | h
  · rw [h, pol_smul_nat hL]
  · rw [h, vsmul_neg, pol_vneg_left hL, pol_smul_nat hL, Int.neg_mul]

theorem pol_smul_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (x z : Staging S) : pol cap x (vsmul t z) = t * pol cap x z := by
  rw [pol_symm hL x (vsmul t z), pol_smul_left hL t z x, pol_symm hL z x]

theorem pol_self {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w : Staging S) : pol cap w w = 4 * cap w := by
  unfold pol
  rw [vadd_self, vsub_self, cap_double hL, cap_vzero hL]
  omega

theorem cap_smul_sq {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (u : Staging S) : 4 * cap (vsmul t u) = t * (t * (4 * cap u)) := by
  have h := pol_self hL (vsmul t u)
  rw [pol_smul_left hL, pol_smul_right hL, pol_self hL] at h
  exact h.symm

/-- S7. Expansion of the capacity of a rational combination. -/
theorem cap_expand {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (a b : Int) (u v : Staging S) :
    4 * cap (vadd (vsmul b u) (vsmul a v)) =
      b * (b * (4 * cap u)) + b * (a * pol cap u v) +
        (a * (b * pol cap u v) + a * (a * (4 * cap v))) := by
  have h := pol_self hL (vadd (vsmul b u) (vsmul a v))
  rw [pol_add_left hL, pol_add_right hL, pol_add_right hL,
    pol_smul_left hL, pol_smul_left hL, pol_smul_left hL, pol_smul_left hL,
    pol_smul_right hL, pol_smul_right hL, pol_smul_right hL, pol_smul_right hL,
    pol_self hL, pol_self hL, pol_symm hL v u] at h
  exact h.symm

theorem le_mul_of_nonneg_of_one_le (m p : Int) (hm : 0 ≤ m) (hp : 1 ≤ p) : m ≤ m * p := by
  have h := Int.mul_nonneg hm (show 0 ≤ p - 1 by omega)
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one] at h
  omega

theorem mul_le_neg_of_nonneg_of_le_neg_one (m p : Int) (hm : 0 ≤ m) (hp : p ≤ -1) :
    m * p ≤ -m := by
  have h := Int.mul_nonneg hm (show 0 ≤ -p - 1 by omega)
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_neg, Int.mul_one] at h
  omega

/-- S7. Under the law and nonnegativity, independence forces a zero polarized pairing. -/
theorem pol_eq_zero_of_independent {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S)
    (h : Independent cap u v) : pol cap u v = 0 := by
  have hc : 0 ≤ cap v := hN v
  have hm : 0 ≤ 2 * cap v + 1 := by omega
  have hb : 0 < 2 * cap v + 1 := by omega
  have e1 := cap_expand hL 1 (2 * cap v + 1) u v
  have e2 := cap_expand hL (-1) (2 * cap v + 1) u v
  have h1 := h 1 (2 * cap v + 1) hb
  have h2 := h (-1) (2 * cap v + 1) hb
  simp only [Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg] at e1 e2
  rcases (show 1 ≤ pol cap u v ∨ pol cap u v = 0 ∨ pol cap u v ≤ -1 by omega) with hp | hp | hp
  · exfalso
    have hk := le_mul_of_nonneg_of_one_le (2 * cap v + 1) (pol cap u v) hm hp
    omega
  · exact hp
  · exfalso
    have hk := mul_le_neg_of_nonneg_of_le_neg_one (2 * cap v + 1) (pol cap u v) hm hp
    omega

theorem independent_of_pol_zero {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S)
    (hp : pol cap u v = 0) : Independent cap u v := by
  intro a b hb
  have e := cap_expand hL a b u v
  rw [hp] at e
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add] at e
  have hv : 0 ≤ a * (a * (4 * cap v)) := by
    rw [← Int.mul_assoc]
    exact Int.mul_nonneg (int_sq_nonneg a) (by have := hN v; omega)
  omega

theorem independent_iff_pol_zero {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S) :
    Independent cap u v ↔ pol cap u v = 0 :=
  ⟨pol_eq_zero_of_independent hL hN u v, independent_of_pol_zero hL hN u v⟩

/-- S7. The law implies reciprocity. -/
theorem reciprocity_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) : Reciprocity cap := by
  intro u v h
  apply independent_of_pol_zero hL hN
  rw [pol_symm hL]
  exact pol_eq_zero_of_independent hL hN u v h

/-- S7. The law implies the bit clause for additive probes bounded by the capacity. -/
theorem bit_clause_of_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (u v : Staging S) (hu : cap u ≤ 1) (hv : cap v ≤ 1) :
    BitClause (f u) (g u) (f v) (g v) := by
  unfold BitClause
  have h1 := hfb (vadd u v)
  have h2 := hgb (vsub u v)
  rw [hf] at h1
  rw [hg] at h2
  have h3 := hL u v
  omega

/-- S7. The law implies `S² ≤ 8` for additive probes bounded by the capacity. -/
theorem chsh_sq_le_eight_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (u v : Staging S) (hu : cap u ≤ 1) (hv : cap v ≤ 1) :
    (f u + g u + f v - g v) * (f u + g u + f v - g v) ≤ 8 :=
  chsh_sq_le_eight_of_bitClause (f u) (g u) (f v) (g v)
    (bit_clause_of_law hL f g hf hg hfb hgb u v hu hv)

end OmegaCodex.Recovery
```

## 4. `O/lean4/OmegaCodex/Bridge.lean`

```lean
import OmegaCodex.Recovery
import WitnessedDifference.GaussianIntQuantumReadout
import WitnessedDifference.DaggerObserverPairing

/-!
# One Way of Seeing — bridge: pair scalars, readouts, and one mechanism

The pair type for `a + b√2`, the readout non-uniqueness (S5), the bridge between the
two-sector capacity, DER-61's pairing, DER-62's identities and the moves (S8), and
the finite forms of the three negative boundaries.
-/

namespace OmegaCodex.Bridge

open OmegaCodex.Core OmegaCodex.Recovery

/-! ## The pair type for `a + b√2` -/

structure Rt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def rt2zero : Rt2 := ⟨0, 0⟩
def rt2one : Rt2 := ⟨1, 0⟩
def sqrt2 : Rt2 := ⟨0, 1⟩
def rt2add (x y : Rt2) : Rt2 := ⟨x.a + y.a, x.b + y.b⟩
def rt2sub (x y : Rt2) : Rt2 := ⟨x.a - y.a, x.b - y.b⟩
def rt2mul (x y : Rt2) : Rt2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def rt2conj (x : Rt2) : Rt2 := ⟨x.a, - x.b⟩
def rt2double (x : Rt2) : Rt2 := ⟨2 * x.a, 2 * x.b⟩

/-- Positivity of `a + b√2`, decided by integer comparisons only. -/
def rt2pos (x : Rt2) : Prop :=
  (0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
  (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))

instance (x : Rt2) : Decidable (rt2pos x) :=
  inferInstanceAs (Decidable ((0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
    (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))))

def rt2lt (x y : Rt2) : Prop := rt2pos (rt2sub y x)

instance (x y : Rt2) : Decidable (rt2lt x y) := inferInstanceAs (Decidable (rt2pos (rt2sub y x)))

theorem sqrt2_squares_to_two : rt2mul sqrt2 sqrt2 = ⟨2, 0⟩ := by decide

theorem conj_involutive (x : Rt2) : rt2conj (rt2conj x) = x := by
  cases x
  simp only [rt2conj, Int.neg_neg]

theorem sqrt2_times (x : Rt2) : rt2mul sqrt2 x = ⟨2 * x.b, x.a⟩ := by
  cases x with
  | mk p q =>
    simp only [rt2mul, sqrt2, Rt2.mk.injEq]
    constructor <;> omega

theorem rt2double_add (x y : Rt2) :
    rt2add (rt2double x) (rt2double y) = rt2double (rt2add x y) := by
  cases x
  cases y
  simp only [rt2add, rt2double, Rt2.mk.injEq]
  constructor <;> omega

/-! ## S5: readouts on pair scalars -/

/-- The quadratic readout on a pair scalar. -/
def gQuad (x : Rt2) : Rt2 := rt2mul x x
/-- The conjugate readout: the square of the conjugate. -/
def gConj (x : Rt2) : Rt2 := rt2mul (rt2conj x) (rt2conj x)
/-- Twice the midpoint mixture of the quadratic and the conjugate readouts. -/
def gMid2 (x : Rt2) : Rt2 := rt2add (gQuad x) (gConj x)

/-- The two-sector comparison on pair scalars, scaled by `√2` instead of divided. -/
def cmpPlus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2add x y)
def cmpMinus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2sub x y)

/-- S5 (quartic). On `(3, 4, 0)/5` the quartic total goes from `337/625 = 1348/2500` to
`9608/10000 = 2402/2500` under the comparison `(7√2/10, −√2/10, 0)`, while the quadratic
total stays `1`. Denominators: `5` before, `10` after. -/
theorem quartic_rival_not_conserved :
    (3 * 3 + 4 * 4 + 0 * 0 : Int) = 25 ∧
    (3 * 3 * (3 * 3) + 4 * 4 * (4 * 4) + 0 * 0 * (0 * 0) : Int) = 337 ∧
    rt2add (gQuad ⟨0, 7⟩) (gQuad ⟨0, -1⟩) = ⟨100, 0⟩ ∧
    rt2add (gQuad (gQuad ⟨0, 7⟩)) (gQuad (gQuad ⟨0, -1⟩)) = ⟨9608, 0⟩ ∧
    (25 * (10 * 10) : Int) = 100 * (5 * 5) ∧
    (337 * (10 * 10 * (10 * 10)) : Int) ≠ 9608 * (5 * 5 * (5 * 5)) ∧
    (337 * 4 : Int) = 1348 ∧ (9608 : Int) = 2402 * 4 := by
  decide

/-- The conjugate state `c = ((−3 − 8√2)/17, (12 − 2√2)/17)`, numerators over 17. -/
def c1 : Rt2 := ⟨-3, -8⟩
def c2 : Rt2 := ⟨12, -2⟩

/-- S5 (conjugate). All three readouts sum to `289/289 = 1`, with distinct sector weights;
the midpoint rule reads `1 + √2 ↦ 3` and `3 + 2√2 ↦ 17` (`gMid2` is twice the midpoint). -/
theorem conjugate_state_divergence :
    gQuad c1 = ⟨137, 48⟩ ∧ gQuad c2 = ⟨152, -48⟩ ∧
    gConj c1 = ⟨137, -48⟩ ∧ gConj c2 = ⟨152, 48⟩ ∧
    rt2add (gQuad c1) (gQuad c2) = ⟨289, 0⟩ ∧ rt2add (gConj c1) (gConj c2) = ⟨289, 0⟩ ∧
    gConj c1 ≠ gQuad c1 ∧
    gMid2 c1 = ⟨274, 0⟩ ∧ gMid2 c2 = ⟨304, 0⟩ ∧ rt2add (gMid2 c1) (gMid2 c2) = ⟨578, 0⟩ ∧
    gMid2 ⟨1, 1⟩ = ⟨6, 0⟩ ∧ gMid2 ⟨3, 2⟩ = ⟨34, 0⟩ ∧ (6 * 6 : Int) ≠ 2 * 34 := by
  decide

/-- S5 (order). `0 < √2 − 1 < 1` while the conjugate readout gives `3 + 2√2 > 1` and the
midpoint gives `3 > 1`. -/
theorem conjugate_readout_reverses_order :
    rt2pos ⟨-1, 1⟩ ∧ rt2lt ⟨-1, 1⟩ ⟨1, 0⟩ ∧
    gConj ⟨-1, 1⟩ = ⟨3, 2⟩ ∧ gConj ⟨1, 0⟩ = ⟨1, 0⟩ ∧ rt2lt ⟨1, 0⟩ ⟨3, 2⟩ ∧
    gMid2 ⟨-1, 1⟩ = ⟨6, 0⟩ ∧ rt2lt ⟨2, 0⟩ ⟨6, 0⟩ := by
  decide

theorem cross_identity (x y z w : Int) :
    (x + y) * (z + w) + (x - y) * (z - w) = 2 * (x * z + y * w) := by
  have h1 : (x + y) * (z + w) = x * z + x * w + y * z + y * w := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (x - y) * (z - w) = x * z - x * w - y * z + y * w := by
    have hx : x - y = x + -y := Int.sub_eq_add_neg
    have hz : z - w = z + -w := Int.sub_eq_add_neg
    rw [hx, hz, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- S5. The quadratic readout conserves the comparison total on all pair scalars
(componentwise: DER-62's two-point identity and the cross identity). -/
theorem quadratic_readout_conserves (x y : Rt2) :
    rt2add (gQuad (rt2add x y)) (gQuad (rt2sub x y)) =
      rt2double (rt2add (gQuad x) (gQuad y)) := by
  cases x with
  | mk p q =>
    cases y with
    | mk r s =>
      simp only [gQuad, rt2mul, rt2add, rt2sub, rt2double, Rt2.mk.injEq]
      have h1 := WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity p r
      have h2 := WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity q s
      have h3 := cross_identity p r q s
      have h4 := cross_identity q s p r
      constructor
      · omega
      · omega

/-- S5, S7. The quadratic readout is `√2`-homogeneous. -/
theorem quadratic_readout_sqrt2_homogeneous (x : Rt2) :
    gQuad (rt2mul sqrt2 x) = rt2double (gQuad x) := by
  rw [sqrt2_times]
  cases x with
  | mk p q =>
    simp only [gQuad, rt2mul, rt2double, Rt2.mk.injEq]
    constructor
    · rw [four_sq q]
      omega
    · rw [Int.mul_assoc 2 q p, Int.mul_comm p (2 * q), Int.mul_assoc 2 q p]
      have hc : p * q = q * p := Int.mul_comm p q
      omega

theorem quadratic_readout_conserves_normalized (x y : Rt2) :
    rt2add (gQuad (cmpPlus x y)) (gQuad (cmpMinus x y)) =
      rt2double (rt2double (rt2add (gQuad x) (gQuad y))) := by
  unfold cmpPlus cmpMinus
  rw [quadratic_readout_sqrt2_homogeneous, quadratic_readout_sqrt2_homogeneous,
    rt2double_add, quadratic_readout_conserves]

/-- The `√2`-homogeneity clause for a readout on pair scalars (row 4.3, S7). -/
def Sqrt2Homogeneous (g : Rt2 → Rt2) : Prop := ∀ x, g (rt2mul sqrt2 x) = rt2double (g x)

theorem quadratic_readout_is_sqrt2_homogeneous : Sqrt2Homogeneous gQuad :=
  quadratic_readout_sqrt2_homogeneous

def grid : List Int := [-2, -1, 0, 1, 2]

def conservesOn (g : Rt2 → Rt2) (x y : Rt2) : Bool :=
  decide (rt2add (g (cmpPlus x y)) (g (cmpMinus x y)) =
    rt2double (rt2double (rt2add (g x) (g y))))

/-- S5. The 625-pair grid: the quadratic, conjugate, and midpoint readouts all conserve
the comparison total. -/
theorem conservation_on_grid :
    (grid.all fun p => grid.all fun q => grid.all fun r => grid.all fun s =>
      conservesOn gQuad ⟨p, q⟩ ⟨r, s⟩ && conservesOn gConj ⟨p, q⟩ ⟨r, s⟩ &&
        conservesOn gMid2 ⟨p, q⟩ ⟨r, s⟩) = true := by
  decide

theorem conjugate_sqrt2_homogeneous_on_grid :
    (grid.all fun p => grid.all fun q =>
      decide (gConj (rt2mul sqrt2 ⟨p, q⟩) = rt2double (gConj ⟨p, q⟩))) = true := by
  decide

/-! ## S8: one mechanism -/

/-- The two-sector quadratic capacity. -/
def quadCapacity (u : Staging Bool) : Int := u false * u false + u true * u true

/-- S8. The quadratic capacity satisfies the law: it is DER-62's two-point identity
on each sector. -/
theorem quadCapacity_conserves : CapacityConservation quadCapacity := by
  intro u v
  have hx :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u false) (v false)
  have hy :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u true) (v true)
  show (u false + v false) * (u false + v false) + (u true + v true) * (u true + v true) +
      ((u false - v false) * (u false - v false) + (u true - v true) * (u true - v true)) =
    2 * (u false * u false + u true * u true + (v false * v false + v true * v true))
  omega

theorem quadCapacity_nonneg : Nonneg quadCapacity := fun u =>
  Int.add_nonneg (int_sq_nonneg (u false)) (int_sq_nonneg (u true))

theorem quadCapacity_reciprocity : Reciprocity quadCapacity :=
  reciprocity_of_law quadCapacity_conserves quadCapacity_nonneg

/-- S8. The counting capacity of the two-sector account fails the law. -/
theorem countCapacity_violates_law : ¬ CapacityConservation countCapacity := by
  intro h
  exact absurd (h e1 e2) (by decide)

theorem polarization_identity (p q : Int) :
    (p + q) * (p + q) - (p + -q) * (p + -q) = 4 * (p * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  have h3 : q * p = p * q := Int.mul_comm q p
  omega

theorem sum_sq_identity (p q : Int) :
    (p + q) * (p + q) + (p + -q) * (p + -q) = 2 * (p * p + q * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  omega

open WitnessedDifference.AdditiveTensorCompletion WitnessedDifference.DaggerObserverPairing in
/-- S8. DER-61's pairing is the polarization of its own self-pairing. -/
theorem gram_pairing_is_polarization {X : Type} (L : Observation X) (a b : Signed X) :
    4 * observerPairing L a b =
      observerPairing L (signedAdd a b) (signedAdd a b) -
        observerPairing L (signedSub a b) (signedSub a b) := by
  unfold observerPairing signedSub
  rw [L.map_add, L.map_add, L.map_neg]
  cases hp : L.toFun a with
  | mk p1 p2 =>
    cases hq : L.toFun b with
    | mk q1 q2 =>
      simp only [dot, vecAdd, vecNeg]
      have h1 := polarization_identity p1 q1
      have h2 := polarization_identity p2 q2
      omega

open WitnessedDifference.AdditiveTensorCompletion WitnessedDifference.DaggerObserverPairing in
/-- S8. DER-61's self-pairing satisfies the law. -/
theorem gram_capacity_conserves {X : Type} (L : Observation X) (a b : Signed X) :
    observerPairing L (signedAdd a b) (signedAdd a b) +
        observerPairing L (signedSub a b) (signedSub a b) =
      2 * (observerPairing L a a + observerPairing L b b) := by
  unfold observerPairing signedSub
  rw [L.map_add, L.map_add, L.map_neg]
  cases hp : L.toFun a with
  | mk p1 p2 =>
    cases hq : L.toFun b with
    | mk q1 q2 =>
      simp only [dot, vecAdd, vecNeg]
      have h1 := sum_sq_identity p1 q1
      have h2 := sum_sq_identity p2 q2
      omega

/-- S8. No integer scalar squares to 2 (DER-62's 2-adic obstruction, imported). -/
theorem no_integer_scalar_squares_to_two : ¬ ∃ s : Int, s * s = 2 := by
  rintro ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    omega
  have h := WitnessedDifference.GaussianIntQuantumReadout.int_two_mul_sq_ne_sq 1 s hs0
  apply h
  rw [hs]
  decide

/-- S8. No integer scalar brings the shared part of `e1, e2` to unit capacity. -/
theorem shared_part_has_no_integer_normalizer : ¬ ∃ s : Int, s * s * 2 = 1 := by
  rintro ⟨s, hs⟩
  omega

/-- S8. What the law yields without continuity: the polarized pairing with symmetry,
additivity, integer homogeneity, and the self-pairing identity. This is the pairing
IMG-03 asks for; what IMG-03 lacks is the law itself, which the counting capacity
fails (`countCapacity_violates_law`). -/
theorem pairing_from_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap) :
    (∀ u v, pol cap u v = pol cap v u) ∧
    (∀ x y z, pol cap (vadd x y) z = pol cap x z + pol cap y z) ∧
    (∀ (t : Int) x z, pol cap (vsmul t x) z = t * pol cap x z) ∧
    (∀ u, pol cap u u = 4 * cap u) :=
  ⟨pol_symm hL, pol_add_left hL, pol_smul_left hL, pol_self hL⟩

/-! ## Negative boundaries: finite forms -/

/-- B1. The third-order sum of the counting cost vanishes on nonnegative stagings; the
same cost reaches the readout sum 4 (`pr_account_reaches_four`). -/
theorem counting_third_order_sum_zero (u v w : Staging Bool)
    (hu : NonnegPair u) (hv : NonnegPair v) (hw : NonnegPair w) :
    countCost (vadd (vadd u v) w) - countCost (vadd u v) - countCost (vadd u w) -
        countCost (vadd v w) + countCost u + countCost v + countCost w = 0 := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  have hf := iabs_third_order_sum_zero (u false) (v false) (w false) hu1 hv1 hw1
  have ht := iabs_third_order_sum_zero (u true) (v true) (w true) hu2 hv2 hw2
  show iabs (u false + v false + w false) + iabs (u true + v true + w true) -
      (iabs (u false + v false) + iabs (u true + v true)) -
      (iabs (u false + w false) + iabs (u true + w true)) -
      (iabs (v false + w false) + iabs (v true + w true)) +
      (iabs (u false) + iabs (u true)) + (iabs (v false) + iabs (v true)) +
      (iabs (w false) + iabs (w true)) = 0
  omega

/-- B2. An indefinite capacity that satisfies the law. -/
def indefiniteCapacity (u : Staging Bool) : Int :=
  u false * u false + 4 * (u false * u true) + u true * u true

theorem indefinite_capacity_conserves : CapacityConservation indefiniteCapacity := by
  intro u v
  have h1 :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u false) (v false)
  have h2 :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u true) (v true)
  have h3 := cross_identity (u false) (v false) (u true) (v true)
  show (u false + v false) * (u false + v false) + 4 * ((u false + v false) * (u true + v true)) +
        (u true + v true) * (u true + v true) +
      ((u false - v false) * (u false - v false) + 4 * ((u false - v false) * (u true - v true)) +
        (u true - v true) * (u true - v true)) =
    2 * (u false * u false + 4 * (u false * u true) + u true * u true +
      (v false * v false + 4 * (v false * v true) + v true * v true))
  omega

/-- B2. Nonnegativity on `e1`, `e2`, `e1 + e2` does not give a positive pairing: the
capacity of `e1 − e2` is `−2`. -/
theorem weak_positivity_does_not_give_pairing :
    0 ≤ indefiniteCapacity e1 ∧ 0 ≤ indefiniteCapacity e2 ∧
    0 ≤ indefiniteCapacity (vadd e1 e2) ∧ indefiniteCapacity (vsub e1 e2) < 0 := by
  decide

/-- B3. No cost-preserving symmetry of the counting account sends `e1` to `(1, 1)`. -/
theorem no_counting_symmetry_mixes_sectors :
    ¬ ∃ T : Staging Bool → Staging Bool,
      (∀ u v, T (vadd u v) = vadd (T u) (T v)) ∧ (∀ u, T (vneg u) = vneg (T u)) ∧
      (∀ u, countCost (T u) = countCost u) ∧ T e1 = fplus := by
  rintro ⟨T, _, _, hc, hT⟩
  have h := hc e1
  rw [hT] at h
  exact absurd h (by decide)

end OmegaCodex.Bridge
```

## 5. Lemma-name dependencies and compile risks

Every proof uses only tactics and lemma names already exercised by receipted modules of `O`, or standard core names. Items marked "new" were not seen in the reproduced sources; each has a local fallback.

| Dependency | Where used | Evidence | Fallback if the name differs |
|---|---|---|---|
| `Int.add_mul`, `Int.mul_add`, `Int.sub_eq_add_neg`, `Int.mul_neg`, `Int.neg_mul`, `Int.neg_neg`, `Int.mul_nonneg`, `Int.natCast_nonneg`, `Int.mul_assoc`, `Int.mul_comm`, `Int.mul_eq_zero`, `Int.natAbs_mul` | expansions, `int_sq_nonneg` | DER-61, DER-62 sources (Witnessed) | none needed |
| `Int.mul_one`, `Int.one_mul`, `Int.mul_zero`, `Int.zero_mul`, `Int.add_zero`, `Int.zero_add`, `Int.add_nonneg`, `Int.le_refl` | throughout | DER-62 `simp only` sets (Witnessed) | none needed |
| `if_pos`, `if_neg`, `split`, `rename_i`, `by_cases` (with `DecidableEq S` in scope) | S1, `sector_bound` | core tactics (Supplied) | — |
| `List.mem_cons`, `List.mem_cons_self` (implicit arguments), `List.mem_cons_of_mem` | S1 | DER-34 source (Witnessed) | — |
| `Int.natAbs_eq : ∀ a, a = ↑a.natAbs ∨ a = -↑a.natAbs` | `pol_smul_left` | core (new) | `cases t` with `Int.negSucc_eq` and `Int.neg_mul` |
| `omega` on casts `↑(n+1) = ↑n + 1`, `↑(0:Nat) = 0` | `vsmul_succ`, `vsmul_zero_cast`, `pol_smul_nat` | core omega supports `Nat → Int` casts (Supplied) | `rfl`; `Int.natCast_succ` |
| `GroupHom.map_add`, `GroupHom.map_neg`, `cases h : L.toFun a with | mk …`, `simp only [dot, vecAdd, vecNeg]` reducing `ivec2Group.add` | S8 bridge | DER-61 `observed_sub_eq_zero_iff` (Witnessed) | — |
| `rw` closes only syntactic goals (reducible `rfl`); finishing tactics follow non-syntactic goals | throughout | core `rw` macro (Supplied) | add or drop a final `decide`/`omega` |
| `decide` on the 625-pair grid and the 25-pair grid | S5 | DER-62 `decide` on 15 pair-scalar conjuncts (Witnessed); size untested | split the grid into five theorems |
| `simp only [gQuad, rt2mul, rt2double, Rt2.mk.injEq]` output shape | `quadratic_readout_sqrt2_homogeneous` | DER-63 `congr 1 <;> omega` pattern (Witnessed) | explicit `show` of the two components |
| `first | decide | (exact absurd h3 (by decide)) | …` | `signed_permutation_of_counting_invariant` | core `first` (Supplied) | 16 explicit branches |

Axiom expectation after `#print axioms`: `decide`-only theorems report no axioms; theorems using `funext`, `omega`, or `simp` report `propext` and `Quot.sound`; none reports `Classical.choice` (every case split uses a `Decidable` instance in scope). The receipts will record the actual lists.

## 6. Registration plan (Phase 4 details to follow)

| Item | Plan |
|---|---|
| `lakefile.toml` | new `[[lean_lib]] name = "OmegaCodex"`, `srcDir = "lean"`, `roots = ["OmegaCodex.Core", "OmegaCodex.Recovery", "OmegaCodex.Bridge"]`; `Bridge` imports `WitnessedDifference.GaussianIntQuantumReadout` and `WitnessedDifference.DaggerObserverPairing` |
| Receipts | `dag/derivations/06_wdp/lean_receipts/omega_codex_core_verification.json`, `dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json`, `dag/derivations/06_wdp/lean_receipts/omega_codex_bridge_verification.json`; axiom policy `propext`, `Quot.sound` |
| DAG nodes (proposal) | DER-83 (Core: S1, S2, S3, S6, list dual bound, B1 one-sector), DER-84 (Recovery: S4, S7), DER-85 (Bridge: S5, S8, boundaries); OWE-14 `reciprocity_admission`, OWE-15 `capacity_conservation_admission`, OWE-17 `sqrt2_homogeneity_admission`; layer `8_ONE_WAY_OF_SEEING_SEAM`; edges from DER-51, DER-61, DER-62, DER-27, DER-14 to the new DER nodes, and from DER-84/78 and the new OWE nodes to IMG-03, IMG-04; IMG-03 stays IMAGINED with the reason "the law is not derived from the counting cost; `countCapacity_violates_law`" |
| Python | `scripts/check_omega_codex_seam.py`: independent integer recomputation of the readout tables, `chsh = 4`, the bit clause on both tables, the quartic numbers (1348/2500, 2402/2500), the conjugate state, the 625-pair grid, the eight signed permutation pairs, and rational-grid independence checks for `(1, 0)` versus `(1, −1)` |
| Tests | `tests/test_omega_codex_seam.py` (`unittest`): the same values plus mutation cases (a wrong table entry, a probe outside the bound, a non-conserving readout, a mixing map) must be rejected |
| Validation | `python scripts/validate_derivation_dag.py --run-checks`; `OMEGA_TEST_LEAN_MUTATIONS=1 python -m unittest discover -s tests -p "test_lean_receipts.py" -v` |

## 7. Gaps between the brief and this proposal

| Brief item | Proposal | Reason |
|---|---|---|
| S1 "disjoint-support additivity and symmetry force the l1 cost" | adds nonnegative homogeneity as a third hypothesis | without it a sector cost `g_i (u i)` with `g_i` arbitrary even satisfies additivity and symmetry; the atlas file's real-scalar hypotheses are read at implementation (A5) |
| S3 "for all rational t" | cleared-denominator quantifier over `a b : Int, 0 < b` | house style; equivalent for `b > 0` |
| S7 "Q-homogeneous" | integer homogeneity `pol (t•u) v = t · pol u v`; the rational case is this with cleared denominators | no rational type in the chain |
| S7 "homogeneity for the scalar √2" | `Sqrt2Homogeneous` as a separate clause; derived for the quadratic readout on pair scalars, Witnessed on the grid for the conjugate, priced as `sqrt2_homogeneity_admission` for an abstract law | the ordering argument that forces it for an arbitrary law is not written natively |
| S7 "Reciprocity … as Props over abstract comparison data" | data = `Staging S` with pointwise operations and `cap : Staging S → Int`; `Doubling` and `Nonneg` are explicit hypotheses | abstract groups would need rewriting with group laws; pointwise operations let `omega` carry the identities |
| S8 "derive IMG-03's admission from the two moves, or re-type the moves as OWE admissions" | re-type: the pairing exists under the law (`pairing_from_law`); the law is not forced by counting (`countCapacity_violates_law`); IMG-03 stays IMAGINED, three OWE nodes are added | the honest outcome of the audit's finding 2 |
| S8 "DER-62's two-point identity over Z[i]" | the `Int` form `parseval_two_point_identity` is imported and used per component (A6) | the reproduced theorem is over `Int` |
| S8 "DER-51's duality" | native list form `pairingOn_le_costOn` in `Core`, linked to DER-51 by a DAG edge rather than an import | DER-51's definitions are not in the reproduced sources; importing blind would be a compile risk |
| Three negative boundaries "port as theorems" | finite forms Derived (B1, B2, B3) with the literature statements Supplied | the literature statements concern continuous objects the chain does not declare |

## 8. Stop point 3

Decisions requested before implementation starts (one slice per build, each with its `#print axioms`, receipt, DAG node, Python check, test, lakefile line, and a gap report):

1. The arithmetic representation of section 0 (no rational type; `Rt2` pairs scaled by `√2` rather than divided).
2. The three-hypothesis form of S1 and the three-module layout (Core, Recovery, Bridge) with the names in section 1.
3. The S8 outcome: IMG-03 stays IMAGINED; the moves and `√2`-homogeneity become priced OWE admissions.
4. Build order: Core (S1–S3, S6) first, then Recovery (S4, S7), then Bridge (S5, S8, B1–B3). Each compile failure on a "new" dependency of section 5 is repaired with the listed fallback and reported.

