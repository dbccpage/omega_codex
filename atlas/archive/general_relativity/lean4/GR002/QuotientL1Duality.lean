import GR002.ExactRat
import GR002.RestrictionContractivity
import GR002.NonlinearL1Bound

/-!
# Quotient `ℓ¹` Weak LP Duality, Gauge Invariance, and Zero-Gap Optimality

Formalizes over exact rationals `Q` (`GR002.ExactRat`):
1. **Gauge-pairing invariance:** if `D^T y = 0`, then `⟨y, ω + D β⟩ = ⟨y, ω⟩`.
2. **Weak LP duality:** if `‖y‖_∞ ≤ 1` and `D^T y = 0`, then
   `⟨y, ω⟩ ≤ ‖ω - D α‖₁` for every repair `α`, hence `⟨y, ω⟩ ≤ φ` for any
   infimum `IsRepairInf ... ω φ`.
3. **Gauge invariance of the quotient functional:** shifting `ω ↦ ω + D β`
   shifts `repairCost` by `α ↦ α - β` and preserves `IsRepairInf` and
   `IsRepairMin`.
4. **Zero-gap and complementary-slackness optimality:** if `‖y‖_∞ ≤ 1`,
   `D^T y = 0`, and `‖ω - D α‖₁ = ⟨y, ω⟩` (in particular whenever
   `y_i (ω_i - (D α)_i) = |ω_i - (D α)_i|` for all `i`), then `α` attains the
   global minimum `IsRepairMin`.
5. **Weighted `List E` counterparts:** `weightedDualBox`, `dualAnnihilates`,
   `weighted_weak_lp_duality`, `weighted_quotient_inf_ge_dual`, and
   `weighted_zero_gap_optimality`.
6. **Concrete rational-dual witness:** `D = [[1], [2]]`, `ω = [1, 0]`,
   `α = [0]`, `y = [1, -1/2]`, where the optimum `1` is certified by a
   non-integral dual vector while every `{ -1, 0, 1 }`-valued annihilating
   vector gives `0 < 1`.

Scope boundary: proves weak duality, gauge invariance, and sufficiency of a
zero-gap primal-dual pair; does **not** formalize strong LP duality existence
(`∃ y α, gap = 0`), which is certified per instance in Python (`exact_lp.py`).
AuthorityEffect: None.
-/

namespace GR002.QuotientL1Duality

open GR002.ExactRat
open GR002.RestrictionContractivity
open GR002.NonlinearL1Bound

/-! ### Part 1: Unweighted `ℓ¹` Quotient Duality over `QVec` -/

theorem dotVec_vzero_left {n : Nat} (v : QVec n) : dotVec vzero v = 0 := by
  dsimp [dotVec, vzero]
  apply sumOver_eq_zero_of_all_zero
  intro i _
  exact Q.zero_mul (v i)

theorem vadd_vsub_cancel {n : Nat} (α β : QVec n) : vadd (vsub α β) β = α := by
  funext i
  dsimp [vadd, vsub]
  rat_ring

theorem vsub_vadd_cancel {n : Nat} (α β : QVec n) : vsub (vadd α β) β = α := by
  funext i
  dsimp [vadd, vsub]
  rat_ring

theorem vsub_add_mulVec {m n : Nat} (D : Mat m n) (ω : QVec m) (α β : QVec n) :
    vsub (vadd ω (mulVec D β)) (mulVec D α) = vsub ω (mulVec D (vsub α β)) := by
  rw [mulVec_sub]
  funext i
  dsimp [vadd, vsub]
  rat_ring

/-- Gauge-pairing invariance: if `D^T y = 0`, then `y^T (ω + D β) = y^T ω`. -/
theorem gauge_pairing_invariant {m n : Nat} (D : Mat m n) (y ω : QVec m) (β : QVec n)
    (hD : mulVec (transpose D) y = vzero) :
    dotVec y (vadd ω (mulVec D β)) = dotVec y ω := by
  rw [dotVec_add_right, dotVec_mulVec_transpose, hD, dotVec_vzero_left, Q.add_zero]

/-- Weak LP duality: `‖y‖_∞ ≤ 1` and `D^T y = 0` imply `y^T ω ≤ ‖ω - D α‖₁`. -/
theorem weak_lp_duality {m n : Nat} (D : Mat m n) (y ω : QVec m) (α : QVec n)
    (hy : linfBound y 1)
    (hD : mulVec (transpose D) y = vzero) :
    dotVec y ω ≤ l1Norm (vsub ω (mulVec D α)) := by
  have hle := dotVec_le_l1Norm_of_linf_le_one y (vsub ω (mulVec D α)) hy
  have hpair : dotVec y (vsub ω (mulVec D α)) = dotVec y ω := by
    rw [dotVec_sub_right, dotVec_mulVec_transpose, hD, dotVec_vzero_left]
    rat_ring
  rwa [hpair] at hle

/-- Unit-weight `repairCost` over `List.finRange m` equals `l1Norm (ω - D α)`. -/
theorem repairCost_unit_eq_l1Norm {m n : Nat} (D : Mat m n) (ω : QVec m) (α : QVec n) :
    repairCost (List.finRange m) (fun _ => (1 : Q)) (mulVec D) ω α =
      l1Norm (vsub ω (mulVec D α)) := by
  dsimp [repairCost, weightedL1, l1Norm, sumFin, vsub]
  apply sumOver_congr
  intro i _
  exact Q.one_mul (qabs (ω i - mulVec D α i))

/-- Any dual feasible `y` lower-bounds any infimum `IsRepairInf` of the unit `ℓ¹` problem. -/
theorem quotient_inf_ge_dual_pairing {m n : Nat} (D : Mat m n) (y ω : QVec m) (phi : Q)
    (hy : linfBound y 1)
    (hD : mulVec (transpose D) y = vzero)
    (hinf : IsRepairInf (List.finRange m) (fun _ => (1 : Q)) (mulVec D) ω phi) :
    dotVec y ω ≤ phi := by
  apply hinf.2 (dotVec y ω)
  intro α
  rw [repairCost_unit_eq_l1Norm]
  exact weak_lp_duality D y ω α hy hD

/-- Shifting `ω ↦ ω + D β` shifts `repairCost` by `α ↦ α - β` for any weights `w`. -/
theorem repairCost_gauge_shift {m n : Nat} (w : Fin m → Q) (D : Mat m n)
    (ω : QVec m) (α β : QVec n) :
    repairCost (List.finRange m) w (mulVec D) (vadd ω (mulVec D β)) α =
      repairCost (List.finRange m) w (mulVec D) ω (vsub α β) := by
  dsimp [repairCost, weightedL1]
  apply sumOver_congr
  intro i _
  have hsub : vadd ω (mulVec D β) i - mulVec D α i = ω i - mulVec D (vsub α β) i := by
    have h := congrFun (vsub_add_mulVec D ω α β) i
    exact h
  rw [hsub]

/-- `IsRepairInf` is invariant under gauge shifts `ω ↦ ω + D β`. -/
theorem isRepairInf_gauge_invariant {m n : Nat} (w : Fin m → Q) (D : Mat m n)
    (ω : QVec m) (β : QVec n) (phi : Q) :
    IsRepairInf (List.finRange m) w (mulVec D) ω phi ↔
      IsRepairInf (List.finRange m) w (mulVec D) (vadd ω (mulVec D β)) phi := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro α
      rw [repairCost_gauge_shift]
      exact h.1 (vsub α β)
    · intro b hb
      apply h.2 b
      intro α
      have hshift := repairCost_gauge_shift w D ω (vadd α β) β
      rw [vsub_vadd_cancel] at hshift
      rw [← hshift]
      exact hb (vadd α β)
  · intro h
    refine ⟨?_, ?_⟩
    · intro α
      have hshift := repairCost_gauge_shift w D ω (vadd α β) β
      rw [vsub_vadd_cancel] at hshift
      rw [← hshift]
      exact h.1 (vadd α β)
    · intro b hb
      apply h.2 b
      intro α
      rw [repairCost_gauge_shift]
      exact hb (vsub α β)

/-- `IsRepairMin` is invariant under gauge shifts `ω ↦ ω + D β`. -/
theorem isRepairMin_gauge_invariant {m n : Nat} (w : Fin m → Q) (D : Mat m n)
    (ω : QVec m) (β : QVec n) (phi : Q) :
    IsRepairMin (List.finRange m) w (mulVec D) ω phi ↔
      IsRepairMin (List.finRange m) w (mulVec D) (vadd ω (mulVec D β)) phi := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro α
      rw [repairCost_gauge_shift]
      exact h.1 (vsub α β)
    · rcases h.2 with ⟨α, hα⟩
      refine ⟨vadd α β, ?_⟩
      rw [repairCost_gauge_shift, vsub_vadd_cancel]
      exact hα
  · intro h
    refine ⟨?_, ?_⟩
    · intro α
      have hshift := repairCost_gauge_shift w D ω (vadd α β) β
      rw [vsub_vadd_cancel] at hshift
      rw [← hshift]
      exact h.1 (vadd α β)
    · rcases h.2 with ⟨α, hα⟩
      refine ⟨vsub α β, ?_⟩
      rw [← repairCost_gauge_shift]
      exact hα

/-- Zero-gap sufficiency: matching dual pairing `y^T ω` and primal cost `‖ω - D α‖₁`
certifies global optimality `IsRepairMin`. -/
theorem zero_gap_optimality_sufficient {m n : Nat} (D : Mat m n) (y ω : QVec m) (α : QVec n)
    (hy : linfBound y 1)
    (hD : mulVec (transpose D) y = vzero)
    (hgap : l1Norm (vsub ω (mulVec D α)) = dotVec y ω) :
    IsRepairMin (List.finRange m) (fun _ => (1 : Q)) (mulVec D) ω (dotVec y ω) := by
  refine ⟨?_, ?_⟩
  · intro α'
    rw [repairCost_unit_eq_l1Norm]
    exact weak_lp_duality D y ω α' hy hD
  · refine ⟨α, ?_⟩
    rw [repairCost_unit_eq_l1Norm]
    exact hgap

/-- Complementary slackness `y_i (ω_i - (D α)_i) = |ω_i - (D α)_i|` with `D^T y = 0`
implies zero primal-dual gap. -/
theorem complementary_slackness_implies_zero_gap {m n : Nat} (D : Mat m n) (y ω : QVec m)
    (α : QVec n)
    (hD : mulVec (transpose D) y = vzero)
    (hcs : ∀ i : Fin m, y i * (ω i - mulVec D α i) = qabs (ω i - mulVec D α i)) :
    l1Norm (vsub ω (mulVec D α)) = dotVec y ω := by
  have h1 : l1Norm (vsub ω (mulVec D α)) = dotVec y (vsub ω (mulVec D α)) := by
    dsimp [l1Norm, dotVec, vsub, sumFin]
    apply sumOver_congr
    intro i _
    exact (hcs i).symm
  have h2 : dotVec y (vsub ω (mulVec D α)) = dotVec y ω := by
    rw [dotVec_sub_right, dotVec_mulVec_transpose, hD, dotVec_vzero_left]
    rat_ring
  exact h1.trans h2

/-! ### Part 2: Weighted `List E` Counterparts -/

def weightedDualBox {E : Type} (es : List E) (w y : E → Q) : Prop :=
  ∀ e ∈ es, qabs (y e) ≤ w e

def dualAnnihilates {C0 E : Type} (es : List E) (d0 : C0 → E → Q) (y : E → Q) : Prop :=
  ∀ α : C0, sumOver es (fun e => y e * d0 α e) = 0

/-- Weighted gauge-pairing invariance on an arbitrary carrier `es : List E`. -/
theorem weighted_gauge_pairing_invariant {C0 E : Type} (es : List E) (d0 : C0 → E → Q)
    (y ω : E → Q) (β : C0)
    (hann : dualAnnihilates es d0 y) :
    sumOver es (fun e => y e * (ω e + d0 β e)) = sumOver es (fun e => y e * ω e) := by
  have hsplit : sumOver es (fun e => y e * (ω e + d0 β e)) =
      sumOver es (fun e => y e * ω e + y e * d0 β e) := by
    apply sumOver_congr
    intro e _
    exact Q.mul_add (y e) (ω e) (d0 β e)
  rw [hsplit, sumOver_add, hann β, Q.add_zero]

/-- Weighted weak LP duality on an arbitrary carrier `es : List E`. -/
theorem weighted_weak_lp_duality {C0 E : Type} (es : List E) (w : E → Q) (d0 : C0 → E → Q)
    (y ω : E → Q) (α : C0)
    (hbox : weightedDualBox es w y)
    (hann : dualAnnihilates es d0 y) :
    sumOver es (fun e => y e * ω e) ≤ repairCost es w d0 ω α := by
  have hpair : sumOver es (fun e => y e * ω e) =
      sumOver es (fun e => y e * (ω e - d0 α e)) := by
    have hsplit : sumOver es (fun e => y e * (ω e - d0 α e)) =
        sumOver es (fun e => y e * ω e) - sumOver es (fun e => y e * d0 α e) := by
      rw [← sumOver_sub]
      apply sumOver_congr
      intro e _
      exact Q.mul_sub (y e) (ω e) (d0 α e)
    rw [hsplit, hann α]
    rat_ring
  rw [hpair]
  dsimp [repairCost, weightedL1]
  apply sumOver_le
  intro e he
  have hb := (qabs_le_iff_neg_le_and_le (y e) (w e)).mp (hbox e he)
  exact mul_le_weight_mul_qabs (y e) (w e) (ω e - d0 α e) hb.1 hb.2

/-- Weighted dual pairing lower-bounds any `IsRepairInf` on `es : List E`. -/
theorem weighted_quotient_inf_ge_dual {C0 E : Type} (es : List E) (w : E → Q) (d0 : C0 → E → Q)
    (y ω : E → Q) (phi : Q)
    (hbox : weightedDualBox es w y)
    (hann : dualAnnihilates es d0 y)
    (hinf : IsRepairInf es w d0 ω phi) :
    sumOver es (fun e => y e * ω e) ≤ phi := by
  apply hinf.2 (sumOver es (fun e => y e * ω e))
  intro α
  exact weighted_weak_lp_duality es w d0 y ω α hbox hann

/-- Weighted zero-gap sufficiency on `es : List E`. -/
theorem weighted_zero_gap_optimality {C0 E : Type} (es : List E) (w : E → Q) (d0 : C0 → E → Q)
    (y ω : E → Q) (α : C0)
    (hbox : weightedDualBox es w y)
    (hann : dualAnnihilates es d0 y)
    (hgap : repairCost es w d0 ω α = sumOver es (fun e => y e * ω e)) :
    IsRepairMin es w d0 ω (sumOver es (fun e => y e * ω e)) := by
  refine ⟨?_, ⟨α, hgap⟩⟩
  intro α'
  exact weighted_weak_lp_duality es w d0 y ω α' hbox hann

/-! ### Part 3: Concrete Rational-Dual Witness (`D = [[1], [2]], ω = [1, 0], α = [0], y = [1, -1/2]`) -/

private def ratWitnessD : Mat 2 1
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2

private def ratWitnessOmega : QVec 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

private def ratWitnessY : QVec 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -(1 / 2 : Q)

/-- Concrete rational-dual witness: `D = [[1], [2]]`, `ω = [1, 0]` attains
minimum `1` at `α = [0]` certified by `y = [1, -1/2]`, whereas any dual vector
restricted to `{-1, 0, 1}` annihilating `D` must vanish and give pairing `0 < 1`. -/
theorem concrete_rational_dual_witness :
    linfBound ratWitnessY 1 ∧
    mulVec (transpose ratWitnessD) ratWitnessY = vzero ∧
    l1Norm (vsub ratWitnessOmega (mulVec ratWitnessD (vzero : QVec 1))) = 1 ∧
    dotVec ratWitnessY ratWitnessOmega = 1 ∧
    IsRepairMin (List.finRange 2) (fun _ => (1 : Q)) (mulVec ratWitnessD) ratWitnessOmega 1 ∧
    (∀ yInt : QVec 2,
      (∀ i, yInt i = -1 ∨ yInt i = 0 ∨ yInt i = 1) →
      mulVec (transpose ratWitnessD) yInt = vzero →
      dotVec yInt ratWitnessOmega = 0) := by
  have hy : linfBound ratWitnessY 1 := by
    intro i
    match i with
    | ⟨0, _⟩ => dsimp [ratWitnessY]; decide
    | ⟨1, _⟩ => dsimp [ratWitnessY]; decide
  have hD : mulVec (transpose ratWitnessD) ratWitnessY = vzero := by
    funext j
    match j with
    | ⟨0, _⟩ =>
      dsimp [mulVec, transpose, ratWitnessD, ratWitnessY, vzero, sumFin, sumOver]
      decide
  have hl1 : l1Norm (vsub ratWitnessOmega (mulVec ratWitnessD (vzero : QVec 1))) = 1 := by
    dsimp [l1Norm, vsub, ratWitnessOmega, mulVec, ratWitnessD, vzero, sumFin, sumOver]
    decide
  have hdot : dotVec ratWitnessY ratWitnessOmega = 1 := by
    dsimp [dotVec, ratWitnessY, ratWitnessOmega, sumFin, sumOver]
    decide
  have hmin : IsRepairMin (List.finRange 2) (fun _ => (1 : Q))
      (mulVec ratWitnessD) ratWitnessOmega 1 := by
    have h0 := zero_gap_optimality_sufficient ratWitnessD ratWitnessY ratWitnessOmega
      (vzero : QVec 1) hy hD (hl1.trans hdot.symm)
    rwa [hdot] at h0
  refine ⟨hy, hD, hl1, hdot, hmin, ?_⟩
  intro yInt hyInt hDInt
  have h0 := congrFun hDInt ⟨0, by decide⟩
  dsimp [mulVec, transpose, ratWitnessD, vzero, sumFin, sumOver] at h0
  have heq : (1 : Q) * yInt ⟨0, by decide⟩ + (2 * yInt ⟨1, by decide⟩ + 0) = 0 := h0
  have hsum : yInt ⟨0, by decide⟩ + 2 * yInt ⟨1, by decide⟩ = 0 := by
    have : (1 : Q) * yInt ⟨0, by decide⟩ + (2 * yInt ⟨1, by decide⟩ + 0) =
        yInt ⟨0, by decide⟩ + 2 * yInt ⟨1, by decide⟩ := by rat_ring
    rwa [← this]
  have hy0 : yInt ⟨0, by decide⟩ = 0 := by
    rcases hyInt ⟨0, by decide⟩ with h0_neg | h0_zero | h0_pos <;>
    rcases hyInt ⟨1, by decide⟩ with h1_neg | h1_zero | h1_pos
    · rw [h0_neg, h1_neg] at hsum; exact absurd hsum (by decide)
    · rw [h0_neg, h1_zero] at hsum; exact absurd hsum (by decide)
    · rw [h0_neg, h1_pos] at hsum; exact absurd hsum (by decide)
    · rw [h0_zero, h1_neg] at hsum; exact absurd hsum (by decide)
    · exact h0_zero
    · rw [h0_zero, h1_pos] at hsum; exact absurd hsum (by decide)
    · rw [h0_pos, h1_neg] at hsum; exact absurd hsum (by decide)
    · rw [h0_pos, h1_zero] at hsum; exact absurd hsum (by decide)
    · rw [h0_pos, h1_pos] at hsum; exact absurd hsum (by decide)
  change yInt ⟨0, by decide⟩ * 1 + (yInt ⟨1, by decide⟩ * 0 + 0) = 0
  rw [hy0]
  have hres : (0 : Q) * 1 + (yInt ⟨1, by decide⟩ * 0 + 0) = 0 := by rat_ring
  exact hres

end GR002.QuotientL1Duality
