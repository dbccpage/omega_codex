import Gln.GaussianModel.FiniteCovers.Rigidity.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

noncomputable section
namespace FiniteCoverTheory.Rigid.Purity
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory
open Integers (PrimePlace placesOver)
open SlidingFunctions (weights)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ξ : ℕ → ℝ} {B : ℝ}

theorem rarely_mono {ξ' B' P Q} (h : Rarely D ξ B P)
    (l : ∀ j (ω : PrimePlace L), |Real.log ω.1 - ξ' j| ≤ B' ∧ Q j ω → |Real.log ω.1 - ξ j| ≤ B ∧ P j ω) : Rarely D ξ' B' Q :=
  tendsto_nhds_bot_mono' h fun j => measure_mono (l j)

variable (D ξ B) in
def usual : Filter (ℕ × PrimePlace L) := comk (fun S => Rarely D ξ B fun j ω => (j, ω) ∈ S) (by simp [Rarely])
  (fun _ h _ l => rarely_mono h fun _ _ => .imp_right (l ·)) fun _ h _ k =>
    tendsto_nhds_bot_mono' (by simpa using Tendsto.add h k) fun _ =>
      (measure_mono fun _ => and_or_left.1).trans (measure_union_le {_ω | _} {_ω | _})

theorem usual_iff {P : ℕ × PrimePlace L → Prop} : (∀ᶠ x in usual D ξ B, P x) ↔ Rarely D ξ B fun j ω => ¬P (j, ω) := Iff.rfl

theorem rarely_iff {P} : Rarely D ξ B P ↔ ∀ᶠ x in usual D ξ B, ¬P x.1 x.2 := by simp [usual_iff]

theorem usual_range : ∀ᶠ x in usual D ξ B, |Real.log x.2.1 - ξ x.1| ≤ B := by
  simp only [usual_iff, Rarely, and_not_self]
  simp

theorem usual_of_ae {P : ℕ × PrimePlace L → Prop}
    (h : ∀ᶠ j in atTop, ∀ p : Nat.Primes, |Real.log p - ξ j| ≤ B → ∀ᵐ v ∂placesOver D p, P (j, p, v)) : ∀ᶠ x in usual D ξ B, P x :=
  usual_iff.2 <| tendsto_nhds_of_eventually_eq <| h.mono fun j k => by
    simpa using ae_iff.1 ((SlidingFunctions.ae_weights (P := fun ω => |Real.log ω.1 - ξ j| ≤ B → P (j, ω))).2 fun p => eventually_imp_distrib_left.2 (k p))

theorem usual_of_index {P : ℕ → Prop} (h : ∀ᶠ j in atTop, P j) : ∀ᶠ x in usual D ξ B, P x.1 :=
  usual_of_ae (h.mono fun _ k _ _ => .of_forall fun _ => k)

theorem eventually_log {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) : ∃ a, ∀ p : Nat.Primes, a < Real.log p → P p :=
  ((eventually_cofinite.1 h).image fun p : Nat.Primes => Real.log p).bddAbove.imp fun _ k p l => by_contra fun n => (k ⟨p, n, rfl⟩).not_gt l

theorem usual_of_primes {P : PrimePlace L → Prop} (r : Tendsto ξ atTop atTop) (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, P (p, v)) :
    ∀ᶠ x in usual D ξ B, P x.2 :=
  let ⟨a, k⟩ := eventually_log h
  usual_of_ae ((r.eventually_gt_atTop (a + B)).mono fun j l p m => k p (by linarith [neg_le_of_abs_le m]))

theorem usual_shift {ξ' B'} {P : ℕ × PrimePlace L → Prop} (h : ∀ᶠ x in usual D ξ B, P x) (l : ∀ j, |ξ' j - ξ j| + B' ≤ B) : ∀ᶠ x in usual D ξ' B', P x :=
  usual_iff.2 <| rarely_mono (usual_iff.1 h) fun j ω => .imp_left fun k => by linarith [l j, abs_sub_le (Real.log ω.1) (ξ' j) (ξ j)]

theorem finite_log_le (a : ℝ) : {p : Nat.Primes | Real.log p ≤ a}.Finite :=
  ((Set.finite_le_nat ⌊Real.exp a⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset fun p h =>
    Nat.le_floor ((Real.log_le_iff_le_exp (mod_cast p.2.pos)).1 h)

theorem weights_finset (s : Finset Nat.Primes) : weights D {ω | ω.1 ∈ s} = .ofReal (∑ p ∈ s, Real.log p / p) := by
  rw [SlidingFunctions.weights_apply, tsum_eq_sum (s := s) (by simp +contextual), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact Finset.sum_congr rfl (by simp +contextual)

end FiniteCoverTheory.Rigid.Purity
