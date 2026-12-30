import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.ParametricIntegralHolomorphy
set_option autoImplicit false
open Complex MeasureTheory

namespace ArtinGaloisProofs.GammaFactorHolomorphy₂

def Good (A : ℝ) (d : ℕ) (P : ℂ → ℂ) : Prop :=
  Differentiable ℂ P ∧ (∀ X, ‖P X‖ ≤ (1 + A * ‖X‖) ^ d) ∧ ∀ X, A * ‖X‖ ≤ 1 → (1 - A * ‖X‖) ^ d ≤ ‖P X‖

theorem good_lin {A : ℝ} {a : ℂ} (ha : ‖a‖ ≤ A) : Good A 1 (fun X => 1 - a * X) := by
  refine ⟨by fun_prop, fun X => ?_, fun X _ => ?_⟩
  · rw [pow_one]
    calc ‖1 - a * X‖ ≤ ‖(1 : ℂ)‖ + ‖a * X‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖X‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + A * ‖X‖ := by gcongr
  · rw [pow_one]
    calc 1 - A * ‖X‖ ≤ 1 - ‖a‖ * ‖X‖ := by gcongr
      _ = ‖(1 : ℂ)‖ - ‖a * X‖ := by rw [norm_one, norm_mul]
      _ ≤ ‖1 - a * X‖ := norm_sub_norm_le _ _

theorem good_one (A : ℝ) : Good A 0 (fun _ => 1) :=
  ⟨differentiable_const _, fun X => by simp, fun X _ => by simp⟩

theorem good_mul {A : ℝ} {d e : ℕ} {P Q : ℂ → ℂ} (hP : Good A d P) (hQ : Good A e Q) :
    Good A (d + e) (fun X => P X * Q X) := by
  refine ⟨hP.1.mul hQ.1, fun X => ?_, fun X hX => ?_⟩
  · rw [norm_mul, pow_add]
    exact mul_le_mul (hP.2.1 X) (hQ.2.1 X) (norm_nonneg _) ((norm_nonneg _).trans (hP.2.1 X))
  · rw [norm_mul, pow_add]
    exact mul_le_mul (hP.2.2 X hX) (hQ.2.2 X hX) (pow_nonneg (sub_nonneg.2 hX) _) (norm_nonneg _)

theorem good_congr {A : ℝ} {d d' : ℕ} {P P' : ℂ → ℂ} (h : Good A d P) (hd : d = d') (hP : ∀ X, P X = P' X) :
    Good A d' P' := by
  subst hd
  obtain rfl : P = P' := funext hP
  exact h

theorem good_mprod {ι : Type*} {A : ℝ} {d : ℕ} (s : Multiset ι) (P : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, Good A d (P i)) :
    Good A (d * Multiset.card s) (fun X => (s.map fun i => P i X).prod) := by
  induction s using Multiset.induction_on with
  | empty => exact good_congr (good_one A) (by simp) (fun X => by simp)
  | cons a s ih =>
    have h1 := good_mul (h a (Multiset.mem_cons_self a s)) (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))
    exact good_congr h1 (by rw [Multiset.card_cons]; ring) (fun X => by simp)

theorem good_fprod {ι : Type*} {A : ℝ} (s : Finset ι) (P : ι → ℂ → ℂ) (d : ι → ℕ)
    (h : ∀ i ∈ s, Good A (d i) (P i)) : Good A (∑ i ∈ s, d i) (fun X => ∏ i ∈ s, P i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact good_congr (good_one A) (by simp) (fun X => by simp)
  | insert a s ha ih =>
    have h1 := good_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact good_congr h1 (by rw [Finset.sum_insert ha]) (fun X => by rw [Finset.prod_insert ha])

theorem good_unit {A : ℝ} {d : ℕ} {P : ℂ → ℂ} (h : Good A d P) (t : ℂ) (ht : ‖t‖ = 1) :
    Good A d (fun X => P (t * X)) := by
  have hn : ∀ X, ‖t * X‖ = ‖X‖ := fun X => by rw [norm_mul, ht, one_mul]
  refine ⟨h.1.comp ((differentiable_const t).mul differentiable_id), fun X => ?_, fun X hX => ?_⟩
  · have := h.2.1 (t * X)
    rwa [hn] at this
  · have := h.2.2 (t * X) (by rwa [hn])
    rwa [hn] at this

theorem good_roots {m : ℕ} {A : ℝ} (M : Fin m → Multiset ℂ) (c : Fin m → ℂ)
    (h : ∀ b, ∀ α ∈ M b, ‖α * c b‖ ≤ A) :
    Good A (∑ b, Multiset.card (M b)) (fun X => ∏ b, ((M b).map fun α => 1 - α * c b * X).prod) := by
  refine good_fprod Finset.univ _ _ fun b _ => ?_
  have := good_mprod (d := 1) (A := A) (M b) (fun α X => 1 - α * c b * X) fun α hα => good_lin (h b α hα)
  exact good_congr this (one_mul _) (fun X => rfl)

theorem good_twist {A : ℝ} {d : ℕ} {P : ℂ → ℂ} (h : Good A d P) (ts : Multiset ℂ) (ht : ∀ t ∈ ts, ‖t‖ = 1) :
    Good A (d * Multiset.card ts) (fun X => (ts.map fun t => P (t * X)).prod) :=
  good_mprod ts (fun t X => P (t * X)) fun t htm => good_unit h t (ht t htm)

end ArtinGaloisProofs.GammaFactorHolomorphy₂
