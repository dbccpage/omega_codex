import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.ValuesAtDegreeOnePlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

universe u

namespace PadicSections
namespace Y

open PadicSections.B
open scoped Pointwise

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def FunctionFieldsDef1 (W : Submodule k F) : ℕ → Set F
  | 0 => {1}
  | m + 1 => {p | ∃ q ∈ FunctionFieldsDef1 W m, ∃ x ∈ W, p = q * x}

theorem functionFields_lemma4 (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h2 := mul_le_mul' (le_refl (V.1.valuation (algebraMap k F c))) (degreeOnePlaceValue_const_le V c⁻¹)
  rw [h1, mul_one] at h2
  exact le_antisymm (degreeOnePlaceValue_const_le V c) h2

theorem functionFields_lemma2 (V : HPlace k F) {ι : Type*} (y : ι → F) (hy0 : ∀ i, y i ≠ 0)
    (hinj : Function.Injective fun i => V.1.valuation (y i)) : LinearIndependent k y := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hgi
  have hne : (s.filter (fun j => g j ≠ 0)).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun j => V.1.valuation (y j)) hne
  have hj' := Finset.mem_filter.1 hj
  have hcv : ∀ l, g l ≠ 0 → V.1.valuation (g l • y l) = V.1.valuation (y l) := fun l hl => by
    rw [Algebra.smul_def, map_mul, functionFields_lemma4 V hl, one_mul]
  have hyj : V.1.valuation (y j) ≠ 0 := (Valuation.ne_zero_iff _).2 (hy0 j)
  have key : V.1.valuation (∑ l ∈ s, g l • y l) = V.1.valuation (g j • y j) := by
    apply Valuation.map_sum_eq_of_lt V.1.valuation hj'.1
    intro l hl
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
    by_cases hgl : g l = 0
    · rw [hgl, zero_smul, map_zero, hcv j hj'.2]; exact zero_lt_iff.2 hyj
    · rw [hcv l hgl, hcv j hj'.2]
      exact lt_of_le_of_ne (hmax l (Finset.mem_filter.2 ⟨hl.1, hgl⟩)) (fun h => hl.2 (hinj h))
  rw [hs, map_zero, hcv j hj'.2] at key
  exact hyj key.symm

theorem functionFields_lemma5 (V : HPlace k F) (W : Submodule k F) (A : Finset (V.1.ValueGroup)ˣ)
    (r : ℕ) (hAc : A.card = r + 1) (hA : ∀ a ∈ A, ∃ x ∈ W, x ≠ 0 ∧ V.1.valuation x = a) :
    ∀ m : ℕ, ∃ B : Finset (V.1.ValueGroup)ˣ, m * r + 1 ≤ B.card ∧
      ∀ b ∈ B, ∃ p ∈ FunctionFieldsDef1 W m, V.1.valuation p = b := by
  classical
  have hAn : A.Nonempty := by rw [← Finset.card_pos, hAc]; omega
  intro m
  induction m with
  | zero =>
    refine ⟨{1}, by simp, fun b hb => ⟨1, rfl, ?_⟩⟩
    rw [Finset.mem_singleton] at hb; subst hb; simp
  | succ m ih =>
    obtain ⟨B, hBc, hB⟩ := ih
    have hBn : B.Nonempty := by rw [← Finset.card_pos]; omega
    have hcd := cauchy_davenport_mul_of_linearOrder_isCancelMul hBn hAn
    refine ⟨B * A, ?_, ?_⟩
    · rw [hAc] at hcd
      have e : (m + 1) * r + 1 = m * r + 1 + r := by ring
      omega
    · intro b hb
      obtain ⟨b₁, hb₁, a, ha, rfl⟩ := Finset.mem_mul.1 hb
      obtain ⟨p, hp, hvp⟩ := hB b₁ hb₁
      obtain ⟨x, hx, -, hvx⟩ := hA a ha
      exact ⟨p * x, ⟨p, hp, x, hx, rfl⟩, by rw [map_mul, hvp, hvx, Units.val_mul]⟩

theorem functionFields_lemma3 (W : Submodule k F) (L : IntermediateField k F) (hWL : ∀ x ∈ W, x ∈ L) :
    ∀ m : ℕ, ∀ p ∈ FunctionFieldsDef1 W m, p ∈ L := by
  intro m
  induction m with
  | zero => intro p hp; rw [show p = 1 from hp]; exact L.one_mem
  | succ m ih =>
    rintro p ⟨q, hq, x, hx, rfl⟩
    exact L.mul_mem (ih q hq) (hWL x hx)

theorem functionFields_lemma1 (W : Submodule k F) (D : HDiv k F) (φ : F)
    (hW : ∀ x ∈ W, InL D (x * φ)) :
    ∀ m : ℕ, ∀ p ∈ FunctionFieldsDef1 W m, InL (m • D) (p * φ ^ m) := by
  intro m
  induction m with
  | zero =>
    intro p hp
    rw [show p = 1 from hp]
    intro V t _
    simp
  | succ m ih =>
    rintro p ⟨q, hq, x, hx, rfl⟩
    have h := PadicSections.V.CPMove_mul_mem (ih q hq) (hW x hx)
    have e1 : q * x * φ ^ (m + 1) = q * φ ^ m * (x * φ) := by ring
    rw [e1, succ_nsmul, add_comm]
    exact h

end Y
end PadicSections
