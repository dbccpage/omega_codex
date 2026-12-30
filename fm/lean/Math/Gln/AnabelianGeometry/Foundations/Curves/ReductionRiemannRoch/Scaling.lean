import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ValueGroupSeparable

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem GrdNineBLiftA_min {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) (s : Finset k₁)
    (hs : s.Nonempty) (h0 : ∀ b ∈ s, b ≠ 0) : ∃ a ∈ s, ∀ b ∈ s, b * a⁻¹ ∈ O := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert x s hx ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨a, ha, hb⟩ := ih hse (fun b hb => h0 b (Finset.mem_insert_of_mem hb))
      have hx0 := h0 x (Finset.mem_insert_self _ _)
      have ha0 := h0 a (Finset.mem_insert_of_mem ha)
      rcases O.mem_or_inv_mem (x * a⁻¹) with h | h
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb' => ?_⟩
        rcases Finset.mem_insert.1 hb' with rfl | hb''
        · exact h
        · exact hb b hb''
      · refine ⟨x, Finset.mem_insert_self _ _, fun b hb' => ?_⟩
        rcases Finset.mem_insert.1 hb' with rfl | hb''
        · rw [mul_inv_cancel₀ hx0]; exact O.one_mem
        · have e : b * x⁻¹ = (b * a⁻¹) * (x * a⁻¹)⁻¹ := by field_simp
          rw [e]; exact O.mul_mem _ _ (hb b hb'') h
    · have e : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hse
      subst e
      refine ⟨x, by simp, fun b hb => ?_⟩
      have hb' : b = x := by simpa using hb
      subst hb'
      rw [mul_inv_cancel₀ (h0 _ (by simp))]; exact O.one_mem

theorem GrdNineBLiftA_const {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (hW : W.comap (algebraMap k₁ L) = O)
    (c : k₁) : algebraMap k₁ L c ∈ W ↔ c ∈ O := by
  rw [← hW]; rfl

theorem GrdNineBLiftA_scale {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] [IsAlgClosed k₁]
    (O : ValuationSubring k₁) (z : L) {ι : Type} [Fintype ι] (Wv : ι → ValuationSubring L)
    (hG : ∀ i, GrdGauss O z (Wv i)) (hall : ∀ W, GrdGauss O z W → ∃ i, Wv i = W)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k₁ ({z} : Set L)) L) (x : L) :
    ∃ a : k₁, a ≠ 0 ∧ a • x ∈ gaussIntegralFunctions O z := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun W _ => by rw [hx, smul_zero]; exact W.zero_mem⟩
  choose β hβ using fun i => GrdNineCDivV2_holds O z (Wv i) (hG i) hsep x hx
  have hβ0 : ∀ i, β i ≠ 0 := fun i h0 => by
    have := hβ i; rw [h0, map_zero, map_zero] at this
    exact hx ((Valuation.zero_iff _).1 this)
  obtain ⟨m0, hm0, hmin⟩ := GrdNineBLiftA_min O (insert 1 (Finset.univ.image β)) (by simp)
    (fun b hb => by
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact one_ne_zero
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb'; exact hβ0 i)
  have hm00 : m0 ≠ 0 := by
    rcases Finset.mem_insert.1 hm0 with rfl | hb'
    · exact one_ne_zero
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb'; exact hβ0 i
  refine ⟨m0⁻¹, inv_ne_zero hm00, fun W hW => ?_⟩
  obtain ⟨i, rfl⟩ := hall W hW
  have hin : β i * m0⁻¹ ∈ O := hmin _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [← ValuationSubring.valuation_le_one_iff, Algebra.smul_def, map_mul, hβ i, ← map_mul, ← map_mul,
    mul_comm, ValuationSubring.valuation_le_one_iff]
  exact (GrdNineBLiftA_const O (Wv i) (hG i).1 _).2 hin
