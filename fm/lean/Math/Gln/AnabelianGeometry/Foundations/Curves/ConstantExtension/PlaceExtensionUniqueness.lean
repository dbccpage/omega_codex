import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ValuationOfSum

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B
open scoped TensorProduct

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem exists_eq_sum_basis_mul_algebraMap {r : F} (hr : r ∈ Algebra.adjoin KK (Set.range (algebraMap F1 F))) :
    ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex k1 KK)) (n : _ → F1),
      r = ∑ i ∈ s, algebraMap KK F (Module.Basis.ofVectorSpace k1 KK i) * algebraMap F1 F (n i) := by
  classical
  set P := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k1 KK F)
    (IsScalarTower.toAlgHom k1 F1 F) with hP
  have hmem : r ∈ P.range := by
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨1 ⊗ₜ a, by simp [hP]⟩
    | algebraMap c => exact ⟨c ⊗ₜ 1, by simp [hP]⟩
    | add _ _ _ _ h1 h2 => exact Subalgebra.add_mem _ h1 h2
    | mul _ _ _ _ h1 h2 => exact Subalgebra.mul_mem _ h1 h2
  obtain ⟨t, rfl⟩ := hmem
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.Basis.ofVectorSpace k1 KK) t
  refine ⟨c.support, c, ?_⟩
  show P _ = _
  simp [hP, Finsupp.sum, map_sum]

theorem key_exists_valuation_eq_of_place_above [IsAlgClosed k1] (hF1 : IsFunField k1 F1) (x : HPlace k1 F1) {r : F}
    (hr : r ∈ Algebra.adjoin KK (Set.range (algebraMap F1 F))) (hr0 : r ≠ 0) :
    ∃ a : F1, a ≠ 0 ∧ ∀ U : HPlace KK F, U.1.comap (algebraMap F1 F) = x.1 →
      U.1.valuation r = U.1.valuation (algebraMap F1 F a) := by
  classical
  obtain ⟨s, n, rfl⟩ := exists_eq_sum_basis_mul_algebraMap (k1 := k1) hr
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact hr0 (by simp)
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s (fun i => x.1.valuation (n i)) hs
  have hnb : n b ≠ 0 := by
    intro h0
    apply hr0
    refine Finset.sum_eq_zero fun i hi => ?_
    have := hmax i hi
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    simp [this]
  exact ⟨n b, hnb, fun U hU => valuation_sum_constant_basis_eq_max hF1 x U hU _
    (Module.Basis.ofVectorSpace k1 KK).linearIndependent s n hb hnb hmax⟩

theorem valuation_algebraMap_le_iff_div_mem (x : HPlace k1 F1) (U : HPlace KK F)
    (hU : U.1.comap (algebraMap F1 F) = x.1) (a : F1) {a' : F1} (ha' : a' ≠ 0) :
    U.1.valuation (algebraMap F1 F a) ≤ U.1.valuation (algebraMap F1 F a') ↔ a / a' ∈ x.1 := by
  have hp : 0 < U.1.valuation (algebraMap F1 F a') := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (by simpa using ha')
  rw [← hU, ValuationSubring.mem_comap, ← U.1.valuation_le_one_iff, map_div₀, map_div₀,
    div_le_one₀ hp]

theorem place_eq_of_comap_eq_of_constant_extension [IsAlgClosed k1] (hF1 : IsFunField k1 F1)
    (hgen : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤) (x : HPlace k1 F1)
    (V W : HPlace KK F) (hV : V.1.comap (algebraMap F1 F) = x.1)
    (hW : W.1.comap (algebraMap F1 F) = x.1) : V = W := by
  apply Subtype.ext
  ext z
  have hz : z ∈ IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) := by
    rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  by_cases hq0 : q = 0
  · simp [hq0]
  by_cases hr0 : r = 0
  · simp [hr0]
  obtain ⟨a, -, ha⟩ := key_exists_valuation_eq_of_place_above hF1 x hr hr0
  obtain ⟨a', ha'0, ha'⟩ := key_exists_valuation_eq_of_place_above hF1 x hq hq0
  have hall : ∀ U : HPlace KK F, U.1.comap (algebraMap F1 F) = x.1 →
      (r / q ∈ U.1 ↔ a / a' ∈ x.1) := fun U hU => by
    have hp : 0 < U.1.valuation q := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hq0
    rw [← U.1.valuation_le_one_iff, map_div₀, div_le_one₀ hp, ha U hU, ha' U hU,
      valuation_algebraMap_le_iff_div_mem x U hU a ha'0]
  rw [hall V hV, hall W hW]

end G
end PadicSections
