import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkVariables
import Gln.GaussianModel.FiniteCovers.Square.Defs

namespace FiniteCoverTheory.Isolation
open GaussianFoundations MeasureTheory Set
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

theorem Coef.exists_conjugators (F : Coef Z) : ∃ s : Finset Z, ∀ g, ∃ a ∈ s, ∀ z, F.f (g * z * g⁻¹) = F.f (a * z * a⁻¹) := by
  obtain ⟨H, h⟩ := F.central
  obtain ⟨s, c⟩ := Z.isCompact_ker.elim_finite_subcover (fun a : Z => (· * a⁻¹) ⁻¹' (H : Set Z)) (fun a => H.isOpen.preimage (by fun_prop))
    fun g _ => mem_iUnion.2 ⟨g, by simp⟩
  refine ⟨s, fun g => ?_⟩
  obtain ⟨a, m, k⟩ := mem_iUnion₂.1 (c (Z.pos_phase g))
  refine ⟨a, m, fun z => Eq.trans (congrArg F.f ?_) (h _ k _)⟩
  conv_lhs => rw [← Z.real_mul_phase g, mul_assoc (Z.real _), Z.real_comm, Z.real_comm]
  dsimp only; group

theorem Coef.exists_likely (F : Coef Z) (P : Plane L Z) : ∃ N : ℕ, ∀ p ∈ P.good, ∀ ⦃r : ℕ⦄ ⦃z⦄, IsConj (P.cls p ^ r) z → ∀ H : L.Place → Prop,
    (∀ v, H v → F.f (P.θ (p, v) ^ r) ≠ F.f z) → 1 ≤ N * (placesOver P.D p).real {v | ¬H v} := by
  obtain ⟨s, h⟩ := F.exists_conjugators
  refine ⟨s.card, fun p g r z c H k => ?_⟩
  have f : Continuous F.f := continuous_const.dotProduct (F.continuous.matrix_mulVec continuous_const)
  have m : MeasurableSet {x | F.f (x ^ r) = F.f z} := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have θ : Measurable fun v => P.θ (p, v) := P.measurable_θ.comp measurable_prodMk_left
  let U (a : Z) := (fun v => a * P.θ (p, v) * a⁻¹) ⁻¹' {x | F.f (x ^ r) = F.f z}
  have e (a) : (placesOver P.D p).real (U a) ≤ (placesOver P.D p).real {v | ¬H v} := by
    have e : (placesOver P.D p).map (fun v => a * P.θ (p, v) * a⁻¹) = (placesOver P.D p).map fun v => P.θ (p, v) := P.M.conj_frob p g a
    rw [← map_measureReal_apply ((θ.const_mul a).mul_const _) m, e, map_measureReal_apply θ m]
    exact measureReal_mono fun v a b => k v b a
  calc 1 = (placesOver P.D p).real univ := by simp
    _ = (placesOver P.D p).real (⋃ a ∈ s, U a) := measureReal_congr <| Filter.eventuallyEqSet_iff.2 <| (P.isConj p g).mono fun v i => by
      obtain ⟨b, rfl⟩ := isConj_iff.1 ((i.pow r).symm.trans c)
      obtain ⟨a, m, e⟩ := h b
      exact iff_of_true trivial (mem_iUnion₂.2 ⟨a, m, by simp [U, e]⟩)
    _ ≤ _ := (measureReal_biUnion_finset_le _ _).trans (by simpa using Finset.sum_le_sum (s := s) fun a _ => e a)

end FiniteCoverTheory.Isolation
