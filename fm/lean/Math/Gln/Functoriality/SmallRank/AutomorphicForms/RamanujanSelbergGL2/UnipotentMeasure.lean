import Mathlib
open MeasureTheory Measure
open scoped Pointwise
namespace GT.Cus
variable {A U : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
theorem transfer (Φ : A ≃ₜ U) (hΦ : ∀ x y, Φ (x + y) = Φ x * Φ y) (P : AddSubgroup A) (Γ : Subgroup U)
    (hP : ∀ a, a ∈ P ↔ Φ a ∈ Γ) (ν : Measure U) (E : Set U) (hν : ν.IsHaarMeasure)
    (hE : IsFundamentalDomain Γ E ν) :
    ∃ μ : Measure A, μ.IsAddHaarMeasure ∧ IsAddFundamentalDomain P (Φ ⁻¹' E) μ ∧ MeasurePreserving Φ μ ν := by
  have mp : MeasurePreserving Φ (ν.map Φ.symm) ν := ⟨Φ.measurable, by
    rw [Measure.map_map Φ.measurable Φ.symm.measurable, Φ.self_comp_symm, Measure.map_id]⟩
  have q := mp.quasiMeasurePreserving
  have z : Φ 0 = 1 := by simpa using hΦ 0 0
  have ng (a) : Φ (-a) = (Φ a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hΦ, neg_add_cancel, z])
  refine ⟨ν.map Φ.symm, ?_, ⟨hE.nullMeasurableSet.preimage q, ?_, ?_⟩, mp⟩
  · have : (ν.map Φ.symm).IsAddLeftInvariant := ⟨fun a => by
      rw [Measure.map_map (measurable_const_add a) Φ.symm.measurable]
      have : (a + ·) ∘ Φ.symm = Φ.symm ∘ (Φ a * ·) := funext fun u => Φ.injective (by simp [hΦ])
      rw [this, ← Measure.map_map Φ.symm.measurable (measurable_const_mul _), map_mul_left_eq_self]⟩
    have : IsFiniteMeasureOnCompacts (ν.map Φ.symm) := ⟨fun C hC => by
      change Measure.map Φ.symm.toMeasurableEquiv ν C < ⊤
      rw [MeasurableEquiv.map_apply]
      exact ((Homeomorph.isCompact_preimage Φ.symm).2 hC).measure_lt_top⟩
    have : IsOpenPosMeasure (ν.map Φ.symm) := Φ.symm.continuous.isOpenPosMeasure_map Φ.symm.surjective
    exact {}
  · refine (q.ae hE.ae_covers).mono fun x ⟨g, hg⟩ => ?_
    have m : Φ.symm g.1 ∈ P := (hP _).2 (by simp)
    refine ⟨⟨_, m⟩, ?_⟩
    show Φ (Φ.symm g.1 + x) ∈ E
    rw [hΦ, Φ.apply_symm_apply]
    exact hg
  · intro a b hab
    have ne : (⟨Φ a.1, (hP _).1 a.2⟩ : Γ) ≠ ⟨Φ b.1, (hP _).1 b.2⟩ := fun h =>
      hab (Subtype.ext (Φ.injective (congrArg Subtype.val h)))
    have h0 := hE.aedisjoint ne
    have e (c : P) : (c +ᵥ Φ ⁻¹' E) = Φ ⁻¹' ((⟨Φ c.1, (hP _).1 c.2⟩ : Γ) • E) := by
      ext x
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_preimage, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
      show Φ (-c.1 + x) ∈ E ↔ (Φ c.1)⁻¹ * Φ x ∈ E
      rw [hΦ, ng]
    show (ν.map Φ.symm) ((a +ᵥ Φ ⁻¹' E) ∩ (b +ᵥ Φ ⁻¹' E)) = 0
    rw [e, e, ← Set.preimage_inter]
    exact q.preimage_null h0
end GT.Cus
