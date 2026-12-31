import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.PointAtInfinity

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_linear_retraction_intermediateField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) :
    ∃ π : Ω →ₗ[L] L, ∀ c : L, π (c : Ω) = c := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap L Ω).injective)
  exact ⟨π, fun c => LinearMap.congr_fun hπ c⟩

theorem functionsAreBaseCombinations_of_Cf (hCf : CurveWithFormSecondClause) : FunctionsAreBaseCombinations := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 L h hh hhL
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain hCf p K k Ω hp hU C hC0
  have hpt : C.IsRationalPointOver ⊥ C.inf := hC0.2.2.2.2.2.2.2.1
  have hptL : C.IsRationalPointOver L C.inf := infinityRationalBaseChange_of_coefficients hCf p K k Ω hp hU C hC0 L
  obtain ⟨t, htF, htu⟩ := hpt.1
  have hspan := hC0.2.2.2.2.2.2.2.2.2.2 (3 * C.g)
  have e3 : ((3 * C.g : ℕ) : ℤ) = 3 * (C.g : ℤ) := by push_cast; ring
  rw [e3] at hspan
  rw [hspan, Submodule.mem_span_set'] at hh
  obtain ⟨n, c, s, hs⟩ := hh
  obtain ⟨π, hπ⟩ := exists_linear_retraction_intermediateField L
  set h' := ∑ i, ((π (c i) : L) : Ω) • (s i : C.F) with hh'
  have hcfs : ∀ m i, C.cf C.inf t m (s i : C.F) ∈ L := fun m i =>
    (bot_le : (⊥ : IntermediateField K Ω) ≤ L)
      (expansionCoefficientsRational_holds p K k Ω hp hU C hC0 ⊥ C.inf t _ m hpt htF htu
        (mem_functionsOver_of_mem_baseForm C ⊥ (s i).2.2))
  have hcf : ∀ m, C.cf C.inf t m h = C.cf C.inf t m h' := by
    intro m
    have hL := expansionCoefficientsRational_holds p K k Ω hp hU C hC0 L C.inf t h m hptL
      (FL_mono_of_le C bot_le htF) htu hhL
    have e1 : C.cf C.inf t m h = ∑ i, c i * C.cf C.inf t m (s i : C.F) := by
      rw [← hs]; exact Cv.laurentCoeff_sum_smul₂ hc htu m _ _ _
    have e2 : C.cf C.inf t m h' = ∑ i, ((π (c i) : L) : Ω) * C.cf C.inf t m (s i : C.F) := by
      rw [hh']; exact Cv.laurentCoeff_sum_smul₂ hc htu m _ _ _
    have e3 : π (C.cf C.inf t m h) = ∑ i, (⟨_, hcfs m i⟩ : L) * π (c i) := by
      rw [e1, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← smul_eq_mul]
      have hsm : C.cf C.inf t m (s i : C.F) • c i = (⟨_, hcfs m i⟩ : L) • c i := rfl
      rw [hsm, map_smul, smul_eq_mul]
    have e4 := congrArg (fun x : L => (x : Ω)) e3
    simp only [hπ ⟨_, hL⟩] at e4
    rw [e2]; rw [e4]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have heq : h = h' := by
    have := Cv.eq_zero_of_forall_laurentCoeff_eq_zero hc htu (h - h') fun m => by
      have hl := (hc C.inf t htu).2.1 m (-1) h' h
      rw [neg_one_smul, neg_one_mul, ← sub_eq_neg_add, hcf m] at hl
      rw [hl]; ring
    exact sub_eq_zero.1 this
  rw [heq]
  exact ⟨n, fun i => ((π (c i) : L) : Ω), fun i => (s i : C.F), fun i => (π (c i)).2,
    fun i => ⟨(s i).2.2, (s i).2.1⟩, rfl⟩

end PadicSections.G.ThetaVarieties
