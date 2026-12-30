import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.GenericPointStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.RadicalCompositum
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_linearMap_one_eq_zero_and_eq_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
    (b : Ω) (hbE : b ∉ E) : ∃ π : Ω →ₗ[E] E, π 1 = 0 ∧ π b = 1 := by
  set W : Submodule E Ω := Submodule.span E {1}
  have hbW : W.mkQ b ≠ 0 := by
    intro h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    apply hbE
    rw [← hc, Algebra.smul_def, mul_one]
    exact c.2
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual E (Ω ⧸ W), φ (W.mkQ b) ≠ 0 := by
    by_contra h
    push Not at h
    exact hbW ((Module.forall_dual_apply_eq_zero_iff E _).1 h)
  refine ⟨(φ (W.mkQ b))⁻¹ • (φ.comp W.mkQ), ?_, ?_⟩
  · have h0 : W.mkQ (1 : Ω) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span rfl
    rw [LinearMap.smul_apply, LinearMap.comp_apply, h0, map_zero, smul_zero]
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hφ

theorem functionsOverAdjoinRoot_holds : FunctionsOverAdjoinRoot := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC E b hbp hbE
  refine ⟨fun hb' => ?_, fun f hf => ?_⟩
  · obtain ⟨π, hπ1, hπb⟩ := exists_linearMap_one_eq_zero_and_eq_one E b hbE
    have h := placeDivisorFirstStatement_holds p K k Ω hp hU C hC E π 2 ![b, -1] ![1, algebraMap Ω C.F b]
      (fun i => by fin_cases i; exacts [one_mem _, hb'])
      (by simp [Fin.sum_univ_two, Algebra.smul_def])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hπb, map_neg, hπ1, neg_zero] at h
    simp at h
  · set M : Subfield C.F := C.FunctionSubfieldOver E
    set b' := algebraMap Ω C.F b
    have hb'p : b' ^ p ∈ M := by
      rw [← map_pow]; exact Subfield.subset_closure (Or.inr ⟨_, hbp, rfl⟩)
    have hint : IsIntegral M b' := by
      refine ⟨X ^ p - Polynomial.C (⟨b' ^ p, hb'p⟩ : M), monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_C]
      exact sub_eq_zero.2 rfl
    set T : IntermediateField M C.F := IntermediateField.adjoin M {b'}
    obtain ⟨hE2a, -⟩ := mem_sup_adjoin_iff_aeval E b p hp hbp
    let φ : E.toSubfield →+* M :=
      (algebraMap Ω C.F).restrict _ _ (fun x hx => Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩))
    have hle : C.FunctionSubfieldOver (E ⊔ IntermediateField.adjoin K {b}) ≤ T.toSubfield := by
      refine Subfield.closure_le.2 ?_
      rintro x (hx | ⟨a, ha, rfl⟩)
      · exact T.algebraMap_mem (⟨x, Subfield.subset_closure (Or.inl hx)⟩ : M)
      · obtain ⟨g, rfl⟩ := hE2a a ha
        have e : algebraMap Ω C.F (aeval b g) = aeval b' (g.map φ) := by
          rw [aeval_def, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
          rfl
        rw [e]
        have h1 : aeval b' (g.map φ) ∈ (Algebra.adjoin M {b'} : Set C.F) := by
          rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨_, rfl⟩
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at h1
        exact h1
    have h1 : f ∈ T.toSubalgebra := hle hf
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨g, hg⟩ := h1
    exact ⟨g, hg⟩

end PadicSections.G.Mv
