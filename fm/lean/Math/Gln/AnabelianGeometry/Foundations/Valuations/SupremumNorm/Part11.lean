import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Statement
noncomputable section
open Polynomial TensorProduct
namespace PadicSections.G.LocalCurveModels

theorem specializedCharpolyRootsAreValues_holds : SpecializedCharpolyRootsAreValues := by
  intro R B Ω _ _ _ _ _ _ _ φ D z
  have hml : LinearMap.mulLeft R D = Algebra.lmul R B D := by
    ext a; simp
  constructor
  · intro hz
    letI : Algebra R Ω := φ.toAlgebra
    set E : Ω ⊗[R] B := 1 ⊗ₜ D with hE
    have hc : (Algebra.lmul Ω (Ω ⊗[R] B) E).charpoly = (LinearMap.mulLeft R D).charpoly.map φ := by
      rw [hml, hE, ← Algebra.baseChange_lmul, LinearMap.charpoly_baseChange]; rfl
    have hroot : (Algebra.lmul Ω (Ω ⊗[R] B) E).charpoly.IsRoot z := by rw [hc]; exact hz
    rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
    obtain ⟨v, hv⟩ := hroot.exists_hasEigenvector
    have hEv : E * v = z • v := by
      have := hv.apply_eq_smul
      simpa using this
    have hnu : E - algebraMap Ω _ z ∈ nonunits (Ω ⊗[R] B) := by
      intro hu
      have h0 : (E - algebraMap Ω _ z) * v = 0 := by
        rw [sub_mul, hEv, Algebra.smul_def, sub_self]
      exact hv.2 ((hu.mul_right_eq_zero).mp h0)
    obtain ⟨m, hm, hEm⟩ := exists_max_ideal_of_mem_nonunits hnu
    let _ : Field (Ω ⊗[R] B ⧸ m) := Ideal.Quotient.field m
    let e : Ω ≃ₐ[Ω] (Ω ⊗[R] B ⧸ m) :=
      AlgEquiv.ofBijective (Algebra.ofId Ω _) IsAlgClosed.algebraMap_bijective_of_isIntegral
    let χ : (Ω ⊗[R] B) →ₐ[Ω] Ω := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m)
    have hχ : χ E = z := by
      have h1 : χ (E - algebraMap Ω _ z) = 0 := by
        simp only [χ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr hEm, map_zero]
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h1
      exact h1
    let ψ : B →ₐ[R] Ω := (χ.restrictScalars R).comp Algebra.TensorProduct.includeRight
    refine ⟨ψ.toRingHom, ?_, ?_⟩
    · rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]; rfl
    · show χ (1 ⊗ₜ D) = z
      exact hχ
  · rintro ⟨ψ, hψ, hD⟩
    have hCH : aeval D (LinearMap.mulLeft R D).charpoly = 0 := by
      have h := LinearMap.aeval_self_charpoly (LinearMap.mulLeft R D)
      rw [hml] at h ⊢
      rw [Polynomial.aeval_algHom_apply] at h
      have h1 := congrArg (fun f => f 1) h
      simpa using h1
    rw [aeval_def] at hCH
    have h2 := congrArg ψ hCH
    rw [hom_eval₂, hψ, hD, map_zero] at h2
    rw [eval_map]; exact h2

end PadicSections.G.LocalCurveModels
