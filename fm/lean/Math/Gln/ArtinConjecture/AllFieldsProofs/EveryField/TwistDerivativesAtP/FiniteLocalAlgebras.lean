import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing

section Fin
variable {Λ D : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing D] [IsLocalRing D] [Algebra Λ D] [Algebra.IsIntegral Λ D]

theorem c3_comap_max : (maximalIdeal D).comap (algebraMap Λ D) = maximalIdeal Λ := by
  have : ((maximalIdeal D).comap (algebraMap Λ D)).IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal D)
  exact IsLocalRing.eq_maximalIdeal this

theorem c3_isLocalHom {A : Type} [CommRing A] [IsLocalRing A] [Algebra Λ A] [Algebra.IsIntegral Λ A] (φ : A →ₐ[Λ] D) :
    IsLocalHom (φ : A →+* D) := by
  have hP : ((maximalIdeal D).comap (φ : A →+* D)).IsMaximal := by
    apply CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Λ)
    rw [Ideal.comap_comap, show (φ : A →+* D).comp (algebraMap Λ A) = algebraMap Λ D from φ.comp_algebraMap, c3_comap_max]
    exact IsLocalRing.maximalIdeal.isMaximal Λ
  have e := IsLocalRing.eq_maximalIdeal hP
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have : a ∈ (maximalIdeal D).comap (φ : A →+* D) := by rw [e]; exact h
  exact (IsLocalRing.mem_maximalIdeal _).1 this ha

theorem c3_max_pow_le [IsNoetherianRing D] : ∃ t : ℕ, maximalIdeal D ^ t ≤ (maximalIdeal Λ).map (algebraMap Λ D) := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  intro x hx
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hIP, hP⟩
  have hc : P.comap (algebraMap Λ D) = maximalIdeal Λ := by
    refine ((IsLocalRing.maximalIdeal.isMaximal Λ).eq_of_le ?_ (Ideal.map_le_iff_le_comap.1 hIP)).symm
    haveI := hP
    exact (inferInstance : (P.comap (algebraMap Λ D)).IsPrime).ne_top
  have hM : P.IsMaximal := by
    apply CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Λ)
    rw [hc]; exact IsLocalRing.maximalIdeal.isMaximal Λ
  rw [IsLocalRing.eq_maximalIdeal hM]
  exact hx
end Fin

variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem c3_good_of_finite (D : Subalgebra E.Λ R) [Module.Finite E.Λ D] [IsCNL D] : Good (D.val : D →+* R) := by
  obtain ⟨t, ht⟩ := c3_max_pow_le (Λ := E.Λ) (D := D)
  refine ⟨Subalgebra.toSubmodule D, Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite E.Λ D)), fun b => b.2, fun e => ⟨t * e, fun b hb => ?_⟩⟩
  have hb' : b ∈ (maximalIdeal E.Λ ^ e).map (algebraMap E.Λ D) := by
    rw [pow_mul] at hb
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono ht e hb
  rw [← Submodule.restrictScalars_mem E.Λ, ← Ideal.smul_top_eq_map] at hb'
  have hb'' := Submodule.mem_map_of_mem (f := D.val.toLinearMap) hb'
  rw [Submodule.map_smul'', Submodule.map_top] at hb''
  have e3 : LinearMap.range D.val.toLinearMap = Subalgebra.toSubmodule D := by ext x; simp
  rw [e3] at hb''
  exact hb''
end ArtinAllFieldsProofs.KuranishiAtP
