import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Modules.DualBasisBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.PullbackTwistPushforwardEquiv
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.IndependenceOfCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
section
namespace FermatProofs.S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective

set_option autoImplicit false

universe u v

open scoped BigOperators

namespace TraceDual

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

theorem sum_dual_apply_eq
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    {n' : ℕ} (y : Fin n' → M) (ψ : Fin n' → (M →ₗ[A] A)) (hyψ : ∀ m : M, ∑ j, ψ j m • y j = m)
    (f : M →ₗ[A] M) :
    ∑ j, ψ j (f (y j)) = ∑ i, φ i (f (x i)) := by
  calc ∑ j, ψ j (f (y j)) = ∑ j, ψ j (∑ i, φ i (f (y j)) • x i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hxφ]
    _ = ∑ j, ∑ i, φ i (f (y j)) * ψ j (x i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, ∑ j, ψ j (x i) * φ i (f (y j)) := by
        rw [Finset.sum_comm]
        simp only [mul_comm]
    _ = ∑ i, φ i (f (∑ j, ψ j (x i) • y j)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, φ i (f (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hyψ]

variable [Module.Finite A M] [Module.Projective A M]

theorem exists_dual_family :
    ∃ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)), ∀ m : M, ∑ i, φ i m • x i = m := by
  obtain ⟨n, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  refine ⟨n, fun i => π (Pi.single i 1), fun i => (LinearMap.proj i).comp s, fun m => ?_⟩
  have hsum : ∑ i, (s m i) • (Pi.single i (1 : A) : Fin n → A) = s m := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, eq_comm]
  calc ∑ i, ((LinearMap.proj i).comp s) m • π (Pi.single i 1)
        = π (∑ i, (s m i) • (Pi.single i (1 : A) : Fin n → A)) := by
          simp only [map_sum, map_smul, LinearMap.coe_comp, Function.comp_apply,
            LinearMap.coe_proj, Function.eval]
    _ = m := by rw [hsum, ← LinearMap.comp_apply, hπs, LinearMap.id_apply]

end TraceDual

theorem solution
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ τ : (M →ₗ[A] M) →ₗ[A] A,
      ∀ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)),
        (∀ m : M, ∑ i, φ i m • x i = m) →
          ∀ f : M →ₗ[A] M, τ f = ∑ i, φ i (f (x i)) := by
  obtain ⟨n₀, y, ψ, hyψ⟩ := TraceDual.exists_dual_family (A := A) (M := M)
  refine ⟨{ toFun := fun f => ∑ j, ψ j (f (y j))
            map_add' := fun f g => by simp [Finset.sum_add_distrib]
            map_smul' := fun a f => by simp [Finset.mul_sum] }, ?_⟩
  intro n x φ hxφ f
  exact TraceDual.sum_dual_apply_eq x φ hxφ y ψ hyψ f
end S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open scoped BigOperators

theorem Module.Finite.exists_trace_end_eq_sum_dual_apply_of_projective
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ τ : (M →ₗ[A] M) →ₗ[A] A,
      ∀ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)),
        (∀ m : M, ∑ i, φ i m • x i = m) →
          ∀ f : M →ₗ[A] M, τ f = ∑ i, φ i (f (x i)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective.solution
end
section
namespace FermatProofs.S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq

set_option autoImplicit false

universe u v

open scoped BigOperators

namespace DualFamilyTraceRank

section DualFamily

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
  {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A))

def combo : (Fin n → A) →ₗ[A] M := ∑ i, (LinearMap.proj i).smulRight (x i)

theorem combo_apply (c : Fin n → A) : combo x c = ∑ i, c i • x i := by
  simp [combo, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem combo_pi (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) (m : M) : combo x (LinearMap.pi φ m) = m := by
  rw [combo_apply]
  simpa only [LinearMap.pi_apply] using hxφ m

theorem finite_of_dualFamily (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) : Module.Finite A M :=
  Module.Finite.of_surjective (combo x) fun m => ⟨LinearMap.pi φ m, combo_pi x φ hxφ m⟩

theorem projective_of_dualFamily (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) : Module.Projective A M :=
  Module.Projective.of_split (LinearMap.pi φ) (combo x) (LinearMap.ext fun m => combo_pi x φ hxφ m)

theorem sum_dual_apply_eq_finrank [Module.Free A M] [Module.Finite A M]
    (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) :
    ∑ i, φ i (x i) = (Module.finrank A M : A) := by
  have hid : (LinearMap.id : M →ₗ[A] M) = ∑ i, (φ i).smulRight (x i) := by
    ext m
    simp only [LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply]
    exact (hxφ m).symm
  have h := LinearMap.trace_id A M
  rw [hid, map_sum] at h
  simpa only [LinearMap.trace_smulRight] using h

end DualFamily

end DualFamilyTraceRank

theorem solution
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    (d : ℕ) (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = d) :
    ∑ i, φ i (x i) = (d : A) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_localization
  intro J hJ
  rw [map_sub, map_natCast, sub_eq_zero, map_sum]
  have hbc : IsBaseChange (Localization.AtPrime J) (LocalizedModule.mkLinearMap J.primeCompl M) :=
    IsLocalizedModule.isBaseChange J.primeCompl (Localization.AtPrime J) (LocalizedModule.mkLinearMap J.primeCompl M)
  obtain ⟨φ', h1, h2⟩ :=
    IsBaseChange.exists_dual_comp_eq_algebraMap_and_sum_smul_eq
      (LocalizedModule.mkLinearMap J.primeCompl M) hbc x φ hxφ
  haveI : Module.Finite (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    DualFamilyTraceRank.finite_of_dualFamily _ φ' h2
  haveI : Module.Projective (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    DualFamilyTraceRank.projective_of_dualFamily _ φ' h2
  haveI : Module.Free (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank (Localization.AtPrime J) (LocalizedModule J.primeCompl M) = d := by
    have := hd ⟨J, hJ.isPrime⟩
    rwa [Module.rankAtStalk] at this
  calc ∑ i, algebraMap A (Localization.AtPrime J) (φ i (x i))
      = ∑ i, φ' i (LocalizedModule.mkLinearMap J.primeCompl M (x i)) := by simp_rw [h1]
    _ = (Module.finrank (Localization.AtPrime J) (LocalizedModule J.primeCompl M) : Localization.AtPrime J) :=
        DualFamilyTraceRank.sum_dual_apply_eq_finrank _ φ' h2
    _ = (d : Localization.AtPrime J) := by rw [hrank]
end S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open scoped BigOperators

theorem Module.sum_dual_apply_eq_natCast_of_rankAtStalk_eq
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    (d : ℕ) (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = d) :
    ∑ i, φ i (x i) = (d : A) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_IsAffineHom_isPushout_map_appLE_appLE_map_of_isAffineOpen

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace AffineHomSectionsPushout

theorem main
    {V W : Scheme.{u}} (γ : W ⟶ V) [IsAffineHom γ] {U U' : V.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    IsPushout (V.presheaf.map (homOfLE h).op) (γ.appLE U' (γ ⁻¹ᵁ U') le_rfl)
      (γ.appLE U (γ ⁻¹ᵁ U) le_rfl) (W.presheaf.map (homOfLE (γ.preimage_mono h)).op) := by
  have H : IsPullback γ (𝟙 W) (𝟙 V) γ := IsPullback.of_vert_isIso ⟨by simp⟩
  have hUST : γ ⁻¹ᵁ U' ≤ γ ⁻¹ᵁ U' := le_rfl
  have hUSX : U ≤ (𝟙 V) ⁻¹ᵁ U' := h
  have hUY : γ ⁻¹ᵁ U = γ ⁻¹ᵁ U ⊓ (𝟙 W) ⁻¹ᵁ (γ ⁻¹ᵁ U') :=
    (inf_eq_left.mpr (γ.preimage_mono h)).symm
  have key := (isIso_pushoutSection_iff H hUST hUSX hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY hU' (hU'.preimage γ) hU)
  have e1 : (𝟙 V : V ⟶ V).appLE U' U hUSX = V.presheaf.map (homOfLE h).op := by
    dsimp only [Scheme.Hom.appLE]
    rw [Scheme.Hom.id_app]
    erw [Category.id_comp]
    try rfl
  have e2 : (𝟙 W : W ⟶ W).appLE (γ ⁻¹ᵁ U') (γ ⁻¹ᵁ U) (by rw [hUY]; exact inf_le_right) =
      W.presheaf.map (homOfLE (γ.preimage_mono h)).op := by
    dsimp only [Scheme.Hom.appLE]
    rw [Scheme.Hom.id_app]
    erw [Category.id_comp]
    try rfl
  rw [e1, e2] at key
  exact key

end AffineHomSectionsPushout

theorem solution
    {V W : Scheme.{u}} (γ : W ⟶ V) [IsAffineHom γ] {U U' : V.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    IsPushout (V.presheaf.map (homOfLE h).op) (γ.appLE U' (γ ⁻¹ᵁ U') le_rfl)
      (γ.appLE U (γ ⁻¹ᵁ U) le_rfl) (W.presheaf.map (homOfLE (γ.preimage_mono h)).op) := by
  exact AffineHomSectionsPushout.main γ hU hU' h
end S_AlgebraicGeometry_IsAffineHom_isPushout_map_appLE_appLE_map_of_isAffineOpen
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.IsAffineHom.isPushout_map_appLE_appLE_map_of_isAffineOpen
    {V W : Scheme.{u}} (γ : W ⟶ V) [IsAffineHom γ] {U U' : V.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    IsPushout (V.presheaf.map (homOfLE h).op) (γ.appLE U' (γ ⁻¹ᵁ U') le_rfl)
      (γ.appLE U (γ ⁻¹ᵁ U) le_rfl) (W.presheaf.map (homOfLE (γ.preimage_mono h)).op) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IsAffineHom_isPushout_map_appLE_appLE_map_of_isAffineOpen.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped BigOperators

namespace PushforwardUnitRetraction

variable {R : Type u} [CommRing R] {V W : Scheme.{u}}

abbrev secHom (γ : W ⟶ V) (U : V.Opens) : Γ(V, U) →+* Γ(W, γ ⁻¹ᵁ U) :=
  (γ.appLE U (γ ⁻¹ᵁ U) le_rfl).hom

@[reducible] def secAlg (γ : W ⟶ V) (U : V.Opens) : Algebra Γ(V, U) Γ(W, γ ⁻¹ᵁ U) :=
  (secHom γ U).toAlgebra

section PerOpen

variable (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]

theorem finite_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Module.Finite Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) := by
  have h := IsFinite.finite_app γ U.1 U.2
  rw [Scheme.Hom.app_eq_appLE] at h
  exact h

theorem flat_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Module.Flat Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) :=
  HasRingHomProperty.appLE @Flat γ inferInstance U ⟨γ ⁻¹ᵁ U.1, U.2.preimage γ⟩ le_rfl

theorem finitePresentation_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Algebra.FinitePresentation Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) :=
  HasRingHomProperty.appLE @LocallyOfFinitePresentation γ inferInstance U ⟨γ ⁻¹ᵁ U.1, U.2.preimage γ⟩ le_rfl

theorem projective_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Module.Projective Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) := by
  letI := secAlg γ U.1
  haveI := finite_sec γ U
  haveI := flat_sec γ U
  haveI := finitePresentation_sec γ U
  haveI := Module.FinitePresentation.of_finite_of_finitePresentation Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1)
  exact Module.freeLocus_eq_univ_iff.mp Module.freeLocus_eq_univ

theorem finrank_secHom (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) :
    ∀ q, (secHom γ U.1).finrank q = d := by
  haveI : IsAffine U.1 := U.2
  haveI : IsAffine (γ ⁻¹ᵁ U.1 : W.Opens) := U.2.preimage γ
  have h1 : ∀ y, (γ ∣_ U.1).finrank y = d := fun y => by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_morphismRestrict γ U.1).flip]
    exact hd _
  have hfin : (γ ∣_ U.1).appTop.hom.Finite := (γ ∣_ U.1).finite_appTop
  have hflat : (γ ∣_ U.1).appTop.hom.Flat := (γ ∣_ U.1).flat_appTop
  haveI : IsFinite (Spec.map (γ ∣_ U.1).appTop) := (IsFinite.SpecMap_iff _).mpr hfin
  haveI : Flat (Spec.map (γ ∣_ U.1).appTop) := Flat.SpecMap_iff.mpr hflat
  have sq : IsPullback (γ ⁻¹ᵁ U.1).toScheme.isoSpec.hom (γ ∣_ U.1) (Spec.map (γ ∣_ U.1).appTop)
      (U.1 : V.Opens).toScheme.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality (γ ∣_ U.1)⟩
  have h2 : ∀ p, (γ ∣_ U.1).appTop.hom.finrank p = d := fun p => by
    obtain ⟨y, rfl⟩ := (U.1 : V.Opens).toScheme.isoSpec.hom.surjective p
    rw [← Scheme.Hom.finrank_SpecMap_eq_finrank hfin hflat, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ sq]
    exact h1 y

  have happ : (γ ∣_ U.1).appTop = (U.1 : V.Opens).topIso.hom ≫ γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl ≫ (γ ⁻¹ᵁ U.1).topIso.inv := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict]; exact Scheme.Hom.resLE_app_top γ le_rfl
  intro q
  have hfinLE : (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.Finite := by
    have h := IsFinite.finite_app γ U.1 U.2
    rwa [Scheme.Hom.app_eq_appLE] at h
  have hflatLE : (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.Flat :=
    HasRingHomProperty.appLE @Flat γ inferInstance U ⟨γ ⁻¹ᵁ U.1, U.2.preimage γ⟩ le_rfl
  have he₁ : Function.Bijective (U.1 : V.Opens).topIso.hom.hom :=
    ConcreteCategory.bijective_of_isIso (U.1 : V.Opens).topIso.hom
  have he₂ : Function.Bijective (γ ⁻¹ᵁ U.1).topIso.inv.hom :=
    ConcreteCategory.bijective_of_isIso (γ ⁻¹ᵁ U.1).topIso.inv
  have h1' : ((γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.comp (U.1 : V.Opens).topIso.hom.hom).Finite :=
    hfinLE.comp (RingHom.Finite.of_surjective _ he₁.2)
  have h2' : ((γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.comp (U.1 : V.Opens).topIso.hom.hom).Flat :=
    (RingHom.Flat.of_bijective he₁).comp hflatLE
  have heq : (γ ∣_ U.1).appTop.hom =
      (γ ⁻¹ᵁ U.1).topIso.inv.hom.comp ((γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.comp (U.1 : V.Opens).topIso.hom.hom) := by
    rw [happ]; rfl
  rw [← RingHom.finrank_comp_right_of_bijective (U.1 : V.Opens).topIso.hom.hom _ he₁ hfinLE hflatLE
      (PrimeSpectrum.comap (U.1 : V.Opens).topIso.hom.hom q) q rfl,
    ← RingHom.finrank_comp_left_of_bijective _ (γ ⁻¹ᵁ U.1).topIso.inv.hom he₂ h1' h2', ← heq]
  exact h2 _

theorem rankAtStalk_sec (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) :
    letI := secAlg γ U.1
    ∀ q : PrimeSpectrum Γ(V, U.1), Module.rankAtStalk (R := Γ(V, U.1)) Γ(W, γ ⁻¹ᵁ U.1) q = d := by
  intro q
  have := finrank_secHom γ d hd U q
  rwa [RingHom.finrank] at this

theorem exists_dualFamily (U : V.affineOpens) :
    letI := secAlg γ U.1
    ∃ (n : ℕ) (x : Fin n → Γ(W, γ ⁻¹ᵁ U.1))
      (φ : Fin n → (Γ(W, γ ⁻¹ᵁ U.1) →ₗ[Γ(V, U.1)] Γ(V, U.1))),
      ∀ m : Γ(W, γ ⁻¹ᵁ U.1), ∑ i, φ i m • x i = m := by
  letI := secAlg γ U.1
  haveI := finite_sec γ U
  haveI := projective_sec γ U
  obtain ⟨n, f, g, -, -, hfg⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1)
  refine ⟨n, fun i => f (Pi.basisFun Γ(V, U.1) (Fin n) i), fun i => (LinearMap.proj i).comp g,
    fun m => ?_⟩
  have hm : f (g m) = m := by simpa using LinearMap.congr_fun hfg m
  have hsum := (Pi.basisFun Γ(V, U.1) (Fin n)).sum_repr (g m)
  simp only [Pi.basisFun_repr] at hsum
  conv_rhs => rw [← hm, ← hsum]
  simp only [map_sum, map_smul, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]

def tr (U : V.affineOpens) :
    letI := secAlg γ U.1
    Γ(W, γ ⁻¹ᵁ U.1) →ₗ[Γ(V, U.1)] Γ(V, U.1) :=
  letI := secAlg γ U.1
  haveI := finite_sec γ U
  haveI := projective_sec γ U
  (Module.Finite.exists_trace_end_eq_sum_dual_apply_of_projective
      (A := Γ(V, U.1)) (M := Γ(W, γ ⁻¹ᵁ U.1))).choose ∘ₗ
    LinearMap.mul Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1)

theorem tr_eq_sum (U : V.affineOpens) :
    letI := secAlg γ U.1
    ∀ (n : ℕ) (x : Fin n → Γ(W, γ ⁻¹ᵁ U.1))
      (φ : Fin n → (Γ(W, γ ⁻¹ᵁ U.1) →ₗ[Γ(V, U.1)] Γ(V, U.1))),
      (∀ m : Γ(W, γ ⁻¹ᵁ U.1), ∑ i, φ i m • x i = m) →
        ∀ b : Γ(W, γ ⁻¹ᵁ U.1), tr γ U b = ∑ i, φ i (b * x i) := by
  letI := secAlg γ U.1
  haveI := finite_sec γ U
  haveI := projective_sec γ U
  intro n x φ hxφ b
  have := (Module.Finite.exists_trace_end_eq_sum_dual_apply_of_projective
      (A := Γ(V, U.1)) (M := Γ(W, γ ⁻¹ᵁ U.1))).choose_spec n x φ hxφ (LinearMap.mul Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) b)
  exact this

theorem tr_secHom_mul (U : V.affineOpens) (a : Γ(V, U.1)) (b : Γ(W, γ ⁻¹ᵁ U.1)) :
    tr γ U (secHom γ U.1 a * b) = a * tr γ U b := by
  letI := secAlg γ U.1
  have : secHom γ U.1 a * b = a • b := rfl
  rw [this, map_smul, smul_eq_mul]

theorem tr_one (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) :
    tr γ U 1 = (d : Γ(V, U.1)) := by
  letI := secAlg γ U.1
  obtain ⟨n, x, φ, hxφ⟩ := exists_dualFamily γ U
  rw [tr_eq_sum γ U n x φ hxφ 1]
  simp only [one_mul]
  exact Module.sum_dual_apply_eq_natCast_of_rankAtStalk_eq x φ hxφ d (rankAtStalk_sec γ d hd U)

theorem tr_res {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (b : Γ(W, γ ⁻¹ᵁ U'.1)) :
    tr γ U ((W.presheaf.map (homOfLE (γ.preimage_mono h)).op).hom b) =
      (V.presheaf.map (homOfLE h).op).hom (tr γ U' b) := by
  classical

  let ρ : Γ(V, U'.1) →+* Γ(V, U.1) := (V.presheaf.map (homOfLE h).op).hom
  let σ : Γ(W, γ ⁻¹ᵁ U'.1) →+* Γ(W, γ ⁻¹ᵁ U.1) := (W.presheaf.map (homOfLE (γ.preimage_mono h)).op).hom
  have hcomm : (secHom γ U.1).comp ρ = σ.comp (secHom γ U'.1) := by
    have := (AlgebraicGeometry.IsAffineHom.isPushout_map_appLE_appLE_map_of_isAffineOpen γ U.2 U'.2 h).w

    have := congrArg CommRingCat.Hom.hom this
    simpa only [CommRingCat.hom_comp] using this
  letI algA'A : Algebra Γ(V, U'.1) Γ(V, U.1) := ρ.toAlgebra
  letI algA'B' : Algebra Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U'.1) := secAlg γ U'.1
  letI algAB : Algebra Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) := secAlg γ U.1
  letI algB'B : Algebra Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1) := σ.toAlgebra
  letI algA'B : Algebra Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U.1) := ((secHom γ U.1).comp ρ).toAlgebra
  haveI st1 : IsScalarTower Γ(V, U'.1) Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI st2 : IsScalarTower Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1) :=
    IsScalarTower.of_algebraMap_eq' hcomm
  have hpo : Algebra.IsPushout Γ(V, U'.1) Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (AlgebraicGeometry.IsAffineHom.isPushout_map_appLE_appLE_map_of_isAffineOpen γ U.2 U'.2 h)
  have hbc := hpo.out
  set f₀ := (IsScalarTower.toAlgHom Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1)).toLinearMap with hf₀
  have hf₀σ : ∀ m, f₀ m = σ m := fun m => rfl
  obtain ⟨n, x, φ, hxφ⟩ := exists_dualFamily γ U'
  obtain ⟨φ', hφ'1, hφ'2⟩ :=
    IsBaseChange.exists_dual_comp_eq_algebraMap_and_sum_smul_eq f₀ hbc x φ hxφ
  rw [tr_eq_sum γ U' n x φ hxφ b, tr_eq_sum γ U n (fun i => f₀ (x i)) φ' hφ'2 (σ b), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf₀σ, ← map_mul, ← hf₀σ, hφ'1]
  rfl

end PerOpen

section Retraction

p2m_open "AlgebraicGeometry.OModulePresheaf"

variable (π : V ⟶ Spec (.of R))

include π

theorem isUnit_natCast {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) : IsUnit ((d : ℕ) : Γ(V, U)) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
  simpa only [map_natCast] using hdu.map (algebraMap R Γ(V, U))

def dinv {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) : Γ(V, U) :=
  ((isUnit_natCast π hdu U).unit⁻¹ : Γ(V, U)ˣ)

theorem natCast_mul_natInverseSection {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) :
    (d : Γ(V, U)) * dinv π hdu U = 1 := by
  show ((isUnit_natCast π hdu U).unit : Γ(V, U)) * _ = 1
  rw [dinv, Units.mul_inv]

theorem natInverseSection_mul_natCast {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) :
    dinv π hdu U * (d : Γ(V, U)) = 1 := by
  rw [mul_comm, natCast_mul_natInverseSection]

theorem map_natInverseSection {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) {U U' : V.Opens} (h : U ≤ U') :
    (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U') = dinv π hdu U := by
  have h1 : (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U') * (d : Γ(V, U)) = 1 := by
    rw [← map_natCast (V.presheaf.map (homOfLE h).op).hom d, ← map_mul, natInverseSection_mul_natCast, map_one]
  calc (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U')
      = (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U') * ((d : Γ(V, U)) * dinv π hdu U) := by
        rw [natCast_mul_natInverseSection, mul_one]
    _ = dinv π hdu U := by rw [← mul_assoc, h1, one_mul]

def rfun (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.affineOpens) (b : Γ(W, γ ⁻¹ᵁ U.1)) : Γ(V, U.1) :=
  dinv π hdu U.1 * tr γ U b

section RFun

variable (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
  {d : ℕ} (hdu : IsUnit ((d : ℕ) : R))

include hdu

theorem sectionRetraction_add (U : V.affineOpens) (b b' : Γ(W, γ ⁻¹ᵁ U.1)) :
    rfun π γ hdu U (b + b') = rfun π γ hdu U b + rfun π γ hdu U b' := by
  simp only [rfun, map_add, mul_add]

theorem sectionRetraction_secHom_mul (U : V.affineOpens) (a : Γ(V, U.1)) (b : Γ(W, γ ⁻¹ᵁ U.1)) :
    rfun π γ hdu U (secHom γ U.1 a * b) = a * rfun π γ hdu U b := by
  simp only [rfun, tr_secHom_mul, mul_left_comm]

theorem sectionRetraction_algebraMap_mul (U : V.affineOpens) (r : R) (b : Γ(W, γ ⁻¹ᵁ U.1)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U.1
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (γ ≫ π) (γ ⁻¹ᵁ U.1)
    rfun π γ hdu U (algebraMap R Γ(W, γ ⁻¹ᵁ U.1) r * b) = algebraMap R Γ(V, U.1) r * rfun π γ hdu U b := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom π U.1
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (γ ≫ π) (γ ⁻¹ᵁ U.1)
  rw [← OModulePresheaf.appLE_algebraMap (π := π) γ U.1 r]
  exact sectionRetraction_secHom_mul π γ hdu U _ b

theorem sectionRetraction_restrict {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (b : Γ(W, γ ⁻¹ᵁ U'.1)) :
    rfun π γ hdu U ((W.presheaf.map (homOfLE (γ.preimage_mono h)).op).hom b)
      = (V.presheaf.map (homOfLE h).op).hom (rfun π γ hdu U' b) := by
  simp only [rfun, map_mul, map_natInverseSection, tr_res γ h]

theorem sectionRetraction_secHom (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) (a : Γ(V, U.1)) :
    rfun π γ hdu U (secHom γ U.1 a) = a := by
  rw [← mul_one (secHom γ U.1 a), sectionRetraction_secHom_mul, rfun, tr_one γ d hd U, natInverseSection_mul_natCast, mul_one]

end RFun

def retraction (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) : AffHom (pushforwardUnit π γ) (unit π) where
  app U :=
    { toFun := fun b => (show (unit π).obj U.1 from rfun π γ hdu U (show Γ(W, γ ⁻¹ᵁ U.1) from b))
      map_add' := fun b b' => sectionRetraction_add π γ hdu U b b'
      map_smul' := fun r b => sectionRetraction_algebraMap_mul π γ hdu U r b }
  app_smul U a b := sectionRetraction_secHom_mul π γ hdu U a b
  naturality {U U'} h := LinearMap.ext fun b => sectionRetraction_restrict π γ hdu h b

theorem retraction_app (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.affineOpens) (b : Γ(W, γ ⁻¹ᵁ U.1)) :
    (retraction π γ hdu).app U (show (pushforwardUnit π γ).obj U.1 from b)
      = (show (unit π).obj U.1 from rfun π γ hdu U b) := rfl

theorem retraction_secHom (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    {d : ℕ} (hd : ∀ x : V, γ.finrank x = d) (hdu : IsUnit ((d : ℕ) : R)) (U : V.affineOpens) (a : Γ(V, U.1)) :
    (retraction π γ hdu).app U (show (pushforwardUnit π γ).obj U.1 from secHom γ U.1 a)
      = (show (unit π).obj U.1 from a) :=
  sectionRetraction_secHom π γ hdu hd U a

end Retraction

end PushforwardUnitRetraction

open AlgebraicGeometry.OModulePresheaf in
theorem solution
    {R : Type u} [CommRing R] {V W : Scheme.{u}} (π : V ⟶ Spec (.of R))
    (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (hdu : IsUnit ((d : ℕ) : R)) :
    ∃ r : OModulePresheaf.AffHom (OModulePresheaf.pushforwardUnit π γ) (OModulePresheaf.unit π),
      ∀ (U : V.affineOpens) (a : Γ(V, U.1)),
        r.app U (show (OModulePresheaf.pushforwardUnit π γ).obj U.1 from
            (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom a) =
          (show (OModulePresheaf.unit π).obj U.1 from a) :=
  ⟨PushforwardUnitRetraction.retraction π γ hdu, fun U a => PushforwardUnitRetraction.retraction_secHom π γ hd hdu U a⟩
end
end S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit
    {R : Type u} [CommRing R] {V W : Scheme.{u}} (π : V ⟶ Spec (.of R))
    (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (hdu : IsUnit ((d : ℕ) : R)) :
    ∃ r : OModulePresheaf.AffHom (OModulePresheaf.pushforwardUnit π γ) (OModulePresheaf.unit π),
      ∀ (U : V.affineOpens) (a : Γ(V, U.1)),
        r.app U (show (OModulePresheaf.pushforwardUnit π γ).obj U.1 from
            (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom a) =
          (show (OModulePresheaf.unit π).obj U.1 from a) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one
attribute [-instance] AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0
attribute [-instance] AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring
attribute [-instance] AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed
attribute [-instance] AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing
attribute [-instance] AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left PresheafOfModules.freeεIso_hom_app
attribute [-simp] PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst
attribute [-simp] CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
attribute [-simp] AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero
attribute [-simp] AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
attribute [-simp] AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq
attribute [-simp] AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one
attribute [-simp] AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart
attribute [-simp] AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian TensorProduct

namespace CohomologyVanishingNsmulDescent

p2m_open "AlgebraicGeometry.OModulePresheaf"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

section Functoriality

variable [IsSeparated π] (K : V.OrderedAffineCover) {F G H : OModulePresheaf π}

theorem HSuccMap_comp_apply (ψ : AffHom G H) (φ : AffHom F G) (i : ℕ) (x : F.HSucc K i) :
    (ψ.comp φ).HSuccMap K i x = ψ.HSuccMap K i (φ.HSuccMap K i x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [AffHom.HSuccMap_mk, AffHom.HSuccMap_mk, AffHom.HSuccMap_mk]
    rfl

theorem HSuccMap_eq_self_of_forall_app (φ : AffHom F F) (hφ : ∀ (U : V.affineOpens) (x : F.obj U.1), φ.app U x = x)
    (i : ℕ) (x : F.HSucc K i) : φ.HSuccMap K i x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [AffHom.HSuccMap_mk]
    congr 1
    apply Subtype.ext
    funext s
    exact hφ _ _

theorem HSuccMap_injective_of_leftInverse (φ : AffHom F G) (ψ : AffHom G F)
    (h : ∀ (U : V.affineOpens) (x : F.obj U.1), ψ.app U (φ.app U x) = x) (i : ℕ) :
    Function.Injective (φ.HSuccMap K i) := by
  intro x y hxy
  have hx := HSuccMap_eq_self_of_forall_app K (ψ.comp φ) (fun U z => h U z) i x
  have hy := HSuccMap_eq_self_of_forall_app K (ψ.comp φ) (fun U z => h U z) i y
  rw [HSuccMap_comp_apply] at hx hy
  rw [← hx, ← hy, hxy]

end Functoriality

section Twist

variable {F G : OModulePresheaf π} (L : V.Modules)

def twistMap (φ : AffHom F G) : AffHom (F.twist L) (G.twist L) where
  app U :=
    { toFun := fun t => TensorProduct.map (φ.appSections U) LinearMap.id t
      map_add' := fun s t => map_add _ s t
      map_smul' := fun r t =>
        (TensorProduct.map (φ.appSections U) LinearMap.id).map_smul
          ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := LinearMap.map_smul (TensorProduct.map (φ.appSections U) LinearMap.id) a t
  naturality {U U'} h := by
    refine LinearMap.ext fun t => ?_
    show TensorProduct.map (φ.appSections U) LinearMap.id (F.tensorResₛₗ (ofModules π L) h t) =
      G.tensorResₛₗ (ofModules π L) h (TensorProduct.map (φ.appSections U') LinearMap.id t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      rw [tensorResₛₗ_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, tensorResₛₗ_tmul]
      simp only [AffHom.appSections_apply, LinearMap.id_apply]
      rw [φ.naturality_apply h x]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

theorem twistMap_tmul (φ : AffHom F G) (U : V.affineOpens) (x : F.obj U.1) (y : Γ(L, U.1)) :
    (twistMap L φ).app U (show (F.twist L).obj U.1 from x ⊗ₜ[Γ(V, U.1)] (show (ofModules π L).obj U.1 from y)) =
      (show (G.twist L).obj U.1 from φ.app U x ⊗ₜ[Γ(V, U.1)] (show (ofModules π L).obj U.1 from y)) := rfl

end Twist

section UnitCounit

variable (π) {W : Scheme.{u}} (γ : W ⟶ V) (M : V.Modules)

def pushforwardUnitOneSection (U : V.Opens) : (pushforwardUnit π γ).obj U :=
  show Γ(W, γ ⁻¹ᵁ U) from 1

theorem pushforwardUnitOneSection_res {U U' : V.Opens} (h : U ≤ U') : (pushforwardUnit π γ).res h (pushforwardUnitOneSection π γ U') = pushforwardUnitOneSection π γ U :=
  map_one (W.presheaf.map (homOfLE ((TopologicalSpace.Opens.map γ.base).monotone h)).op).hom

def unitTwist : AffHom (ofModules π M) ((pushforwardUnit π γ).twist M) where
  app U :=
    { toFun := fun x => (show ((pushforwardUnit π γ).twist M).obj U.1 from pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x)
      map_add' := fun x y => TensorProduct.tmul_add _ x y
      map_smul' := fun r x => by
        show pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r • x) =
          (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r • (pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x)
        rw [TensorProduct.tmul_smul] }
  app_smul U a x := by
    show pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] (a • x) = a • (pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x)
    rw [TensorProduct.tmul_smul]
  naturality {U U'} h := by
    refine LinearMap.ext fun x => ?_
    show pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] ((ofModules π M).res h x) =
      (pushforwardUnit π γ).tensorResₛₗ (ofModules π M) h (pushforwardUnitOneSection π γ U'.1 ⊗ₜ[Γ(V, U'.1)] x)
    rw [tensorResₛₗ_tmul, pushforwardUnitOneSection_res]

theorem unitTwist_app (U : V.affineOpens) (x : (ofModules π M).obj U.1) :
    (unitTwist π γ M).app U x =
      (show ((pushforwardUnit π γ).twist M).obj U.1 from pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x) := rfl

def counitLin (U : V.Opens) :
    (OModulePresheaf.unit π).obj U ⊗[Γ(V, U)] (ofModules π M).obj U →ₗ[Γ(V, U)] (ofModules π M).obj U :=
  TensorProduct.lift (LinearMap.lsmul Γ(V, U) ((ofModules π M).obj U))

theorem counitLin_tmul (U : V.Opens) (a : (OModulePresheaf.unit π).obj U) (x : (ofModules π M).obj U) :
    counitLin π M U (a ⊗ₜ[Γ(V, U)] x) = (show Γ(V, U) from a) • x :=
  TensorProduct.lift.tmul _ _

def counitTwist : AffHom ((OModulePresheaf.unit π).twist M) (ofModules π M) where
  app U :=
    { toFun := fun t => counitLin π M U.1 t
      map_add' := fun s t => map_add _ s t
      map_smul' := fun r t => (counitLin π M U.1).map_smul
          ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := (counitLin π M U.1).map_smul a t
  naturality {U U'} h := by
    refine LinearMap.ext fun t => ?_
    show counitLin π M U.1 ((OModulePresheaf.unit π).tensorResₛₗ (ofModules π M) h t) =
      (ofModules π M).res h (counitLin π M U'.1 t)
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
    | tmul a x =>
      rw [tensorResₛₗ_tmul, counitLin_tmul, counitLin_tmul]
      exact ((ofModules π M).res_smul h _ _).symm
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

theorem counitTwist_app_tmul (U : V.affineOpens) (a : (OModulePresheaf.unit π).obj U.1) (x : (ofModules π M).obj U.1) :
    (counitTwist π M).app U (show ((OModulePresheaf.unit π).twist M).obj U.1 from a ⊗ₜ[Γ(V, U.1)] x) =
      (show Γ(V, U.1) from a) • x :=
  counitLin_tmul π M U.1 a x

end UnitCounit

end CohomologyVanishingNsmulDescent

open _root_.AlgebraicGeometry.OModulePresheaf in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : (n : K) ≠ 0)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (𝓝 : A.Modules) (e : 𝓝 ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓜)
    (𝒦 𝒦' : A.OrderedAffineCover) (i : ℕ)
    (h : Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒦' i)) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓜).HSucc 𝒦 i) := by
  classical
  haveI := hA.proper
  haveI := hA.smooth
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  obtain ⟨-, -, hfinγ, hflatγ, -, hrank⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
      K f L hc hA g n hn0
  haveI := hfinγ
  haveI := hflatγ
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : LocallyOfFinitePresentation (L.schemeNsmul n) := inferInstance

  have hdu : IsUnit (((n ^ (2 * g) : ℕ)) : K) := by
    rw [Nat.cast_pow]
    exact (isUnit_iff_ne_zero.mpr hn).pow _
  obtain ⟨r, hr⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit
      f (L.schemeNsmul n) (n ^ (2 * g)) hrank hdu

  have h𝓜loc := h𝓜.1
  have hγ𝓜loc := (h𝓜.pullback (L.schemeNsmul n)).1
  have h𝓝loc : ∀ x : A, ∃ (U : A.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓝 ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := fun x => by
    obtain ⟨U, hx, ⟨eU⟩⟩ := hγ𝓜loc x
    exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ eU⟩⟩

  have hover : L.schemeNsmul n ≫ f = f := L.schemeNsmul_over n
  haveI : IsSeparated (L.schemeNsmul n ≫ f) := by rw [hover]; infer_instance
  haveI h1 : Subsingleton ((OModulePresheaf.ofModules (L.schemeNsmul n ≫ f) 𝓝).HSucc 𝒦' i) := by
    rw [hover]; exact h
  obtain ⟨-, hcov⟩ :=
    AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
      (L.schemeNsmul n ≫ f) 𝓝
      (AlgebraicGeometry.OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial _ 𝓝 h𝓝loc)
      (𝒦.comap (L.schemeNsmul n)) 𝒦'
  obtain ⟨ecov⟩ := hcov i
  haveI h2 : Subsingleton ((OModulePresheaf.ofModules (L.schemeNsmul n ≫ f) 𝓝).HSucc (𝒦.comap (L.schemeNsmul n)) i) :=
    ecov.injective.subsingleton
  obtain ⟨-, hiso, -⟩ :=
    AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso (L.schemeNsmul n ≫ f) e.symm
      (𝒦.comap (L.schemeNsmul n))
  obtain ⟨eiso⟩ := hiso i
  haveI h3 : Subsingleton ((OModulePresheaf.ofModules (L.schemeNsmul n ≫ f)
      ((Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓜)).HSucc (𝒦.comap (L.schemeNsmul n)) i) :=
    eiso.injective.subsingleton
  obtain ⟨-, h764⟩ :=
    AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_pullback_comap_twist_pushforwardUnit
      f (L.schemeNsmul n) 𝒦 𝓜 h𝓜loc
  obtain ⟨obj72⟩ := h764 i
  haveI h4 : Subsingleton (((OModulePresheaf.pushforwardUnit f (L.schemeNsmul n)).twist 𝓜).HSucc 𝒦 i) :=
    obj72.symm.injective.subsingleton

  let u := CohomologyVanishingNsmulDescent.unitTwist f (L.schemeNsmul n) 𝓜
  let ρ : AffHom ((OModulePresheaf.pushforwardUnit f (L.schemeNsmul n)).twist 𝓜) (OModulePresheaf.ofModules f 𝓜) :=
    (CohomologyVanishingNsmulDescent.counitTwist f 𝓜).comp (CohomologyVanishingNsmulDescent.twistMap 𝓜 r)
  have hρu : ∀ (U : A.affineOpens) (x : (OModulePresheaf.ofModules f 𝓜).obj U.1), ρ.app U (u.app U x) = x := by
    intro U x
    have h1r : r.app U (CohomologyVanishingNsmulDescent.pushforwardUnitOneSection f (L.schemeNsmul n) U.1) = (show (OModulePresheaf.unit f).obj U.1 from (1 : Γ(A, U.1))) := by
      have := hr U 1
      rw [map_one] at this
      exact this
    show (CohomologyVanishingNsmulDescent.counitTwist f 𝓜).app U ((CohomologyVanishingNsmulDescent.twistMap 𝓜 r).app U ((CohomologyVanishingNsmulDescent.unitTwist f (L.schemeNsmul n) 𝓜).app U x)) = x
    rw [CohomologyVanishingNsmulDescent.unitTwist_app, CohomologyVanishingNsmulDescent.twistMap_tmul, h1r, CohomologyVanishingNsmulDescent.counitTwist_app_tmul]
    exact one_smul _ x
  exact (CohomologyVanishingNsmulDescent.HSuccMap_injective_of_leftInverse 𝒦 u ρ hρu i).subsingleton
end
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion
attribute [-instance] instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued
attribute [-instance] AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map
attribute [-simp] PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single
attribute [-simp] AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f
attribute [-simp] AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero
attribute [-simp] ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4
attribute [-simp] ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd
attribute [-simp] AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily
attribute [-simp] AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app
attribute [-simp] AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val
attribute [-simp] AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : (n : K) ≠ 0)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (𝓝 : A.Modules) (e : 𝓝 ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓜)
    (𝒦 𝒦' : A.OrderedAffineCover) (i : ℕ)
    (h : Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒦' i)) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓜).HSucc 𝒦 i) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul.solution
end
