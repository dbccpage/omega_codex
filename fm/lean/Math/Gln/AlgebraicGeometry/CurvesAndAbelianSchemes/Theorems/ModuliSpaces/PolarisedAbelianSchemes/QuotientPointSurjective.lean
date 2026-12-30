import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.FiniteFlatPreimage
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.IsoEquivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackIdentity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Ideals.FiniteBasicOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.LocalPullbackOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.EtaleLocalPropertyIsoInvariant
section
namespace FermatProofs.S_AlgebraicGeometry_epi_specMap_of_injective_of_finite

set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.IdealSheafData.ideal_bot LocallyRingedSpace Surjective Scheme.ker_of_isAffine Scheme.Hom Scheme.forgetToLocallyRingedSpace Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme SheafedSpace.epi_of_base_surjective_of_stalk_mono PresheafedSpace Scheme.Hom.app_injective IsSchemeTheoreticallyDominant LocallyRingedSpace.forgetToSheafedSpace PresheafedSpace.congr_app SheafedSpace.forgetToPresheafedSpace SheafedSpace isSchemeTheoreticallyDominant_iff Scheme.IdealSheafData.ofIdealTop_ideal Scheme.IdealSheafData Scheme.ΓSpecIso"
p2m_open "AlgebraicGeometry"

namespace PresheafedSpace p2m_export "AlgebraicGeometry.PresheafedSpace" "Hom ext Γ congr_app" end PresheafedSpace
p2m_open_scoped "AlgebraicGeometry.PresheafedSpace" in

theorem PresheafedSpace.epi_of_base_surjective_of_mono_c_app {C : Type*} [Category C]
    {X Y : PresheafedSpace C} (f : X ⟶ Y)
    (h₁ : Function.Surjective f.base) (h₂ : ∀ U, Mono (f.c.app U)) : Epi f := by
  constructor
  intro Z ⟨g, gc⟩ ⟨h, hc⟩ e
  obtain rfl : g = h := ConcreteCategory.hom_ext _ _ fun y => by
    rw [← (h₁ y).choose_spec]
    simpa using congr(($e).base.hom (h₁ y).choose)
  suffices hgh : gc = hc by subst hgh; rfl
  refine NatTrans.ext (funext fun U => ?_)
  have key := PresheafedSpace.congr_app e U
  dsimp at key
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at key
  exact (cancel_mono (f.c.app _)).mp key

namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "IdealSheafData.ideal_bot ker_of_isAffine Hom Γ forgetToLocallyRingedSpace ΓSpecIso_inv_naturality Hom.app_injective Opens IdealSheafData.ofIdealTop_ideal IdealSheafData ΓSpecIso" end Scheme
p2m_open_scoped "AlgebraicGeometry.Scheme" in

theorem Scheme.epi_of_surjective_of_app_injective {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    (h : ∀ U : Y.Opens, Function.Injective (f.app U)) : Epi f := by
  apply CategoryTheory.Functor.epi_of_epi_map Scheme.forgetToLocallyRingedSpace
  apply CategoryTheory.Functor.epi_of_epi_map LocallyRingedSpace.forgetToSheafedSpace
  apply CategoryTheory.Functor.epi_of_epi_map SheafedSpace.forgetToPresheafedSpace
  apply PresheafedSpace.epi_of_base_surjective_of_mono_c_app _ ‹Surjective f›.surj
  intro U
  exact ConcreteCategory.mono_of_injective (f.app (unop U)) (h (unop U))

theorem isSchemeTheoreticallyDominant_specMap_of_injective {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Injective φ) : IsSchemeTheoreticallyDominant (Spec.map φ) := by
  rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine]
  have happ : Function.Injective (Spec.map φ).appTop := by
    have h1 : (Spec.map φ).appTop = (Scheme.ΓSpecIso A).hom ≫ φ ≫ (Scheme.ΓSpecIso B).inv := by
      rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
    rw [h1]
    intro x y hxy
    simp only [CategoryTheory.comp_apply] at hxy
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).1
      (hφ ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).1 hxy))
  rw [(RingHom.injective_iff_ker_eq_bot _).mp happ]
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ideal_bot]

end AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_epi_specMap_of_injective_of_finite.AlgebraicGeometry in
theorem solution
    {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Injective φ) (hfin : φ.Finite) :
    CategoryTheory.Epi (AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ)) := by
  haveI : Surjective (Spec.map (CommRingCat.ofHom φ)) :=
    ⟨hfin.to_isIntegral.comap_surjective hφ⟩
  haveI := isSchemeTheoreticallyDominant_specMap_of_injective (CommRingCat.ofHom φ) hφ
  exact Scheme.epi_of_surjective_of_app_injective _ ((Spec.map (CommRingCat.ofHom φ)).app_injective)
end S_AlgebraicGeometry_epi_specMap_of_injective_of_finite
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem AlgebraicGeometry.epi_specMap_of_injective_of_finite
    {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Injective φ) (hfin : φ.Finite) :
    CategoryTheory.Epi (AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_epi_specMap_of_injective_of_finite.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

theorem solution
    {H M : Scheme.{u}} (q : H ⟶ M) [IsFinite q] [Flat q] [Etale q] (hqsurj : Function.Surjective q.base)
    {S : Type u} [CommRing S] (x : Spec (CommRingCat.of S) ⟶ M) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra S S'),
      Module.Finite S S' ∧ Module.FaithfullyFlat S S' ∧ Algebra.Etale S S' ∧
      ∃ y : Spec (CommRingCat.of S') ⟶ H, IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S S'))) y x q := by
  classical
  haveI : Surjective q := ⟨hqsurj⟩
  haveI : IsAffine (pullback x q) := isAffine_of_isAffineHom (pullback.fst x q)

  let R₀ : Type u := Γ(Spec (CommRingCat.of S), ⊤)
  let S' : Type u := Γ(pullback x q, ⊤)
  let fst := pullback.fst x q
  letI algR₀ : Algebra S R₀ := (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.toAlgebra
  letI alg' : Algebra R₀ S' := (pullback.fst x q).appTop.hom.toAlgebra
  letI algS' : Algebra S S' := ((pullback.fst x q).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
  haveI : IsScalarTower S R₀ S' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  let eR : S ≃ₐ[S] R₀ :=
    AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of S)).symm.commRingCatIsoToRingEquiv) (fun _ => rfl)
  haveI : Module.Finite S R₀ := Module.Finite.equiv eR.toLinearEquiv
  haveI : Module.FaithfullyFlat S R₀ := Module.FaithfullyFlat.of_linearEquiv S S eR.toLinearEquiv.symm
  haveI : Algebra.Etale S R₀ :=
    { formallyEtale := Algebra.FormallyEtale.of_equiv eR, finitePresentation := Algebra.FinitePresentation.equiv eR }

  haveI : Module.Finite R₀ S' := IsFinite.finite_app (f := pullback.fst x q) ⊤ (isAffineOpen_top _)
  haveI : Module.FaithfullyFlat R₀ S' :=
    (AlgebraicGeometry.isAffineOpen_preimage_and_faithfullyFlat_of_isFinite_of_flat_of_surjective (pullback.fst x q)
      (pullback.fst x q).surjective ⊤ (isAffineOpen_top _)).2.2
  haveI : Algebra.Etale R₀ S' := by
    have h := Etale.etale_appLE (pullback.fst x q) (U := ⊤) (isAffineOpen_top _) (V := ⊤) (isAffineOpen_top _) le_top
    have h1 : (pullback.fst x q).appLE ⊤ ⊤ le_top = (pullback.fst x q).appTop := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [h1] at h
    exact h
  refine ⟨S', inferInstance, algS', Module.Finite.trans R₀ S', Module.FaithfullyFlat.trans S R₀ S', Algebra.Etale.comp S R₀ S',
    (pullback x q).isoSpec.inv ≫ pullback.snd x q, ?_⟩
  have hfst : Spec.map (CommRingCat.ofHom (algebraMap S S')) = (pullback x q).isoSpec.inv ≫ pullback.fst x q := by
    show Spec.map (CommRingCat.ofHom (((pullback.fst x q).appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom)) = _
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      Scheme.isoSpec_inv_naturality]
  rw [hfst]
  exact IsPullback.of_iso (IsPullback.of_hasPullback x q) (pullback x q).isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
end S_AlgebraicGeometry_exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~isAffineOpen_preimage_and_faithfullyFlat_of_isFinite_of_flat_of_surjective"
open scoped TensorProduct

theorem AlgebraicGeometry.exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective
    {H M : Scheme.{u}} (q : H ⟶ M) [IsFinite q] [Flat q] [Etale q] (hqsurj : Function.Surjective q.base)
    {S : Type u} [CommRing S] (x : Spec (CommRingCat.of S) ⟶ M) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra S S'),
      Module.Finite S S' ∧ Module.FaithfullyFlat S S' ∧ Algebra.Etale S S' ∧
      ∃ y : Spec (CommRingCat.of S') ⟶ H, IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S S'))) y x q := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective.solution
end
section


namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_pt_eq_of_finite_free_transitive
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace FreeQuotientPointLifting

theorem iso_toPolarisedAbelianScheme {g N n : ℕ} {S : Type} [CommRing S] {X X' : FramedPolarisedAbelianScheme g N n S}
    (h : FramedPolarisedAbelianScheme.Iso X X') :
    PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme := by
  obtain ⟨e, he, -, hhom, hP, hloc⟩ := h
  exact ⟨e, he, hhom, hP, hloc⟩

theorem isPullback_toPolarisedAbelianScheme₂ {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'}
    {X : FramedPolarisedAbelianScheme g N n S} {X' : FramedPolarisedAbelianScheme g N n S'}
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') :
    PolarisedAbelianScheme.IsPullback φ X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme := by
  obtain ⟨gA, hg, hhom, hP, polarization_condition, -⟩ := h
  exact ⟨gA, hg, hhom, hP, polarization_condition⟩

theorem exists_specMap_away_eq_comp_ι {S : Type} [CommRing S] (U : (Spec (CommRingCat.of S)).Opens) (g : S)
    (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)) ⊆ (U : Set (Spec (CommRingCat.of S)))) :
    ∃ k : Spec (CommRingCat.of (Localization.Away g)) ⟶ U,
      k ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) := by
  refine ⟨IsOpenImmersion.lift U.ι (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g)))) ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  rw [Scheme.Opens.range_ι]
  rintro x ⟨y, rfl⟩
  apply hg
  have : (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g)))).base y ∈
      Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away g))) := ⟨y, rfl⟩
  rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g] at this

end FreeQuotientPointLifting

theorem solution
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ)

    (hqfin : IsFinite q) (hqflat : Flat q) (hqet : Etale q) (hqsurj : Function.Surjective q.base)
    (hqloc : ∀ {T : Scheme.{0}} (t₁ t₂ : T ⟶ HΘ), t₁ ≫ q = t₂ ≫ q →
      ∀ p : T, ∃ (γ : Γ) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ γ).hom)
    (hquniq : ∀ {T : Scheme.{0}} (t : T ⟶ HΘ) (γ : Γ), Nonempty T → t ≫ (ρ γ).hom = t → γ = 1)
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM)
    (hpt : (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (X' : FramedPolarisedAbelianScheme g N n S') (hX' : Θ S' X'),
        PolarisedAbelianScheme.IsPullback φ U.val X'.toPolarisedAbelianScheme →
        (ptΘ S' s' X' hX').1 ≫ q = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1)) :
    ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πM),
      ∃ U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S, pt S s U = x := by
  intro S _ s x
  classical
  haveI := hqfin; haveI := hqflat; haveI := hqet
  have hunit : ∀ (T : Type) [CommRing T] (τ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of 𝒪)), IsUnit ((n : ℕ) : T) := by
    intro T _ τ
    have := hn'.map (Spec.preimage τ).hom
    rwa [map_natCast] at this
  have Tr : ∀ {T : Type} [CommRing T] (a b c : PolarisedAbelianScheme g (N + 1) n T),
      PolarisedAbelianScheme.Iso a b → PolarisedAbelianScheme.Iso b c → PolarisedAbelianScheme.Iso a c :=
    fun a b c => (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (g := g) (d := N + 1) (n := n)).2.2 a b c
  have Sy : ∀ {T : Type} [CommRing T] (a b : PolarisedAbelianScheme g (N + 1) n T),
      PolarisedAbelianScheme.Iso a b → PolarisedAbelianScheme.Iso b a :=
    fun a b => (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (g := g) (d := N + 1) (n := n)).2.1 a b

  obtain ⟨S', _, _, hfinS', hffS', hetS', y, hsq⟩ := AlgebraicGeometry.exists_finite_faithfullyFlat_etale_isPullback_specMap_of_isFinite_of_flat_of_etale_of_surjective q hqsurj x.1
  haveI := hfinS'; haveI := hffS'; haveI := hetS'
  let s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ s
  have hy : y ≫ πΘ = s' := by
    rw [← hqπ, ← Category.assoc, ← hsq.w, Category.assoc, x.2]
  obtain ⟨X', hΘ', hptX'⟩ := hpt_surjective S' s' ⟨y, hy⟩
  have hptX'1 : (ptΘ S' s' X' hΘ').1 = y := congrArg Subtype.val hptX'

  have locIso : ∀ (T : Type) [CommRing T] (τ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of 𝒪))
      (Z₁ Z₂ : FramedPolarisedAbelianScheme g N n T) (h₁ : Θ T Z₁) (h₂ : Θ T Z₂),
      (ptΘ T τ Z₁ h₁).1 ≫ q = (ptΘ T τ Z₂ h₂).1 ≫ q →
      PolarisedAbelianScheme.Iso Z₁.toPolarisedAbelianScheme Z₂.toPolarisedAbelianScheme := by
    intro T _ τ Z₁ Z₂ h₁ h₂ ht
    have hcov : ∀ 𝔭 : PrimeSpectrum T, ∃ r : T, r ∉ 𝔭.asIdeal ∧ ∃ γ : Γ,
        Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r))) ≫ (ptΘ T τ Z₂ h₂).1 =
          Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r))) ≫ (ptΘ T τ Z₁ h₁).1 ≫ (ρ γ).hom := by
      intro 𝔭
      obtain ⟨γ, Uo, h𝔭, hUo⟩ := hqloc _ _ ht 𝔭
      obtain ⟨_, ⟨r, rfl⟩, hr𝔭, hrU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h𝔭 Uo.isOpen
      obtain ⟨k, hk⟩ := FreeQuotientPointLifting.exists_specMap_away_eq_comp_ι Uo r hrU
      refine ⟨r, hr𝔭, γ, ?_⟩
      rw [← hk, Category.assoc, hUo, Category.assoc]
    obtain ⟨m, r, hr, hγ⟩ := Ideal.exists_finset_span_eq_top_of_forall_prime_exists_not_mem _ hcov
    have hlociso : ∀ (i : Fin m) (v v' : PolarisedAbelianScheme g (N + 1) n (Localization.Away (r i))),
        PolarisedAbelianScheme.IsPullback (algebraMap T (Localization.Away (r i))) Z₁.toPolarisedAbelianScheme v →
        PolarisedAbelianScheme.IsPullback (algebraMap T (Localization.Away (r i))) Z₂.toPolarisedAbelianScheme v' →
        PolarisedAbelianScheme.Iso v v' := by
      intro i v v' hv hv'
      obtain ⟨γ, hγ⟩ := hγ i
      let B := Localization.Away (r i)
      let sB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap T B)) ≫ τ
      obtain ⟨Y₁, hY₁⟩ := hΘBC (algebraMap T B) Z₁
      obtain ⟨Y₂, hY₂⟩ := hΘBC (algebraMap T B) Z₂
      have hΘY₁ : Θ B Y₁ := hΘbc T B τ _ Z₁ Y₁ hY₁ h₁
      have hΘY₂ : Θ B Y₂ := hΘbc T B τ _ Z₂ Y₂ hY₂ h₂
      have e1 := hpt_pullback T B (algebraMap T B) τ sB rfl Z₁ Y₁ h₁ hΘY₁ hY₁
      have e2 := hpt_pullback T B (algebraMap T B) τ sB rfl Z₂ Y₂ h₂ hΘY₂ hY₂
      have e3 := hact_pt B sB γ Y₁ hΘY₁
      have hpteq : ptΘ B sB (act B sB γ Y₁) (hactΘ B sB γ Y₁ hΘY₁) = ptΘ B sB Y₂ hΘY₂ := by
        apply Subtype.ext
        rw [e3, e2, e1, Category.assoc, hγ]
      have hisoF := hpt_injective B sB _ _ _ _ hpteq
      have hisoY : PolarisedAbelianScheme.Iso Y₁.toPolarisedAbelianScheme Y₂.toPolarisedAbelianScheme := by
        rw [← hact_val B sB γ Y₁]
        exact FreeQuotientPointLifting.iso_toPolarisedAbelianScheme hisoF
      have k1 : PolarisedAbelianScheme.Iso v Y₁.toPolarisedAbelianScheme :=
        AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ _ _ _ hv (FreeQuotientPointLifting.isPullback_toPolarisedAbelianScheme₂ hY₁)
      have k3 : PolarisedAbelianScheme.Iso Y₂.toPolarisedAbelianScheme v' :=
        AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ _ _ _ (FreeQuotientPointLifting.isPullback_toPolarisedAbelianScheme₂ hY₂) hv'
      exact Tr _ _ _ (Tr _ _ _ k1 hisoY) k3
    exact (hyp285 hn (hunit T τ) r hr (fun i => Localization.Away (r i))).2 _ _ hlociso

  let u' := X'.toPolarisedAbelianScheme
  have hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g (N + 1) n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ := by
    intro v₁ v₂ hv₁ hv₂
    let S'' := S' ⊗[S] S'
    let iL : S' →+* S'' := (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom
    let iR : S' →+* S'' := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom
    let s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap S S'')) ≫ s
    have hL : iL.comp (algebraMap S S') = algebraMap S S'' := (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S'').comp_algebraMap
    have hR : iR.comp (algebraMap S S') = algebraMap S S'' := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S'').comp_algebraMap
    have hsL : Spec.map (CommRingCat.ofHom iL) ≫ s' = s'' := by
      show Spec.map (CommRingCat.ofHom iL) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ s = _
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hL]
    have hsR : Spec.map (CommRingCat.ofHom iR) ≫ s' = s'' := by
      show Spec.map (CommRingCat.ofHom iR) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ s = _
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hR]

    obtain ⟨X₁, hX₁⟩ := hΘBC iL X'
    obtain ⟨X₂, hX₂⟩ := hΘBC iR X'
    have hΘ₁ : Θ S'' X₁ := hΘbc S' S'' s' iL X' X₁ hX₁ hΘ'
    have hΘ₂ : Θ S'' X₂ := hΘbc S' S'' s' iR X' X₂ hX₂ hΘ'
    have e1 := hpt_pullback S' S'' iL s' s'' hsL X' X₁ hΘ' hΘ₁ hX₁
    have e2 := hpt_pullback S' S'' iR s' s'' hsR X' X₂ hΘ' hΘ₂ hX₂
    have ht : (ptΘ S'' s'' X₁ hΘ₁).1 ≫ q = (ptΘ S'' s'' X₂ hΘ₂).1 ≫ q := by
      rw [e1, e2, hptX'1, Category.assoc, Category.assoc, ← hsq.w, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hL, hR]
    have hiso12 := locIso S'' s'' X₁ X₂ hΘ₁ hΘ₂ ht
    have k1 : PolarisedAbelianScheme.Iso v₁ X₁.toPolarisedAbelianScheme :=
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ _ _ _ hv₁ (FreeQuotientPointLifting.isPullback_toPolarisedAbelianScheme₂ hX₁)
    have k3 : PolarisedAbelianScheme.Iso X₂.toPolarisedAbelianScheme v₂ :=
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ _ _ _ (FreeQuotientPointLifting.isPullback_toPolarisedAbelianScheme₂ hX₂) hv₂
    exact Tr _ _ _ (Tr _ _ _ k1 hiso12) k3

  obtain ⟨u, hu⟩ := (hEFF hn (hunit S s) S' u' hdesc).1
  obtain ⟨v, hv⟩ := hBC (algebraMap S S') u
  have hvu' : PolarisedAbelianScheme.Iso v u' := hu v hv

  have hQu' : Q S' u' := hΘQ S' s' X' hΘ'
  have hQv : Q S' v := AlgebraicGeometry.PolarisedAbelianScheme.of_iso_of_forall_isPullback_of_forall_faithfullyFlat_etale Q
      (fun φ u₁ u₂ h₁ h₂ => property_baseChange _ _ φ u₁ u₂ h₁ h₂) (fun S'' _ _ _ _ u₁ u₂ h₁ h₂ => hQdesc _ S'' u₁ u₂ h₁ h₂) u' v (Sy _ _ hvu') hQu'
  have hQu : Q S u := hQdesc S S' u v hv hQv
  refine ⟨⟨u, hQu⟩, ?_⟩

  apply Subtype.ext
  obtain ⟨m, r, hr, hloc⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_cover_isPullback_of_isPullback_of_iso v u' hvu'

  haveI : Epi (Spec.map (CommRingCat.ofHom (algebraMap S S'))) :=
    AlgebraicGeometry.epi_specMap_of_injective_of_finite _
      (FaithfulSMul.algebraMap_injective S S') (RingHom.finite_algebraMap.mpr hfinS')
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap S S')))]
  apply Scheme.Cover.hom_ext (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of S') r hr).openCover
  intro j
  show Spec.map (CommRingCat.ofHom (algebraMap S' (Localization.Away (r j)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ (pt S s ⟨u, hQu⟩).1 =
    Spec.map (CommRingCat.ofHom (algebraMap S' (Localization.Away (r j)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ x.1
  let B := Localization.Away (r j)
  let sB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap S' B)) ≫ s'
  obtain ⟨Xj, hXj⟩ := hΘBC (algebraMap S' B) X'
  have hΘj : Θ B Xj := hΘbc S' B s' _ X' Xj hXj hΘ'

  have hpj : PolarisedAbelianScheme.IsPullback ((algebraMap S' B).comp (algebraMap S S')) u Xj.toPolarisedAbelianScheme :=
    AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hv (hloc j _ (FreeQuotientPointLifting.isPullback_toPolarisedAbelianScheme₂ hXj))
  have c1 := hpt S B ((algebraMap S' B).comp (algebraMap S S')) s sB
    (by show Spec.map _ ≫ s = Spec.map _ ≫ Spec.map _ ≫ s
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) ⟨u, hQu⟩ Xj hΘj hpj
  have c2 := hpt_pullback S' B (algebraMap S' B) s' sB rfl X' Xj hΘ' hΘj hXj
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] at c1
  rw [← c1, c2, hptX'1, Category.assoc, hsq.w]
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_pt_eq_of_finite_free_transitive
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_pt_eq_of_finite_free_transitive
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ)

    (hqfin : IsFinite q) (hqflat : Flat q) (hqet : Etale q) (hqsurj : Function.Surjective q.base)
    (hqloc : ∀ {T : Scheme.{0}} (t₁ t₂ : T ⟶ HΘ), t₁ ≫ q = t₂ ≫ q →
      ∀ p : T, ∃ (γ : Γ) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ γ).hom)
    (hquniq : ∀ {T : Scheme.{0}} (t : T ⟶ HΘ) (γ : Γ), Nonempty T → t ≫ (ρ γ).hom = t → γ = 1)
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM)
    (hpt : (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (X' : FramedPolarisedAbelianScheme g N n S') (hX' : Θ S' X'),
        PolarisedAbelianScheme.IsPullback φ U.val X'.toPolarisedAbelianScheme →
        (ptΘ S' s' X' hX').1 ≫ q = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1)) :
    ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πM),
      ∃ U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S, pt S s U = x := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_pt_eq_of_finite_free_transitive.solution
end
