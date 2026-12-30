import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Descent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.UniversallyClosedTubeLemma
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.Unit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ResidueIrreducibleFibreCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleIffGlobalSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.FiniteOfProper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.ResidueUpperSemicontinuity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.ProperFlatModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FinitePresentationOverNoetherian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.FinitelyGeneratedSubalgebraDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOfBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.OfIrreducible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective HasRingHomProperty.descendsAlong IsLocalIso QuasiCompact IsLocalIso.le_of_isZariskiLocalAtSource Scheme Smooth Flat Etale flat_and_surjective_SpecMap_iff HasRingHomProperty"
p2m_open "AlgebraicGeometry"

theorem desc_smooth_descendsAlong :
    DescendsAlong (@Smooth : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  refine HasRingHomProperty.descendsAlong (P := @Smooth) (P' := @Surjective ⊓ @Flat)
    (Q := fun f => f.Smooth) (Q' := fun f => f.FaithfullyFlat)
    (H₁ := ?_) (H₂ := ?_) RingHom.Smooth.codescendsAlong_faithfullyFlat
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  · intro R S f hf
    exact (flat_and_surjective_SpecMap_iff f).mp ⟨hf.2, hf.1⟩

end AlgebraicGeometry

open CategoryTheory _root_.CategoryTheory.MorphismProperty _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact.AlgebraicGeometry in
theorem solution :
    DescendsAlong (@Smooth : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  AlgebraicGeometry.desc_smooth_descendsAlong
end S_AlgebraicGeometry_Smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact
end FermatProofs
end
section

universe u

open CategoryTheory MorphismProperty AlgebraicGeometry

theorem AlgebraicGeometry.Smooth.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong (@Smooth : MorphismProperty Scheme.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact.solution
end
section
namespace FermatProofs.S_Algebra_isSmoothAt_of_isSmoothAt_fiber

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

universe u

open TensorProduct

namespace ResidueFieldTensorSurjective

theorem includeRight_surjective_of_residueField (Rp Sq : Type u) [CommRing Rp] [IsLocalRing Rp] [CommRing Sq]
    [Algebra Rp Sq] :
    Function.Surjective (Algebra.TensorProduct.includeRight :
      Sq →ₐ[Rp] IsLocalRing.ResidueField Rp ⊗[Rp] Sq) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul c t =>
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨a • t, ?_⟩
    rw [map_smul, Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx; obtain ⟨t, rfl⟩ := hy
    exact ⟨s + t, map_add _ _ _⟩

end ResidueFieldTensorSurjective

open ResidueFieldTensorSurjective in
theorem solution
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [Algebra.FinitePresentation R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom = q)
    [Algebra.IsSmoothAt p.ResidueField Q] :
    Algebra.IsSmoothAt R q := by
  classical

  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  letI instRpSq : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  have hle : Algebra.algebraMapSubmonoid S p.primeCompl ≤ q.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩ h
    apply hx
    have : x ∈ q.under R := Ideal.mem_comap.mpr h
    rwa [← Ideal.over_def q p] at this
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom (M := Algebra.algebraMapSubmonoid S p.primeCompl)
    (f := Algebra.ofId S Sq) (fun y => IsLocalization.map_units Sq ⟨y.1, hle y.2⟩)
  letI instSpSq : Algebra Sp Sq := f.toRingHom.toAlgebra
  haveI : IsScalarTower S Sp Sq := IsScalarTower.of_algebraMap_eq fun s => (f.commutes s).symm
  haveI : IsScalarTower R Sp Sq := IsScalarTower.to₁₃₄ R S Sp Sq
  haveI : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    IsLocalization.isLocalization_of_submonoid_le Sp Sq (Algebra.algebraMapSubmonoid S p.primeCompl) q.primeCompl hle
  haveI : Algebra.IsPushout R Rp S Sp := (Algebra.isPushout_of_isLocalization p.primeCompl Rp S Sp).symm
  haveI : Algebra.FinitePresentation Rp Sp := Algebra.FinitePresentation.equiv (Algebra.IsPushout.equiv R Rp S Sp)

  letI instSMulLaurentSectionFamily : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  let T : Type u := (p.Fiber S) ⊗[S] Sq
  let M : Submonoid (p.Fiber S) := Algebra.algebraMapSubmonoid (p.Fiber S) q.primeCompl
  haveI : IsLocalization M T := IsLocalization.tensor Sq q.primeCompl
  have halg : ∀ s : S, algebraMap S (p.Fiber S) s = (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) s :=
    fun _ => rfl
  have hMQ : Disjoint (M : Set (p.Fiber S)) (Q : Set (p.Fiber S)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsQ
    apply hs
    rw [← hQ]
    exact hsQ
  haveI hQT : (Q.map (algebraMap (p.Fiber S) T)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M T Q ‹_› hMQ
  haveI : Nontrivial T := nontrivial_of_ne 0 1 fun h =>
    hQT.ne_top ((Ideal.eq_top_iff_one _).mpr (by rw [← h]; exact Ideal.zero_mem _))

  let κ := p.ResidueField
  let e : κ ⊗[R] S ≃ₐ[S] S ⊗[R] κ := { Algebra.TensorProduct.comm R κ S with commutes' := fun _ => rfl }
  let e₁ : T ≃ₐ[S] Sq ⊗[S] (κ ⊗[R] S) := Algebra.TensorProduct.comm S (κ ⊗[R] S) Sq
  let e₂ : Sq ⊗[S] (κ ⊗[R] S) ≃ₐ[S] Sq ⊗[S] (S ⊗[R] κ) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : Sq ≃ₐ[S] Sq) e
  let e₃ : Sq ⊗[S] (S ⊗[R] κ) ≃ₐ[S] Sq ⊗[R] κ := Algebra.TensorProduct.cancelBaseChange R S S Sq κ
  let e₄ : Sq ⊗[R] κ ≃ₐ[R] κ ⊗[R] Sq := Algebra.TensorProduct.comm R Sq κ
  let e₅ : κ ⊗[R] Sq ≃ₐ[R] κ ⊗[Rp] Sq := Algebra.TensorProduct.equivOfCompatibleSMul Rp R R κ Sq
  let e' : T ≃ₐ[R] κ ⊗[Rp] Sq :=
    (((e₁.trans e₂).trans e₃).restrictScalars R).trans (e₄.trans e₅)
  haveI : IsLocalRing T := by
    refine IsLocalRing.of_surjective' (e'.symm.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := Rp) (A := κ) (B := Sq)).toRingHom) ?_
    exact e'.symm.surjective.comp (includeRight_surjective_of_residueField Rp Sq)

  let P : Ideal (p.Fiber S) := (IsLocalRing.maximalIdeal T).comap (algebraMap (p.Fiber S) T)
  haveI hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hQP : Q ≤ P := le_trans Ideal.le_comap_map (Ideal.comap_mono (IsLocalRing.le_maximalIdeal hQT.ne_top))
  have hMP : Disjoint (M : Set (p.Fiber S)) (P : Set (p.Fiber S)) := by
    rw [Set.disjoint_left]
    intro y hy hyP
    exact (IsLocalRing.mem_maximalIdeal _).mp hyP (IsLocalization.map_units T ⟨y, hy⟩)
  have hPq : P.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom = q := by
    apply le_antisymm
    · intro s hs
      by_contra hsq
      exact Set.disjoint_left.mp hMP ⟨s, hsq, rfl⟩ hs
    · rw [← hQ]
      exact Ideal.comap_mono hQP
  have hPQ : P = Q := by
    have h := (PrimeSpectrum.preimageEquivFiber R S ⟨p, ‹_›⟩).symm.injective
      (a₁ := ⟨P, hP⟩) (a₂ := ⟨Q, ‹_›⟩) (Subtype.ext (PrimeSpectrum.ext (hPq.trans hQ.symm)))
    exact congrArg PrimeSpectrum.asIdeal h

  haveI : IsLocalization.AtPrime T Q := by
    refine IsLocalization.of_le M Q.primeCompl (fun y hy hyQ => Set.disjoint_left.mp hMQ hy hyQ) ?_
    intro y hy
    by_contra h
    apply hy
    rw [← hPQ]
    exact (IsLocalRing.mem_maximalIdeal _).mpr h

  haveI : IsScalarTower κ (p.Fiber S) T := inferInstance
  let eQ : Localization.AtPrime Q ≃ₐ[p.Fiber S] T :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) T
  have hsm : Algebra.FormallySmooth κ (Localization.AtPrime Q) := ‹Algebra.IsSmoothAt κ Q›
  haveI : Algebra.FormallySmooth κ T :=
    @Algebra.FormallySmooth.of_equiv κ _ (Localization.AtPrime Q) T _ _ _ _ hsm (eQ.restrictScalars κ)

  have hcomm : ((e' : T →ₐ[R] κ ⊗[Rp] Sq).comp (IsScalarTower.toAlgHom R κ T)).comp (IsScalarTower.toAlgHom R R κ) =
      ((IsScalarTower.toAlgHom R κ (κ ⊗[Rp] Sq))).comp (IsScalarTower.toAlgHom R R κ) := by
    ext
  have hcomm' : (e' : T →ₐ[R] κ ⊗[Rp] Sq).comp (IsScalarTower.toAlgHom R κ T) = IsScalarTower.toAlgHom R κ (κ ⊗[Rp] Sq) :=
    Ideal.ResidueField.algHom_ext hcomm
  let e'' : T ≃ₐ[κ] κ ⊗[Rp] Sq :=
    AlgEquiv.ofRingEquiv (f := e'.toRingEquiv) (fun c => congrArg (fun g => g c) hcomm')
  haveI : Algebra.FormallySmooth (IsLocalRing.ResidueField Rp) (IsLocalRing.ResidueField Rp ⊗[Rp] Sq) :=
    @Algebra.FormallySmooth.of_equiv κ _ T (κ ⊗[Rp] Sq) _ _ _ _ ‹Algebra.FormallySmooth κ T› e''

  haveI : IsScalarTower Rp Sp Sq := IsScalarTower.of_algebraMap_eq' (IsLocalization.ringHom_ext p.primeCompl (by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R Rp Sp, ← IsScalarTower.algebraMap_eq R Sp Sq,
      ← IsScalarTower.algebraMap_eq R Rp Sq]))
  haveI : Algebra.FormallySmooth Rp Sq :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (Algebra.algebraMapSubmonoid Sp q.primeCompl)
  exact Algebra.FormallySmooth.comp R Rp Sq
end S_Algebra_isSmoothAt_of_isSmoothAt_fiber
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Algebra.isSmoothAt_of_isSmoothAt_fiber
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [Algebra.FinitePresentation R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom = q)
    [Algebra.IsSmoothAt p.ResidueField Q] :
    Algebra.IsSmoothAt R q := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_isSmoothAt_of_isSmoothAt_fiber.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.map_appLE Scheme.Hom.preimage_smoothLocus_eq Scheme.Opens.topIso_inv pullbackSpecIso_inv_snd LocallyOfFinitePresentation.finitePresentation_appLE formallySmooth_stalkMap_iff Scheme.Hom Scheme.Γ IsAffineOpen.fromSpec_top Scheme.Spec.residueFieldIso IsAffineOpen.SpecMap_appLE_fromSpec Spec isPullback_fiberToSpecResidueField_of_isPullback Scheme.Hom.stalkMap_comp Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Smooth pullbackSpecIso Scheme.isoSpec_Spec_inv IsAffineOpen.isoSpec_hom_appTop pullbackRestrictIsoRestrict_inv_fst_assoc IsOpenImmersion Scheme.Opens.topIso_hom Scheme.Hom.comp_base Scheme.Hom.comp_appTop Flat pullbackSpecIso_inv_fst exists_isAffineOpen_mem_and_subset isAffineOpen_top IsAffineOpen.comap_primeIdealOf_appLE Scheme.Hom.mem_smoothLocus Scheme.Spec IsAffineOpen Smooth.smooth_appLE Flat.comp pullbackRestrictIsoRestrict FormallyUnramified Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE Flat.flat_appLE LocallyOfFinitePresentation Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField IsAffineHom Scheme.Opens.ι_appTop Scheme.Hom.comp_apply Scheme.Hom.appLE morphismRestrict_appLE Scheme.ΓSpecIso Scheme.TwoAffineOpenCover"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom.map_appLE fromSpecResidueField Hom.preimage_smoothLocus_eq Opens.topIso_inv Hom Γ topIso_hom Spec.residueFieldIso topIso Hom.stalkMap_comp ΓSpecIso_inv_naturality isoSpec_Spec_inv Opens.topIso_hom Hom.comp_base Hom.comp_appTop isoSpec residueField Hom.mem_smoothLocus isBasis_affineOpens Opens residue Hom.appLE_map Hom.app_eq_appLE Spec.map_residueFieldIso_inv_eq_fromSpecResidueField Opens.ι_appTop Hom.comp_apply Hom.appLE ΓSpecIso TwoAffineOpenCover"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "specMap algebraOfHom algebraMap_algebraOfHom pullback"
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace AffineBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
variable (A : Type u) [CommRing A] [Algebra R A]

abbrev XA : Scheme.{u} := Limits.pullback c (specMap R A)

private abbrev _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange.fst : XA c A ⟶ X := Limits.pullback.fst c (specMap R A)
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange" "fst"

private abbrev _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange.snd : XA c A ⟶ Spec (.of A) := Limits.pullback.snd c (specMap R A)

p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange" "snd"
variable (U : X.Opens) (hU : IsAffineOpen U)

theorem specMap_algebraMap_eq :
    letI := algebraOfHom c U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ c := by
  letI := algebraOfHom c U
  have halg : (algebraMap R Γ(X, U)) = ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom := rfl
  rw [halg, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec c (isAffineOpen_top (Spec (.of R))) hU (le_top : U ≤ c ⁻¹ᵁ ⊤)]

def pullbackAffineOpenIsoSpecTensor :
    letI := algebraOfHom c U
    ((fst c A) ⁻¹ᵁ U).toScheme ≅ Spec (.of (Γ(X, U) ⊗[R] A)) :=
  letI := algebraOfHom c U
  (pullbackRestrictIsoRestrict (fst c A) U).symm
    ≪≫ pullbackSymmetry _ _
    ≪≫ pullbackRightPullbackFstIso c (specMap R A) U.ι
    ≪≫ asIso (pullback.map (U.ι ≫ c) (specMap R A)
        (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) (specMap R A)
        hU.isoSpec.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, specMap_algebraMap_eq c U hU, ← hU.isoSpec_inv_ι_assoc, Iso.hom_inv_id_assoc])
        (by rw [Category.id_comp, Category.comp_id]))
    ≪≫ pullbackSpecIso R Γ(X, U) A

def sigma :
    letI := algebraOfHom c U
    (Γ(X, U) ⊗[R] A) ≃+* Γ(XA c A, (fst c A) ⁻¹ᵁ U) :=
  letI := algebraOfHom c U
  ((Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[R] A))).symm
    ≪≫ Scheme.Γ.mapIso (pullbackAffineOpenIsoSpecTensor c A U hU).op
    ≪≫ ((fst c A) ⁻¹ᵁ U).topIso).commRingCatIsoToRingEquiv

theorem sigma_apply (x : letI := algebraOfHom c U; Γ(X, U) ⊗[R] A) :
    letI := algebraOfHom c U
    sigma c A U hU x = ((Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[R] A))).inv
      ≫ (pullbackAffineOpenIsoSpecTensor c A U hU).hom.appTop ≫ ((fst c A) ⁻¹ᵁ U).topIso.hom).hom x :=
  rfl

theorem iso_hom_comp_sndLeg :
    letI := algebraOfHom c U
    ((fst c A) ⁻¹ᵁ U).ι ≫ snd c A
      = (pullbackAffineOpenIsoSpecTensor c A U hU).hom
        ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] Γ(X, U) ⊗[R] A)) := by
  letI := algebraOfHom c U
  rw [pullbackAffineOpenIsoSpecTensor, ← pullbackSpecIso_inv_snd R Γ(X, U) A]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    pullback.lift_snd, Category.comp_id, pullbackRightPullbackFstIso_hom_snd,
    pullbackSymmetry_hom_comp_snd_assoc, pullbackRestrictIsoRestrict_inv_fst_assoc]

theorem iso_hom_comp_fstLeg :
    letI := algebraOfHom c U
    (pullbackAffineOpenIsoSpecTensor c A U hU).hom
        ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(X, U) →+* Γ(X, U) ⊗[R] A))
      = ((fst c A) ∣_ U) ≫ hU.isoSpec.hom := by
  letI := algebraOfHom c U
  rw [pullbackAffineOpenIsoSpecTensor, ← pullbackSpecIso_inv_fst R Γ(X, U) A]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    pullback.lift_fst, pullbackRightPullbackFstIso_hom_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc]
  rfl

omit [CommRing R] in
theorem opens_ι_appTop_topIso_hom {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appTop ≫ V.topIso.hom = Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (Y.presheaf.map_comp _ _).symm.trans (congrArg Y.presheaf.map (Subsingleton.elim _ _))

omit [CommRing R] in
theorem topIso_morphismRestrict_appTop_topIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) (W : Z.Opens) :
    W.topIso.inv ≫ (g ∣_ W).appTop ≫ (g ⁻¹ᵁ W).topIso.hom = g.app W := by
  simp only [Scheme.Opens.topIso_inv, eqToHom_op, TopologicalSpace.Opens.map_top,
    Scheme.Opens.topIso_hom, Scheme.Hom.app_eq_appLE, morphismRestrict_appLE]
  erw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

theorem sigma_tmul_one (s : Γ(X, U)) :
    letI := algebraOfHom c U
    sigma c A U hU (s ⊗ₜ[R] (1 : A)) = ((fst c A).app U).hom s := by
  letI := algebraOfHom c U
  rw [sigma_apply]
  have hiL : s ⊗ₜ[R] (1 : A)
      = (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(X, U) →+* Γ(X, U) ⊗[R] A)).hom s := rfl
  rw [hiL, ← CommRingCat.comp_apply, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    ← Category.assoc _ _ (((fst c A) ⁻¹ᵁ U).topIso.hom), ← Scheme.Hom.comp_appTop,
    iso_hom_comp_fstLeg c A U hU, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop]
  have hΓ : (Scheme.ΓSpecIso (CommRingCat.of Γ(X, U))).inv ≫ (Scheme.ΓSpecIso Γ(X, U)).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  simp only [← Category.assoc]
  rw [hΓ, Category.id_comp, Category.assoc, topIso_morphismRestrict_appTop_topIso]

theorem sigma_one_tmul (a : A) :
    letI := algebraOfHom c U
    sigma c A U hU ((1 : Γ(X, U)) ⊗ₜ[R] a)
      = ((XA c A).presheaf.map (homOfLE (le_top : (fst c A) ⁻¹ᵁ U ≤ ⊤)).op).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (snd c A).appTop).hom a) := by
  letI := algebraOfHom c U
  rw [sigma_apply]
  have hiR : (1 : Γ(X, U)) ⊗ₜ[R] a
      = (CommRingCat.ofHom (R := A) (S := Γ(X, U) ⊗[R] A)
          (Algebra.TensorProduct.includeRight : A →ₐ[R] Γ(X, U) ⊗[R] A)).hom a := rfl
  rw [hiR, ← CommRingCat.comp_apply, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    ← Category.assoc _ _ (((fst c A) ⁻¹ᵁ U).topIso.hom), ← Scheme.Hom.comp_appTop,
    ← iso_hom_comp_sndLeg c A U hU, Scheme.Hom.comp_appTop, Category.assoc,
    opens_ι_appTop_topIso_hom ((fst c A) ⁻¹ᵁ U)]
  rfl

theorem algebraMap_sndAlgebra (a : A) :
    (algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)).algebraMap a
      = ((XA c A).presheaf.map (homOfLE (le_top : (fst c A) ⁻¹ᵁ U ≤ ⊤)).op).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (snd c A).appTop).hom a) := by
  rw [algebraMap_algebraOfHom, Scheme.Hom.appLE, CommRingCat.comp_apply, CommRingCat.comp_apply]
  rfl

def algEquiv :
    letI := algebraOfHom c U; letI := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    (A ⊗[R] Γ(X, U)) ≃ₐ[A] Γ(XA c A, (fst c A) ⁻¹ᵁ U) :=
  letI := algebraOfHom c U; letI := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R A Γ(X, U)).toRingEquiv.trans (sigma c A U hU))
    (fun a => by
      show sigma c A U hU ((Algebra.TensorProduct.comm R A Γ(X, U)) (algebraMap A (A ⊗[R] Γ(X, U)) a)) = _
      rw [Algebra.TensorProduct.algebraMap_apply, show algebraMap A A a = a from rfl,
        Algebra.TensorProduct.comm_tmul, sigma_one_tmul, algebraMap_sndAlgebra])

theorem algEquiv_one_tmul (s : Γ(X, U)) :
    letI := algebraOfHom c U; letI := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    algEquiv c A U hU ((1 : A) ⊗ₜ[R] s) = ((fst c A).app U).hom s := by
  letI := algebraOfHom c U; letI := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
  show sigma c A U hU ((Algebra.TensorProduct.comm R A Γ(X, U)) ((1 : A) ⊗ₜ[R] s)) = _
  rw [Algebra.TensorProduct.comm_tmul, sigma_tmul_one]

end AffineBaseChange
end AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.map_appLE Scheme.Hom.preimage_smoothLocus_eq Scheme.Opens.topIso_inv pullbackSpecIso_inv_snd LocallyOfFinitePresentation.finitePresentation_appLE formallySmooth_stalkMap_iff Scheme.Hom Scheme.Γ IsAffineOpen.fromSpec_top Scheme.Spec.residueFieldIso IsAffineOpen.SpecMap_appLE_fromSpec Spec isPullback_fiberToSpecResidueField_of_isPullback Scheme.Hom.stalkMap_comp Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Smooth pullbackSpecIso Scheme.isoSpec_Spec_inv IsAffineOpen.isoSpec_hom_appTop pullbackRestrictIsoRestrict_inv_fst_assoc IsOpenImmersion Scheme.Opens.topIso_hom Scheme.Hom.comp_base Scheme.Hom.comp_appTop Flat pullbackSpecIso_inv_fst exists_isAffineOpen_mem_and_subset isAffineOpen_top IsAffineOpen.comap_primeIdealOf_appLE Scheme.Hom.mem_smoothLocus Scheme.Spec IsAffineOpen Smooth.smooth_appLE Flat.comp pullbackRestrictIsoRestrict FormallyUnramified Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE Flat.flat_appLE LocallyOfFinitePresentation Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField IsAffineHom Scheme.Opens.ι_appTop Scheme.Hom.comp_apply Scheme.Hom.appLE morphismRestrict_appLE Scheme.ΓSpecIso Scheme.TwoAffineOpenCover"
namespace SmoothFibre
p2m_open "AlgebraicGeometry"

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange"

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
variable (k : Type u) [Field k] [Algebra R k]

scoped instance instIsAffineHomSpecMap : IsAffineHom (specMap R k) := by unfold specMap; infer_instance

scoped instance : IsAffineHom (fst c k) := MorphismProperty.pullback_fst _ _ inferInstance

theorem isAffineOpen_preimage_fst (U : X.Opens) (hU : IsAffineOpen U) : IsAffineOpen ((fst c k) ⁻¹ᵁ U) :=
  hU.preimage (fst c k)

theorem smooth_tensor_of_smooth_snd (U : X.Opens) (hU : IsAffineOpen U) (hsm : Smooth (snd c k)) :
    letI := algebraOfHom c U
    Algebra.Smooth k (k ⊗[R] Γ(X, U)) := by
  letI := algebraOfHom c U
  letI := algebraOfHom (snd c k) ((fst c k) ⁻¹ᵁ U)

  have h1 : (Scheme.Hom.appLE (snd c k) ⊤ ((fst c k) ⁻¹ᵁ U) le_top).hom.Smooth :=
    Smooth.smooth_appLE (snd c k) (isAffineOpen_top _) (isAffineOpen_preimage_fst c k U hU) le_top
  have h2 : ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appLE (snd c k) ⊤ ((fst c k) ⁻¹ᵁ U) le_top).hom.Smooth := by
    rw [CommRingCat.hom_comp]
    exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.bijective) h1
  have h3 : Algebra.Smooth k Γ(XA c k, (fst c k) ⁻¹ᵁ U) := h2
  exact Algebra.Smooth.of_equiv (algEquiv c k U hU).symm

end AlgebraicGeometry.SmoothFibre
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.SmoothFibre"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry"

namespace Algebra p2m_export "Algebra" "FormallySmooth ofId map_top FormallyUnramified.of_surjective FormallySmooth.of_equiv Smooth.of_equiv TensorProduct.includeRight algebraMap FormallyUnramified FormallySmooth.comp smoothLocus TensorProduct.comm TensorProduct.algebraMap_apply Smooth IsSmoothAt Smooth.comp id TensorProduct.comm_tmul Smooth.of_smooth_tensorProduct_of_faithfullyFlat TensorProduct.cancelBaseChange IsSmoothAt.of_formallySmooth_fiber FormallySmooth.of_restrictScalars TensorProduct.includeLeftRingHom FinitePresentation isSmoothAt_of_isSmoothAt_fiber IsSmoothAt.comap_algEquiv IsSmoothAt.of_algEquiv_of_comap_eq" end Algebra
p2m_open_scoped "Algebra" in

theorem Algebra.isSmoothAt_of_smooth_tensorProduct_field
    {R S k : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [Algebra.FinitePresentation R S]
    [Field k] [Algebra R k] [Algebra.Smooth k (k ⊗[R] S)]
    (q : Ideal S) [q.IsPrime] (hq : q.under R = RingHom.ker (algebraMap R k)) : Algebra.IsSmoothAt R q := by
  set p : Ideal R := RingHom.ker (algebraMap R k) with hp
  haveI : p.IsPrime := RingHom.ker_isPrime _
  haveI : q.LiesOver p := ⟨hq.symm⟩

  let ψ : p.ResidueField →+* k := Ideal.ResidueField.lift p (algebraMap R k) le_rfl (by
    intro r hr
    change IsUnit (algebraMap R k r)
    have : algebraMap R k r ≠ 0 := fun h => hr (show r ∈ RingHom.ker (algebraMap R k) from h)
    exact isUnit_iff_ne_zero.mpr this)
  letI : Algebra p.ResidueField k := ψ.toAlgebra
  haveI : IsScalarTower R p.ResidueField k := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R k r = ψ (algebraMap R p.ResidueField r)
    rw [Ideal.ResidueField.lift_algebraMap])
  haveI : Module.FaithfullyFlat p.ResidueField k := inferInstance

  let e : k ⊗[p.ResidueField] (p.ResidueField ⊗[R] S) ≃ₐ[k] k ⊗[R] S :=
    Algebra.TensorProduct.cancelBaseChange R p.ResidueField k k S
  haveI : Algebra.Smooth k (k ⊗[p.ResidueField] (p.Fiber S)) := Algebra.Smooth.of_equiv e.symm
  haveI : Algebra.Smooth p.ResidueField (p.Fiber S) := Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat k
  exact Algebra.IsSmoothAt.of_formallySmooth_fiber p q

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.map_appLE Scheme.Hom.preimage_smoothLocus_eq Scheme.Opens.topIso_inv pullbackSpecIso_inv_snd LocallyOfFinitePresentation.finitePresentation_appLE formallySmooth_stalkMap_iff Scheme.Hom Scheme.Γ IsAffineOpen.fromSpec_top Scheme.Spec.residueFieldIso IsAffineOpen.SpecMap_appLE_fromSpec Spec isPullback_fiberToSpecResidueField_of_isPullback Scheme.Hom.stalkMap_comp Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Smooth pullbackSpecIso Scheme.isoSpec_Spec_inv IsAffineOpen.isoSpec_hom_appTop pullbackRestrictIsoRestrict_inv_fst_assoc IsOpenImmersion Scheme.Opens.topIso_hom Scheme.Hom.comp_base Scheme.Hom.comp_appTop Flat pullbackSpecIso_inv_fst exists_isAffineOpen_mem_and_subset isAffineOpen_top IsAffineOpen.comap_primeIdealOf_appLE Scheme.Hom.mem_smoothLocus Scheme.Spec IsAffineOpen Smooth.smooth_appLE Flat.comp pullbackRestrictIsoRestrict FormallyUnramified Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE Flat.flat_appLE LocallyOfFinitePresentation Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField IsAffineHom Scheme.Opens.ι_appTop Scheme.Hom.comp_apply Scheme.Hom.appLE morphismRestrict_appLE Scheme.ΓSpecIso Scheme.TwoAffineOpenCover"
namespace SmoothFibre
p2m_open "AlgebraicGeometry"

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange"

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
variable (k : Type u) [Field k] [Algebra R k]

theorem base_fst_asIdeal (z : ↥(XA c k)) :
    (c.base ((fst c k).base z)).asIdeal = RingHom.ker (algebraMap R k) := by
  have h : c.base ((fst c k).base z) = (specMap R k).base ((snd c k).base z) := by
    have := congrArg (fun f => f.base z) (pullback.condition (f := c) (g := specMap R k))
    simpa only [Scheme.Hom.comp_base, TopCat.comp_app] using this
  rw [h]
  have hpt : (snd c k).base z = ⟨⊥, Ideal.isPrime_bot⟩ := Subsingleton.elim _ _
  rw [hpt]
  show (PrimeSpectrum.comap (CommRingCat.ofHom (algebraMap R k)).hom ⟨⊥, Ideal.isPrime_bot⟩).asIdeal = _
  rw [PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom, ← RingHom.ker_eq_comap_bot]

theorem comap_ΓSpecIso_inv_primeIdealOf_top (p : ↥(Spec (CommRingCat.of R))) :
    Ideal.comap (Scheme.ΓSpecIso (.of R)).inv.hom ((isAffineOpen_top (Spec (.of R))).primeIdealOf ⟨p, trivial⟩).asIdeal =
      p.asIdeal := by
  have h := (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec_primeIdealOf ⟨p, trivial⟩
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h

  have h' : PrimeSpectrum.comap (Scheme.ΓSpecIso (.of R)).inv.hom
      ((isAffineOpen_top (Spec (.of R))).primeIdealOf ⟨p, trivial⟩) = p := h
  rw [← PrimeSpectrum.comap_asIdeal, h']

variable [Flat c] [LocallyOfFinitePresentation c]

private theorem _root_.Algebra.IsSmoothAt.comap_algEquiv {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (Q : Ideal B) [Q.IsPrime] [Algebra.IsSmoothAt K Q] :
    Algebra.IsSmoothAt K (Q.comap e.toRingHom) := by
  set P := Q.comap e.toRingHom with hP
  have hQP : Q = P.comap e.symm.toRingHom := by
    ext b
    show b ∈ Q ↔ e (e.symm b) ∈ Q
    rw [e.apply_symm_apply]
  let φ : Localization.AtPrime P →+* Localization.AtPrime Q := Localization.localRingHom P Q e.toRingHom hP
  let ψ : Localization.AtPrime Q →+* Localization.AtPrime P := Localization.localRingHom Q P e.symm.toRingHom hQP
  have h1 : ψ.comp φ = RingHom.id _ := by
    refine IsLocalization.ringHom_ext P.primeCompl ?_
    ext a
    simp [φ, ψ, Localization.localRingHom_to_map]
  have h2 : φ.comp ψ = RingHom.id _ := by
    refine IsLocalization.ringHom_ext Q.primeCompl ?_
    ext b
    simp [φ, ψ, Localization.localRingHom_to_map]
  let E₀ : Localization.AtPrime P ≃+* Localization.AtPrime Q := RingEquiv.ofRingHom φ ψ h2 h1
  let E : Localization.AtPrime P ≃ₐ[K] Localization.AtPrime Q :=
    AlgEquiv.ofRingEquiv (f := E₀) (fun x => by
      show φ (algebraMap K _ x) = algebraMap K _ x
      rw [IsScalarTower.algebraMap_apply K A (Localization.AtPrime P), Localization.localRingHom_to_map,
        IsScalarTower.algebraMap_apply K B (Localization.AtPrime Q)]
      simp)
  exact Algebra.FormallySmooth.of_equiv E.symm

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.Algebra.IsSmoothAt.comap_algEquiv" "Algebra.IsSmoothAt.comap_algEquiv"

private theorem _root_.Algebra.IsSmoothAt.of_algEquiv_of_comap_eq {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (P : Ideal A) (Q : Ideal B) [P.IsPrime] [Q.IsPrime]
    (h : Q.comap e.toRingHom = P) [Algebra.IsSmoothAt K Q] : Algebra.IsSmoothAt K P := by
  subst h
  exact Algebra.IsSmoothAt.comap_algEquiv e Q

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.Algebra.IsSmoothAt.of_algEquiv_of_comap_eq" "Algebra.IsSmoothAt.of_algEquiv_of_comap_eq"

theorem mem_smoothLocus_of_mem_smoothLocus_snd_residueField (p : Ideal R) [p.IsPrime]
    (z : ↥(XA c p.ResidueField)) (hz : z ∈ (snd c p.ResidueField).smoothLocus) :
    (fst c p.ResidueField).base z ∈ c.smoothLocus := by
  classical
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (fst c p.ResidueField).base z ∈ (⊤ : X.Opens) from trivial)
  rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) V hV le_top hxV]
  letI instR' : Algebra Γ(Spec (.of R), ⊤) Γ(X, V) := (c.appLE ⊤ V le_top).hom.toAlgebra
  change Algebra.IsSmoothAt Γ(Spec (.of R), ⊤) (hV.primeIdealOf ⟨_, hxV⟩).asIdeal

  letI := algebraOfHom c V
  have hbij : Function.Bijective (Scheme.ΓSpecIso (.of R)).inv.hom :=
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.bijective
  haveI : Module.Flat R Γ(X, V) := by
    have h : ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ V le_top).hom.Flat := by
      rw [CommRingCat.hom_comp]
      exact RingHom.Flat.comp (RingHom.Flat.of_bijective hbij) (Flat.flat_appLE c (isAffineOpen_top _) hV le_top)
    exact h
  haveI : Algebra.FinitePresentation R Γ(X, V) := by
    have h : ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ V le_top).hom.FinitePresentation := by
      rw [CommRingCat.hom_comp]
      exact RingHom.FinitePresentation.comp
        (LocallyOfFinitePresentation.finitePresentation_appLE c (isAffineOpen_top _) hV le_top)
        (RingHom.FinitePresentation.of_bijective hbij)
    exact h

  have hq : (hV.primeIdealOf ⟨_, hxV⟩).asIdeal.under R = p := by
    rw [Ideal.under_def, show algebraMap R Γ(X, V) = (c.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
      from by rw [← CommRingCat.hom_comp]; rfl, ← Ideal.comap_comap, ← PrimeSpectrum.comap_asIdeal,
      IsAffineOpen.comap_primeIdealOf_appLE ⊤ (isAffineOpen_top _) V hV le_top hxV,
      comap_ΓSpecIso_inv_primeIdealOf_top, base_fst_asIdeal, Ideal.ker_algebraMap_residueField]
  haveI : (hV.primeIdealOf ⟨_, hxV⟩).asIdeal.LiesOver p := ⟨hq.symm⟩

  have hV' : IsAffineOpen ((fst c p.ResidueField) ⁻¹ᵁ V) := isAffineOpen_preimage_fst c p.ResidueField V hV
  have hzV' : z ∈ (fst c p.ResidueField) ⁻¹ᵁ V := hxV
  letI := algebraOfHom (snd c p.ResidueField) ((fst c p.ResidueField) ⁻¹ᵁ V)

  have hQ₀ : Algebra.IsSmoothAt p.ResidueField (hV'.primeIdealOf ⟨z, hzV'⟩).asIdeal := by
    have h := hz
    rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) _ hV' le_top hzV'] at h
    letI instk' : Algebra Γ(Spec (.of p.ResidueField), ⊤) Γ(XA c p.ResidueField, (fst c p.ResidueField) ⁻¹ᵁ V) :=
      ((snd c p.ResidueField).appLE ⊤ _ le_top).hom.toAlgebra
    change Algebra.IsSmoothAt Γ(Spec (.of p.ResidueField), ⊤) (hV'.primeIdealOf ⟨z, hzV'⟩).asIdeal at h
    letI : Algebra p.ResidueField Γ(Spec (.of p.ResidueField), ⊤) :=
      (Scheme.ΓSpecIso (.of p.ResidueField)).inv.hom.toAlgebra
    haveI : IsScalarTower p.ResidueField Γ(Spec (.of p.ResidueField), ⊤)
        Γ(XA c p.ResidueField, (fst c p.ResidueField) ⁻¹ᵁ V) :=
      IsScalarTower.of_algebraMap_eq (fun r => rfl)
    have hbijk : Function.Bijective (Scheme.ΓSpecIso (.of p.ResidueField)).inv.hom :=
      (Scheme.ΓSpecIso (.of p.ResidueField)).commRingCatIsoToRingEquiv.symm.bijective
    haveI : Algebra.FormallySmooth p.ResidueField Γ(Spec (.of p.ResidueField), ⊤) :=
      Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId p.ResidueField _) hbijk)
    haveI := h
    exact Algebra.FormallySmooth.comp p.ResidueField Γ(Spec (.of p.ResidueField), ⊤)
      (Localization.AtPrime (hV'.primeIdealOf ⟨z, hzV'⟩).asIdeal)

  let e := algEquiv c p.ResidueField V hV
  let Q : Ideal (p.Fiber Γ(X, V)) := (hV'.primeIdealOf ⟨z, hzV'⟩).asIdeal.comap e.toRingHom
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  haveI hQsm : Algebra.IsSmoothAt p.ResidueField Q := Algebra.IsSmoothAt.comap_algEquiv e _
  have hQ : Q.comap (Algebra.TensorProduct.includeRight : Γ(X, V) →ₐ[R] p.Fiber Γ(X, V)).toRingHom
      = (hV.primeIdealOf ⟨_, hxV⟩).asIdeal := by
    have hcomp : e.toRingHom.comp (Algebra.TensorProduct.includeRight : Γ(X, V) →ₐ[R] p.Fiber Γ(X, V)).toRingHom
        = ((fst c p.ResidueField).app V).hom := by
      ext s
      exact algEquiv_one_tmul c p.ResidueField V hV s
    show Ideal.comap _ (Ideal.comap _ _) = _
    rw [Ideal.comap_comap, hcomp, Scheme.Hom.app_eq_appLE]
    exact congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE (f := fst c p.ResidueField) V hV _ hV' le_rfl hzV')

  have hR : Algebra.IsSmoothAt R (hV.primeIdealOf ⟨_, hxV⟩).asIdeal :=
    Algebra.isSmoothAt_of_isSmoothAt_fiber p _ Q hQ

  letI : Algebra R Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom.toAlgebra
  haveI : IsScalarTower R Γ(Spec (.of R), ⊤) Γ(X, V) := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  haveI : Algebra.FormallyUnramified R Γ(Spec (.of R), ⊤) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId R Γ(Spec (.of R), ⊤)) hbij.2
  exact Algebra.FormallySmooth.of_restrictScalars R Γ(Spec (.of R), ⊤)
    (Localization.AtPrime (hV.primeIdealOf ⟨_, hxV⟩).asIdeal)

private theorem _root_.AlgebraicGeometry.SmoothFibre.smoothLocus_comp_of_isOpenImmersion {X' Y Z : Scheme.{u}} (f : X' ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (f ≫ g)] [IsOpenImmersion g] :
    (f ≫ g).smoothLocus = f.smoothLocus := by
  ext x
  show ((f ≫ g).stalkMap x).hom.FormallySmooth ↔ (f.stalkMap x).hom.FormallySmooth
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _

p2m_export "AlgebraicGeometry.SmoothFibre" "smoothLocus_comp_of_isOpenImmersion"

private theorem _root_.AlgebraicGeometry.SmoothFibre.smoothLocus_congr {X' Y : Scheme.{u}} {f g : X' ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst h
  rfl

p2m_export "AlgebraicGeometry.SmoothFibre" "smoothLocus_congr"

theorem H1_affine {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFinitePresentation c] [Flat c] (y : ↥(Spec (CommRingCat.of R)))
    [LocallyOfFinitePresentation (c.fiberToSpecResidueField y)]
    (z : ↥(c.fiber y)) (hz : z ∈ (c.fiberToSpecResidueField y).smoothLocus) :
    (c.fiberι y).base z ∈ c.smoothLocus := by
  let ι : Spec ((Spec (CommRingCat.of R)).residueField y) ⟶ Spec (CommRingCat.of y.asIdeal.ResidueField) :=
    Spec.map (Scheme.Spec.residueFieldIso (.of R) y).inv
  have hι : ι ≫ specMap R y.asIdeal.ResidueField = (Spec (CommRingCat.of R)).fromSpecResidueField y :=
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) y
  let m : c.fiber y ⟶ XA c y.asIdeal.ResidueField :=
    pullback.map c ((Spec (CommRingCat.of R)).fromSpecResidueField y) c (specMap R y.asIdeal.ResidueField) (𝟙 X) ι (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hι])
  haveI : IsIso ι := by simp only [ι]; infer_instance
  haveI : IsIso m := pullback.map_isIso c ((Spec (CommRingCat.of R)).fromSpecResidueField y) c
    (specMap R y.asIdeal.ResidueField) (𝟙 X) ι (𝟙 _) _ _
  have jFst_mem_Hom : m ≫ fst c y.asIdeal.ResidueField = c.fiberι y := by
    simp only [m, pullback.map, Category.comp_id]
    exact pullback.lift_fst _ _ _
  have jSnd_mem_Hom : m ≫ snd c y.asIdeal.ResidueField = c.fiberToSpecResidueField y ≫ ι := by
    simp only [m, pullback.map, Category.comp_id]
    exact pullback.lift_snd _ _ _

  have hz' : m.base z ∈ (snd c y.asIdeal.ResidueField).smoothLocus := by
    have h1 : z ∈ (c.fiberToSpecResidueField y ≫ ι).smoothLocus := by
      rw [smoothLocus_comp_of_isOpenImmersion]
      exact hz
    rw [smoothLocus_congr jSnd_mem_Hom.symm, ← Scheme.Hom.preimage_smoothLocus_eq] at h1
    exact h1
  have h := mem_smoothLocus_of_mem_smoothLocus_snd_residueField c y.asIdeal (m.base z) hz'
  have hmz : (fst c y.asIdeal.ResidueField).base (m.base z) = (c.fiberι y).base z := by
    rw [← Scheme.Hom.comp_apply, jFst_mem_Hom]
  rwa [hmz] at h

end AlgebraicGeometry.SmoothFibre
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.SmoothFibre"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.SmoothFibre"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.SmoothFibre"

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.map_appLE Scheme.Hom.preimage_smoothLocus_eq Scheme.Opens.topIso_inv pullbackSpecIso_inv_snd LocallyOfFinitePresentation.finitePresentation_appLE formallySmooth_stalkMap_iff Scheme.Hom Scheme.Γ IsAffineOpen.fromSpec_top Scheme.Spec.residueFieldIso IsAffineOpen.SpecMap_appLE_fromSpec Spec isPullback_fiberToSpecResidueField_of_isPullback Scheme.Hom.stalkMap_comp Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Smooth pullbackSpecIso Scheme.isoSpec_Spec_inv IsAffineOpen.isoSpec_hom_appTop pullbackRestrictIsoRestrict_inv_fst_assoc IsOpenImmersion Scheme.Opens.topIso_hom Scheme.Hom.comp_base Scheme.Hom.comp_appTop Flat pullbackSpecIso_inv_fst exists_isAffineOpen_mem_and_subset isAffineOpen_top IsAffineOpen.comap_primeIdealOf_appLE Scheme.Hom.mem_smoothLocus Scheme.Spec IsAffineOpen Smooth.smooth_appLE Flat.comp pullbackRestrictIsoRestrict FormallyUnramified Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE Flat.flat_appLE LocallyOfFinitePresentation Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField IsAffineHom Scheme.Opens.ι_appTop Scheme.Hom.comp_apply Scheme.Hom.appLE morphismRestrict_appLE Scheme.ΓSpecIso Scheme.TwoAffineOpenCover"
p2m_open "AlgebraicGeometry"

namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Hom.map_appLE fromSpecResidueField Hom.preimage_smoothLocus_eq Opens.topIso_inv Hom Γ topIso_hom Spec.residueFieldIso topIso Hom.stalkMap_comp ΓSpecIso_inv_naturality isoSpec_Spec_inv Opens.topIso_hom Hom.comp_base Hom.comp_appTop isoSpec residueField Hom.mem_smoothLocus isBasis_affineOpens Opens residue Hom.appLE_map Hom.app_eq_appLE Spec.map_residueFieldIso_inv_eq_fromSpecResidueField Opens.ι_appTop Hom.comp_apply Hom.appLE ΓSpecIso TwoAffineOpenCover" namespace Hom p2m_export "AlgebraicGeometry.Scheme.Hom" "map_appLE preimage_smoothLocus_eq app smoothLocus fiber stalkMap_comp smooth_appLE stalkMap appTop comp_base comp_appTop comp_app fiberι residueFieldMap mem_smoothLocus flat_appLE ker finitePresentation_appLE appLE_map app_eq_appLE fiberToSpecResidueField comp_apply appLE" end Scheme.Hom
p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom" in

theorem Scheme.Hom.smoothLocus_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] : f.smoothLocus = g.smoothLocus := by
  subst h; rfl

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom" in

theorem Scheme.Hom.smoothLocus_comp_of_isOpenImmersion {X Y Z : Scheme.{u}} (φ : X ⟶ Y) (e : Y ⟶ Z)
    [LocallyOfFinitePresentation φ] [IsOpenImmersion e] :
    (φ ≫ e).smoothLocus = φ.smoothLocus := by
  ext x
  change ((φ ≫ e).stalkMap x).hom.FormallySmooth ↔ (φ.stalkMap x).hom.FormallySmooth
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _

private theorem _root_.FibreSmoothLocus.fiberInclusion_mem_smoothLocus_general
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Flat f] (y : ↥Y)
    [LocallyOfFinitePresentation (f.fiberToSpecResidueField y)] (z : ↥(f.fiber y))
    (hz : z ∈ (f.fiberToSpecResidueField y).smoothLocus) :
    (f.fiberι y).base z ∈ f.smoothLocus := by

  obtain ⟨U, hU, hyU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (⊤ : Y.Opens) from trivial)
  haveI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hyr : y ∈ Set.range ⇑hU.fromSpec := by rw [hU.range_fromSpec]; exact hyU
  obtain ⟨y', rfl⟩ := hyr

  set f' := pullback.snd f hU.fromSpec with hf'
  haveI : LocallyOfFinitePresentation f' := MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ inferInstance
  haveI : LocallyOfFinitePresentation (f'.fiberToSpecResidueField y') :=
    MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ inferInstance

  have hsq := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f hU.fromSpec) y'
  set m := pullback.map f' ((Spec Γ(Y, U)).fromSpecResidueField y') f (Y.fromSpecResidueField (hU.fromSpec y'))
    (pullback.fst f hU.fromSpec) (Spec.map (hU.fromSpec.residueFieldMap y')) hU.fromSpec (IsPullback.of_hasPullback f hU.fromSpec).w.symm (by simp) with hm
  haveI : IsIso m := hsq.isIso_fst_of_isIso

  set z' : ↥(f'.fiber y') := (inv m).base z with hz'
  have hmz' : m.base z' = z := by
    change (inv m ≫ m).base z = z
    rw [IsIso.inv_hom_id]; rfl

  have hz'sm : z' ∈ (f'.fiberToSpecResidueField y').smoothLocus := by
    rw [Scheme.Hom.mem_smoothLocus]

    have h1 : ((m ≫ f.fiberToSpecResidueField (hU.fromSpec y')).stalkMap z').hom.FormallySmooth := by
      rw [Scheme.Hom.stalkMap_comp]
      refine (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ _).mpr ?_
      have hz0 := hz
      rw [Scheme.Hom.mem_smoothLocus, ← hmz'] at hz0
      exact hz0
    rw [hsq.w, Scheme.Hom.stalkMap_comp] at h1
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mp h1

  have isAffineOpen_coverInter := SmoothFibre.H1_affine f' y' z' hz'sm

  have hfst : (pullback.fst f hU.fromSpec) ⁻¹ᵁ f.smoothLocus = f'.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_congr pullback.condition,
      Scheme.Hom.smoothLocus_comp_of_isOpenImmersion]
  have hmfst : m ≫ f.fiberι (hU.fromSpec y') = f'.fiberι y' ≫ pullback.fst f hU.fromSpec := pullback.lift_fst _ _ _
  have : (f.fiberι (hU.fromSpec y')).base z = (pullback.fst f hU.fromSpec).base ((f'.fiberι y').base z') := by
    rw [← hmz']
    exact congrArg (fun φ => φ.base z') hmfst
  rw [this]
  change (f'.fiberι y').base z' ∈ (pullback.fst f hU.fromSpec) ⁻¹ᵁ f.smoothLocus
  rw [hfst]
  exact isAffineOpen_coverInter

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.FibreSmoothLocus.fiberInclusion_mem_smoothLocus_general" "FibreSmoothLocus.fiberInclusion_mem_smoothLocus_general"
end AlgebraicGeometry
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry.SmoothFibre"

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.AlgebraicGeometry in
theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Flat f] (y : ↥Y)
    [LocallyOfFinitePresentation (f.fiberToSpecResidueField y)] (z : ↥(f.fiber y))
    (hz : z ∈ (f.fiberToSpecResidueField y).smoothLocus) :
    (f.fiberι y).base z ∈ f.smoothLocus := by
  exact FibreSmoothLocus.fiberInclusion_mem_smoothLocus_general f y z hz
end S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Hom.fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Flat f] (y : ↥Y)
    [LocallyOfFinitePresentation (f.fiberToSpecResidueField y)] (z : ↥(f.fiber y))
    (hz : z ∈ (f.fiberToSpecResidueField y).smoothLocus) :
    (f.fiberι y).base z ∈ f.smoothLocus := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_smooth_pullback_snd_of_universallyClosed_of_flat
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace SmoothFibreLocusOpen

theorem smoothLocus_comp_of_isOpenImmersion {X U Y : Scheme.{u}} (g : X ⟶ U) (i : U ⟶ Y) [IsOpenImmersion i]
    [LocallyOfFinitePresentation g] : (g ≫ i).smoothLocus = g.smoothLocus := by
  ext x
  show x ∈ (g ≫ i).smoothLocus ↔ x ∈ g.smoothLocus
  simp only [Scheme.Hom.mem_smoothLocus]
  rw [Scheme.Hom.stalkMap_comp]
  change ((g.stalkMap x).hom.comp (i.stalkMap (g.base x)).hom).FormallySmooth ↔ (g.stalkMap x).hom.FormallySmooth
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso (i.stalkMap (g.base x)) (g.stalkMap x)

variable {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))

theorem smooth_morphismRestrict_of_forall_mem_smoothLocus [LocallyOfFinitePresentation f]
    (V : (Spec (CommRingCat.of S)).Opens) (hV : ∀ z : Z, f.base z ∈ (V : Set _) → z ∈ f.smoothLocus) :
    Smooth (f ∣_ V) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  intro z _
  rw [← smoothLocus_comp_of_isOpenImmersion (f ∣_ V) V.ι, Scheme.Hom.mem_smoothLocus, morphismRestrict_ι]
  have hz : (f ⁻¹ᵁ V).ι.base z ∈ f.smoothLocus := hV _ (by rw [Scheme.Opens.ι_apply]; exact z.2)
  exact (Scheme.Hom.mem_smoothLocus.mp ((Scheme.Hom.preimage_smoothLocus_eq (f ⁻¹ᵁ V).ι f).le hz))

theorem smooth_pullback_snd_of_smooth_morphismRestrict (V : (Spec (CommRingCat.of S)).Opens) [Smooth (f ∣_ V)]
    {k : Type u} [Field k] (x : S →+* k) (hx : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum S) ∈ V) :
    Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) := by

  have hrange : Set.range (Spec.map (CommRingCat.ofHom x)).base ⊆ Set.range V.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hp : (Spec.map (CommRingCat.ofHom x)).base p = (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum S) := by
      apply PrimeSpectrum.ext
      show (PrimeSpectrum.comap (CommRingCat.ofHom x).hom p).asIdeal = RingHom.ker x
      rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal, ← RingHom.ker_eq_comap_bot]
      rfl
    rw [hp]; exact hx
  let y := IsOpenImmersion.lift V.ι (Spec.map (CommRingCat.ofHom x)) hrange
  have hy : y ≫ V.ι = Spec.map (CommRingCat.ofHom x) := IsOpenImmersion.lift_fac _ _ _

  have houter : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom x))) (pullback.snd f (Spec.map (CommRingCat.ofHom x)))
      f (y ≫ V.ι) := by
    rw [hy]; exact IsPullback.of_hasPullback _ _
  have hl : Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom x))).base ⊆ Set.range (f ⁻¹ᵁ V).ι.base := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    show f.base ((pullback.fst f (Spec.map (CommRingCat.ofHom x))).base q) ∈ V
    have hc := congrArg (fun φ => φ.base q) (pullback.condition (f := f) (g := Spec.map (CommRingCat.ofHom x)))
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hc
    change f.base ((pullback.fst f (Spec.map (CommRingCat.ofHom x))).base q) ∈ V
    rw [hc]
    have hmem := hrange ⟨(pullback.snd f (Spec.map (CommRingCat.ofHom x))).base q, rfl⟩
    rwa [Scheme.Opens.range_ι] at hmem
  let t := IsOpenImmersion.lift (f ⁻¹ᵁ V).ι (pullback.fst f (Spec.map (CommRingCat.ofHom x))) hl
  have ht : t ≫ (f ⁻¹ᵁ V).ι = pullback.fst f (Spec.map (CommRingCat.ofHom x)) := IsOpenImmersion.lift_fac _ _ _
  have hsq : IsPullback t (pullback.snd f (Spec.map (CommRingCat.ofHom x))) (f ∣_ V) y := by
    refine IsPullback.of_right (by rw [ht]; exact houter) ?_ (isPullback_morphismRestrict f V).flip

    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc, ht, hy, pullback.condition]
  exact MorphismProperty.of_isPullback (P := @Smooth) hsq inferInstance

theorem mem_smoothLocus_of_smooth_geometricFibre [LocallyOfFinitePresentation f] [Flat f] (z : Z)
    (hs : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k), RingHom.ker x = (f.base z).asIdeal →
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))) :
    z ∈ f.smoothLocus := by
  set s := f.base z with hs_def
  let κ : Type u := ↑((Spec (CommRingCat.of S)).residueField s)
  let kb : Type u := AlgebraicClosure κ
  let h : Spec (CommRingCat.of kb) ⟶ Spec ((Spec (CommRingCat.of S)).residueField s) :=
    Spec.map (CommRingCat.ofHom (algebraMap κ kb))
  let h₀ := h ≫ (Spec (CommRingCat.of S)).fromSpecResidueField s
  obtain ⟨φ, hφ⟩ := Spec.map_surjective h₀

  have hker : RingHom.ker φ.hom = s.asIdeal := by
    have h1 : (Spec.map φ).base (IsLocalRing.closedPoint kb) = s := by
      rw [hφ]
      show ((Spec (CommRingCat.of S)).fromSpecResidueField s).base (h.base _) = s
      exact Scheme.fromSpecResidueField_apply _ _
    rw [Spec.map_apply] at h1
    have h2 : Ideal.comap φ.hom (IsLocalRing.closedPoint kb).asIdeal = s.asIdeal := by
      rw [← PrimeSpectrum.comap_asIdeal]; exact congrArg PrimeSpectrum.asIdeal h1
    rwa [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint kb).asIdeal, ← RingHom.ker_eq_comap_bot] at h2
  have hsm : Smooth (pullback.snd f h₀) := by
    rw [← hφ]; have := hs kb φ.hom hker; rwa [CommRingCat.ofHom_hom] at this

  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) h := by
    refine ⟨⟨?_, ?_⟩, inferInstance⟩
    · exact ⟨fun p => ⟨IsLocalRing.closedPoint kb, Subsingleton.elim _ _⟩⟩
    · rw [Flat.SpecMap_iff]
      show (algebraMap κ kb).Flat
      exact RingHom.flat_algebraMap_iff.mpr inferInstance

  have houter : IsPullback (pullback.fst f h₀) (pullback.snd f h₀) f (h ≫ (Spec (CommRingCat.of S)).fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  let t : pullback f h₀ ⟶ f.fiber s := pullback.lift (pullback.fst f h₀) (pullback.snd f h₀ ≫ h)
    (by rw [pullback.condition, Category.assoc])
  have ht : t ≫ pullback.fst f ((Spec (CommRingCat.of S)).fromSpecResidueField s) = pullback.fst f h₀ := pullback.lift_fst _ _ _
  have hsq : IsPullback t (pullback.snd f h₀) (f.fiberToSpecResidueField s) h := by
    refine IsPullback.of_right (by rw [ht]; exact houter) ?_ (IsPullback.of_hasPullback f ((Spec (CommRingCat.of S)).fromSpecResidueField s))
    exact pullback.lift_snd _ _ _
  haveI : Smooth (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip hQ hsm

  have hz : (f.fiberι s).base (f.asFiber z) = z := f.fiberι_asFiber z
  rw [← hz]
  refine Scheme.Hom.fiberInclusion_mem_smoothLocus_of_mem_smoothLocus_fiberToSpecResidueField f s _ ?_
  rw [Scheme.Hom.smoothLocus_eq_top]; trivial

theorem main {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    [UniversallyClosed f] [Flat f] [LocallyOfFinitePresentation f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))} ∧
    ∀ V : (Spec (CommRingCat.of S)).Opens,
      (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))} →
      Smooth (f ∣_ V) := by
  have hopen : IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ z : Z, f.base z = s → z ∈ f.smoothLocus} := by
    simpa using AlgebraicGeometry.isOpen_setOf_forall_preimage_mem_of_universallyClosed f (𝟙 Z) f.smoothLocus
  have key : {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))} =
      {s | ∀ z : Z, f.base z = s → z ∈ f.smoothLocus} := by
    ext s
    constructor
    · intro hs z hz
      subst hz
      exact mem_smoothLocus_of_smooth_geometricFibre f z hs
    · intro hs k _ _ x hx

      let W : (Spec (CommRingCat.of S)).Opens := ⟨{s | ∀ z : Z, f.base z = s → z ∈ f.smoothLocus}, hopen⟩
      haveI : Smooth (f ∣_ W) := smooth_morphismRestrict_of_forall_mem_smoothLocus f W (fun z hz => hz z rfl)
      refine smooth_pullback_snd_of_smooth_morphismRestrict f W x ?_
      have : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum S) = s := PrimeSpectrum.ext hx
      rw [this]; exact hs
  refine ⟨?_, fun V hV => ?_⟩
  · rw [key]; exact hopen
  · rw [key] at hV
    exact smooth_morphismRestrict_of_forall_mem_smoothLocus f V (fun z hz => hV hz z rfl)

end SmoothFibreLocusOpen

theorem solution
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    [UniversallyClosed f] [Flat f] [LocallyOfFinitePresentation f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))} ∧
    ∀ V : (Spec (CommRingCat.of S)).Opens,
      (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))} →
      Smooth (f ∣_ V) :=
  SmoothFibreLocusOpen.main f
end S_AlgebraicGeometry_isOpen_setOf_forall_smooth_pullback_snd_of_universallyClosed_of_flat
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~isOpen_setOf_forall_preimage_mem_of_universallyClosed"

universe u

theorem AlgebraicGeometry.isOpen_setOf_forall_smooth_pullback_snd_of_universallyClosed_of_flat
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    [UniversallyClosed f] [Flat f] [LocallyOfFinitePresentation f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))} ∧
    ∀ V : (Spec (CommRingCat.of S)).Opens,
      (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x)))} →
      Smooth (f ∣_ V) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_smooth_pullback_snd_of_universallyClosed_of_flat.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_finrank_sections_pullback_obj_unit_eq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (A : Type u) [CommRing A] [Algebra R A] :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
      ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf)) ⊤
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    (Module.Finite A Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf), ⊤) ↔
      Module.Finite A Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) ∧
    Module.finrank A Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf), ⊤)
      = Module.finrank A Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤) := by
  letI iA : Algebra A Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
    Scheme.TwoAffineOpenCover.algebraOfHom (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
  letI iM := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
      ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf)) ⊤
  obtain ⟨e⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_obj_unit_iso_unit
    (X := Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A)) (Y := X)
    (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))

  let L : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf), ⊤) ≃ₗ[A] Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
    { toFun := fun x => (show Γ(SheafOfModules.unit (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A)).ringCatSheaf, ⊤) from
        (e.hom.app ⊤) x)
      invFun := fun y => (e.inv.app ⊤) (show Γ(SheafOfModules.unit (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A)).ringCatSheaf, ⊤) from y)
      map_add' := fun x y => by
        show (e.hom.app ⊤) (x + y) = (e.hom.app ⊤) x + (e.hom.app ⊤) y
        exact map_add _ x y
      map_smul' := fun a x => by
        show (e.hom.app ⊤) ((algebraMap A Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤) a) • x)
          = (algebraMap A Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤) a) • (e.hom.app ⊤) x
        rw [Scheme.Modules.Hom.app_smul]
      left_inv := fun x => by
        show (e.hom.app ⊤ ≫ e.inv.app ⊤) x = x
        rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
      right_inv := fun y => by
        show (e.inv.app ⊤ ≫ e.hom.app ⊤) _ = _
        rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl }
  exact ⟨⟨fun _ => Module.Finite.equiv L, fun _ => Module.Finite.equiv L.symm⟩, L.finrank_eq⟩
end S_AlgebraicGeometry_Scheme_Modules_finrank_sections_pullback_obj_unit_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.finrank_sections_pullback_obj_unit_eq
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (A : Type u) [CommRing A] [Algebra R A] :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
      ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf)) ⊤
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    (Module.Finite A Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf), ⊤) ↔
      Module.Finite A Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) ∧
    Module.finrank A Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj
        (SheafOfModules.unit X.ringCatSheaf), ⊤)
      = Module.finrank A Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A), ⊤) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_finrank_sections_pullback_obj_unit_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth_of_isNoetherianRing
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
attribute [-simp] DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace IrreducibleFibreLocusNoetherian

section aux

variable {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) (𝔭 : ↥(Spec (CommRingCat.of S)))

theorem geometricallyIrreducible_fiber_iff :
    GeometricallyIrreducible (f.fiberToSpecResidueField 𝔭) ↔
      GeometricallyIrreducible (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField)) := by
  let e := Scheme.Spec.residueFieldIso (CommRingCat.of S) 𝔭
  let y : Spec (CommRingCat.of 𝔭.asIdeal.ResidueField) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S 𝔭.asIdeal.ResidueField))
  let y' := (Spec (CommRingCat.of S)).fromSpecResidueField 𝔭
  have hy' : Spec.map e.inv ≫ y = y' := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField _ _
  have hy : Spec.map e.hom ≫ y' = y := by
    rw [← hy', ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  constructor
  · intro h

    have houter : IsPullback (pullback.fst f y) (pullback.snd f y) f (Spec.map e.hom ≫ y') := by
      rw [hy]; exact IsPullback.of_hasPullback f y
    let t := pullback.lift (f := f) (g := y') (pullback.fst f y) (pullback.snd f y ≫ Spec.map e.hom)
      (by rw [houter.w, Category.assoc])
    have hsq : IsPullback t (pullback.snd f y) (f.fiberToSpecResidueField 𝔭) (Spec.map e.hom) :=
      IsPullback.of_right (by rw [pullback.lift_fst]; exact houter) (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback f y')
    exact MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) hsq h
  · intro h
    have houter : IsPullback (pullback.fst f y') (pullback.snd f y') f (Spec.map e.inv ≫ y) := by
      rw [hy']; exact IsPullback.of_hasPullback f y'
    let t := pullback.lift (f := f) (g := y) (pullback.fst f y') (pullback.snd f y' ≫ Spec.map e.inv)
      (by rw [houter.w, Category.assoc])
    have hsq : IsPullback t (pullback.snd f y') (pullback.snd f y) (Spec.map e.inv) :=
      IsPullback.of_right (by rw [pullback.lift_fst]; exact houter) (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback f y)
    exact MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) hsq h

theorem specMap_residueField_base (p : ↥(Spec (CommRingCat.of 𝔭.asIdeal.ResidueField))) :
    (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField).base p = 𝔭 := by
  apply PrimeSpectrum.ext
  show (PrimeSpectrum.comap (CommRingCat.ofHom (algebraMap S 𝔭.asIdeal.ResidueField)).hom p).asIdeal = 𝔭.asIdeal
  rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal, ← RingHom.ker_eq_comap_bot]
  exact Ideal.ker_algebraMap_residueField _

theorem nonempty_pullback_iff :
    Nonempty ↥(pullback f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField)) ↔ 𝔭 ∈ Set.range f.base := by
  constructor
  · rintro ⟨z⟩
    refine ⟨(pullback.fst f _).base z, ?_⟩
    have hc := congrArg (fun φ => φ.base z) (pullback.condition (f := f) (g := Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField))
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hc
    rw [hc]; exact specMap_residueField_base 𝔭 _
  · rintro ⟨z, hz⟩
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
      (g := Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField) z
      (IsLocalRing.closedPoint _) (by rw [hz, specMap_residueField_base])
    exact ⟨w⟩

end aux

theorem bijective_algebraMap_iff_finrank_le_one {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] [Nontrivial A]
    [Module.Finite κ A] : Function.Bijective (algebraMap κ A) ↔ Module.finrank κ A ≤ 1 := by
  constructor
  · intro hb
    have e : κ ≃ₗ[κ] A := LinearEquiv.ofBijective (Algebra.linearMap κ A) hb
    rw [← e.finrank_eq, Module.finrank_self]
  · intro h1
    have hpos : 0 < Module.finrank κ A := Module.finrank_pos
    have heq : Module.finrank κ κ = Module.finrank κ A := by rw [Module.finrank_self]; omega
    have hinj : Function.Injective (Algebra.linearMap κ A) := (algebraMap κ A).injective
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩

theorem mem_iff_finrank_le_one
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f]
    (𝔭 : ↥(Spec (CommRingCat.of S))) :
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = 𝔭.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) ↔
      (𝔭 ∈ Set.range f.base ∧
        letI := Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField)) ⊤
        Module.finrank 𝔭.asIdeal.ResidueField
          Γ(pullback f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField), ⊤) ≤ 1) := by
  let κ := 𝔭.asIdeal.ResidueField
  let y := Scheme.TwoAffineOpenCover.specMap S κ
  let fκ := pullback.snd f y
  letI instA := Scheme.TwoAffineOpenCover.algebraOfHom fκ ⊤
  rw [AlgebraicGeometry.forall_irreducibleSpace_pullback_iff_geometricallyIrreducible_fiberToSpecResidueField f 𝔭,
    geometricallyIrreducible_fiber_iff f 𝔭]

  haveI : Module.Finite κ Γ(pullback f y, ⊤) := by
    have h0 := AlgebraicGeometry.finite_appTop_of_isProper_of_isNoetherianRing fκ
    dsimp only [Scheme.Hom.appTop] at h0
    rw [Scheme.Hom.app_eq_appLE] at h0
    have h1 : ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ fκ.appLE ⊤ ⊤ le_top).hom.Finite := by
      rw [CommRingCat.hom_comp]
      exact RingHom.Finite.comp h0
        (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of κ)).inv).2)
    exact h1

  have hN1 : ∀ [Nonempty ↥(pullback f y)], GeometricallyIrreducible fκ ↔ Function.Bijective (algebraMap κ Γ(pullback f y, ⊤)) := by
    intro _
    have h := AlgebraicGeometry.geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth fκ
    dsimp only [Scheme.Hom.appTop] at h
    rw [Scheme.Hom.app_eq_appLE] at h
    exact h
  constructor
  · intro h
    haveI := h
    haveI : Nonempty ↥(pullback f y) := by
      obtain ⟨z, -⟩ := (inferInstance : Surjective fκ).1 (IsLocalRing.closedPoint κ)
      exact ⟨z⟩
    haveI : Nontrivial Γ(pullback f y, ⊤) :=
      ((pullback f y).presheaf.germ ⊤ (Classical.arbitrary _) trivial).hom.domain_nontrivial
    refine ⟨(nonempty_pullback_iff f 𝔭).mp inferInstance, ?_⟩
    exact (bijective_algebraMap_iff_finrank_le_one).mp (hN1.mp h)
  · rintro ⟨hmem, hle⟩
    haveI : Nonempty ↥(pullback f y) := (nonempty_pullback_iff f 𝔭).mpr hmem
    haveI : Nontrivial Γ(pullback f y, ⊤) :=
      ((pullback f y).presheaf.germ ⊤ (Classical.arbitrary _) trivial).hom.domain_nontrivial
    exact hN1.mpr ((bijective_algebraMap_iff_finrank_le_one).mpr hle)

theorem isClosed_setOf_two_le_finrank
    {S : Type u} [CommRing S] [IsNoetherianRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Flat f] :
    IsClosed {𝔭 : ↥(Spec (CommRingCat.of S)) |
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField)) ⊤
      2 ≤ Module.finrank 𝔭.asIdeal.ResidueField
        Γ(pullback f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField), ⊤)} := by
  have htriv : ∀ x : Z, ∃ (U : Z.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj (SheafOfModules.unit Z.ringCatSheaf) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    fun x => ⟨⊤, trivial, AlgebraicGeometry.Scheme.Modules.nonempty_pullback_obj_unit_iso_unit (⊤ : Z.Opens).ι⟩
  have h := AlgebraicGeometry.Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField f
    (SheafOfModules.unit Z.ringCatSheaf) htriv 2
  have hB : ∀ 𝔭 : ↥(Spec (CommRingCat.of S)),
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (pullback.fst f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField))).obj
          (SheafOfModules.unit Z.ringCatSheaf)) ⊤
      letI := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField)) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField Γ((Scheme.Modules.pullback (pullback.fst f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField))).obj
          (SheafOfModules.unit Z.ringCatSheaf), ⊤)
        = Module.finrank 𝔭.asIdeal.ResidueField Γ(pullback f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField), ⊤) := by
    intro 𝔭
    obtain ⟨-, h2⟩ := AlgebraicGeometry.Scheme.Modules.finrank_sections_pullback_obj_unit_eq f 𝔭.asIdeal.ResidueField
    exact h2
  have hset : {𝔭 : ↥(Spec (CommRingCat.of S)) |
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField)) ⊤
      2 ≤ Module.finrank 𝔭.asIdeal.ResidueField
        Γ(pullback f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField), ⊤)}
      = {𝔭 : ↥(Spec (CommRingCat.of S)) |
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (pullback.fst f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField))).obj
          (SheafOfModules.unit Z.ringCatSheaf)) ⊤
      2 ≤ Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback (pullback.fst f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField))).obj
          (SheafOfModules.unit Z.ringCatSheaf), ⊤)} := by
    ext 𝔭; simp only [Set.mem_setOf_eq]; rw [hB 𝔭]
  rw [hset]; exact h

theorem main
    {S : Type u} [CommRing S] [IsNoetherianRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))} := by
  have hEq : {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))}
      = Set.range f.base ∩ {𝔭 : ↥(Spec (CommRingCat.of S)) |
          letI := Scheme.TwoAffineOpenCover.algebraOfHom
            (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField)) ⊤
          2 ≤ Module.finrank 𝔭.asIdeal.ResidueField
            Γ(pullback f (Scheme.TwoAffineOpenCover.specMap S 𝔭.asIdeal.ResidueField), ⊤)}ᶜ := by
    ext 𝔭
    rw [Set.mem_setOf_eq, mem_iff_finrank_le_one f 𝔭, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq, not_le,
      Nat.lt_succ_iff]
  rw [hEq]
  exact f.isOpenMap.isOpen_range.inter (isClosed_setOf_two_le_finrank f).isOpen_compl

end IrreducibleFibreLocusNoetherian

theorem solution
    {S : Type u} [CommRing S] [IsNoetherianRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))} :=
  IrreducibleFibreLocusNoetherian.main f
end S_AlgebraicGeometry_isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth_of_isNoetherianRing
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding forall_irreducibleSpace_pullback_iff_geometricallyIrreducible_fiberToSpecResidueField geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth

universe u

theorem AlgebraicGeometry.isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth_of_isNoetherianRing
    {S : Type u} [CommRing S] [IsNoetherianRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth_of_isNoetherianRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂
attribute [-instance] ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq
attribute [-simp] DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace IrreducibleFibreLocusReduction

theorem exists_noetherian_model
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f] :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : Algebra T S)
      (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Spec (CommRingCat.of T)) (_ : IsProper f₁) (_ : Smooth f₁) (g₁ : Z ⟶ Z₁),
      IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap T S))) := by

  let A₀ : Type u := ULift.{u} ℤ
  haveI : IsNoetherianRing A₀ := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  letI : Algebra A₀ S := ((Int.castRingHom S).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom).toAlgebra

  obtain ⟨T₀, hT₀fg, -, X₀, f₀, π, hp₀, hfl₀, hsq₀⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation
      (A₀ := A₀) f ∅
  haveI := hp₀; haveI := hfl₀
  haveI : Algebra.FiniteType A₀ T₀ := ⟨(Subalgebra.fg_top T₀).mpr hT₀fg⟩
  haveI : IsNoetherianRing T₀ := Algebra.FiniteType.isNoetherianRing A₀ T₀
  haveI : LocallyOfFinitePresentation f₀ :=
    AlgebraicGeometry.locallyOfFinitePresentation_of_comp_eq_of_isLocallyNoetherian f₀ (𝟙 _) f₀ (Category.comp_id _)

  haveI : Smooth (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap T₀ S)))) := by
    rw [← hsq₀.isoPullback_inv_snd]
    infer_instance

  obtain ⟨T, hTfg, -, hsmooth⟩ := AlgebraicGeometry.Smooth.exists_fg_subalgebra_of_smooth_pullback_snd (A := S) f₀ ∅
  haveI : Algebra.FiniteType T₀ T := ⟨(Subalgebra.fg_top T).mpr hTfg⟩
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing T₀ T
  let locT : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of T₀) := Spec.map (CommRingCat.ofHom (algebraMap T₀ T))
  let locS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of T) := Spec.map (CommRingCat.ofHom (algebraMap T S))
  have hcomp : locS ≫ locT = Spec.map (CommRingCat.ofHom (algebraMap T₀ S)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hring : (algebraMap (↥T) S).comp (algebraMap (↥T₀) (↥T)) = algebraMap (↥T₀) S := RingHom.ext fun x => rfl
    rw [hring]
  let g₁ : Z ⟶ pullback f₀ locT := pullback.lift π (f ≫ locS) (by rw [Category.assoc, hcomp, hsq₀.w])
  refine ⟨T, inferInstance, inferInstance, inferInstance, pullback f₀ locT, pullback.snd f₀ locT, inferInstance, hsmooth, g₁, ?_⟩
  refine IsPullback.of_right (h₁₂ := pullback.fst f₀ locT) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f₀ locT)
  rw [pullback.lift_fst, hcomp]
  exact hsq₀

theorem geometricallyIrreducible_fiber_of_isPullback
    {S T : Type u} [CommRing S] [CommRing T] (φ : T →+* S)
    {Z Z₁ : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) (f₁ : Z₁ ⟶ Spec (CommRingCat.of T)) (g₁ : Z ⟶ Z₁)
    (h : IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom φ))) (s : ↥(Spec (CommRingCat.of S)))
    [hs : GeometricallyIrreducible (f.fiberToSpecResidueField s)] :
    GeometricallyIrreducible (f₁.fiberToSpecResidueField ((Spec.map (CommRingCat.ofHom φ)).base s)) := by
  classical
  have hsq := isPullback_fiberToSpecResidueField_of_isPullback h s

  let k : Type u := AlgebraicClosure ↑((Spec (CommRingCat.of S)).residueField s)
  let inst : Algebra ↑((Spec (CommRingCat.of T)).residueField ((Spec.map (CommRingCat.ofHom φ)).base s)) k :=
    ((algebraMap ↑((Spec (CommRingCat.of S)).residueField s) k).comp
      ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap s).hom).toAlgebra
  letI := inst
  have hab : Spec.map (CommRingCat.ofHom (algebraMap ↑((Spec (CommRingCat.of T)).residueField ((Spec.map (CommRingCat.ofHom φ)).base s)) k))
      = Spec.map (CommRingCat.ofHom (algebraMap ↑((Spec (CommRingCat.of S)).residueField s) k)) ≫
        Spec.map ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap s) := by
    rw [← Spec.map_comp]; rfl

  have hirr' : IrreducibleSpace ↑(pullback (f₁.fiberToSpecResidueField ((Spec.map (CommRingCat.ofHom φ)).base s))
      (Spec.map (CommRingCat.ofHom (algebraMap ↑((Spec (CommRingCat.of S)).residueField s) k)) ≫
        Spec.map ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap s))) := by
    have houter := IsPullback.of_hasPullback (f₁.fiberToSpecResidueField ((Spec.map (CommRingCat.ofHom φ)).base s))
      (Spec.map (CommRingCat.ofHom (algebraMap ↑((Spec (CommRingCat.of S)).residueField s) k)) ≫
        Spec.map ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap s))
    obtain ⟨l, hl₁, hl₂⟩ : ∃ l, l ≫ _ = pullback.fst _ _ ∧ l ≫ f.fiberToSpecResidueField s = pullback.snd _ _ ≫ _ :=
      ⟨hsq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↑((Spec (CommRingCat.of S)).residueField s) k)))
        (by rw [Category.assoc]; exact pullback.condition), hsq.lift_fst _ _ _, hsq.lift_snd _ _ _⟩
    have hleft := (IsPullback.paste_horiz_iff hsq hl₂).mp (hl₁.symm ▸ houter)
    exact hs.geometrically_irreducibleSpace _ l (pullback.snd _ _) hleft
  have hirr : IrreducibleSpace ↑(pullback (f₁.fiberToSpecResidueField ((Spec.map (CommRingCat.ofHom φ)).base s))
      (Spec.map (CommRingCat.ofHom (algebraMap ↑((Spec (CommRingCat.of T)).residueField ((Spec.map (CommRingCat.ofHom φ)).base s)) k)))) := by
    exact hab ▸ hirr'
  exact @AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_pullback_of_isAlgClosed _ _ _
    (f₁.fiberToSpecResidueField ((Spec.map (CommRingCat.ofHom φ)).base s)) k _ inst _ hirr

theorem geometricallyIrreducible_fiber_of_isPullback'
    {S T : Type u} [CommRing S] [CommRing T] (φ : T →+* S)
    {Z Z₁ : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) (f₁ : Z₁ ⟶ Spec (CommRingCat.of T)) (g₁ : Z ⟶ Z₁)
    (h : IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom φ))) (s : ↥(Spec (CommRingCat.of S)))
    [GeometricallyIrreducible (f₁.fiberToSpecResidueField ((Spec.map (CommRingCat.ofHom φ)).base s))] :
    GeometricallyIrreducible (f.fiberToSpecResidueField s) := by
  have hsq := isPullback_fiberToSpecResidueField_of_isPullback h s
  exact MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) hsq (by assumption)

theorem main
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))} := by
  obtain ⟨T, _, _, _, Z₁, f₁, _, _, g₁, hsq⟩ := exists_noetherian_model f
  have hU₁ := AlgebraicGeometry.isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth_of_isNoetherianRing f₁
  have hEq : {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))}
      = (Spec.map (CommRingCat.ofHom (algebraMap T S))).base ⁻¹'
        {t : ↥(Spec (CommRingCat.of T)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : T →+* k),
          RingHom.ker x = t.asIdeal → IrreducibleSpace ↥(pullback f₁ (Spec.map (CommRingCat.ofHom x)))} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [AlgebraicGeometry.forall_irreducibleSpace_pullback_iff_geometricallyIrreducible_fiberToSpecResidueField f s,
      AlgebraicGeometry.forall_irreducibleSpace_pullback_iff_geometricallyIrreducible_fiberToSpecResidueField f₁ _]
    exact ⟨fun _ => geometricallyIrreducible_fiber_of_isPullback (algebraMap T S) f f₁ g₁ hsq s,
      fun _ => geometricallyIrreducible_fiber_of_isPullback' (algebraMap T S) f f₁ g₁ hsq s⟩
  rw [hEq]
  exact hU₁.preimage (Spec.map (CommRingCat.ofHom (algebraMap T S))).continuous

end IrreducibleFibreLocusReduction

theorem solution
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))} :=
  IrreducibleFibreLocusReduction.main f
end S_AlgebraicGeometry_isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂
attribute [-instance] ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq
attribute [-simp] DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation

universe u

theorem AlgebraicGeometry.isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f] :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace FibreDimensionLocusOpen

theorem specMap_base_eq {S : Type u} [CommRing S] {k : Type u} [Field k] (x : S →+* k)
    (p : ↥(Spec (CommRingCat.of k))) :
    (Spec.map (CommRingCat.ofHom x)).base p = (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum S) := by
  apply PrimeSpectrum.ext
  show (PrimeSpectrum.comap (CommRingCat.ofHom x).hom p).asIdeal = RingHom.ker x
  rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal, ← RingHom.ker_eq_comap_bot]
  rfl

theorem exists_geomPoint {S : Type u} [CommRing S] (s : ↥(Spec (CommRingCat.of S))) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (x : S →+* k), RingHom.ker x = s.asIdeal := by
  refine ⟨AlgebraicClosure s.asIdeal.ResidueField, inferInstance, inferInstance,
    (algebraMap s.asIdeal.ResidueField (AlgebraicClosure s.asIdeal.ResidueField)).comp (algebraMap S s.asIdeal.ResidueField), ?_⟩
  rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap s.asIdeal.ResidueField _).injective,
    ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

variable {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))

theorem exists_smoothOfRelativeDimension_nhd [Smooth f] (z : Z) :
    ∃ (n : ℕ) (V : Z.Opens), z ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hzV, e, hstd⟩ := Smooth.exists_isStandardSmooth f z
  algebraize [(f.appLE U V e).hom]
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd
  have hn : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
    P.isStandardSmoothOfRelativeDimension rfl
  have h1 : SmoothOfRelativeDimension P.dimension (f.resLE U V e) := by
    haveI : IsAffine (↑V) := hV
    haveI : IsAffine (↑U) := hU
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension P.dimension)]
    refine RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso) _ ?_
    exact ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso).arrow_mk_iso_iff
      (arrowResLEAppIso f U V e)).mpr hn
  refine ⟨P.dimension, V, hzV, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact inferInstanceAs (SmoothOfRelativeDimension (P.dimension + 0) (f.resLE U V e ≫ U.ι))

theorem topologicalKrullDim_pullback_eq [Smooth f] {k : Type u} [Field k] (x : S →+* k)
    [IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))]
    (n : ℕ) (V : Z.Opens) [SmoothOfRelativeDimension n (V.ι ≫ f)]
    (w : ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) (hw : (pullback.fst f (Spec.map (CommRingCat.ofHom x))).base w ∈ V) :
    topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = n := by
  have hsq : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom x)) ∣_ V)
      ((pullback.fst f (Spec.map (CommRingCat.ofHom x)) ⁻¹ᵁ V).ι ≫ pullback.snd f (Spec.map (CommRingCat.ofHom x)))
      (V.ι ≫ f) (Spec.map (CommRingCat.ofHom x)) :=
    (isPullback_morphismRestrict (pullback.fst f (Spec.map (CommRingCat.ofHom x))) V).paste_vert
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom x)))
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange n
  haveI : SmoothOfRelativeDimension n
      ((pullback.fst f (Spec.map (CommRingCat.ofHom x)) ⁻¹ᵁ V).ι ≫ pullback.snd f (Spec.map (CommRingCat.ofHom x))) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) hsq (inferInstance : SmoothOfRelativeDimension n (V.ι ≫ f))
  haveI : SmoothOfRelativeDimension n (pullback.snd f (Spec.map (CommRingCat.ofHom x))) :=
    AlgebraicGeometry.smoothOfRelativeDimension_of_irreducibleSpace n (f := pullback.snd f (Spec.map (CommRingCat.ofHom x)))
      (V := (pullback.fst f (Spec.map (CommRingCat.ofHom x))) ⁻¹ᵁ V) ⟨w, hw⟩
  haveI : Nonempty ↥(pullback f (Spec.map (CommRingCat.ofHom x))) := ⟨w⟩
  exact le_antisymm
    (AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le (pullback.snd f (Spec.map (CommRingCat.ofHom x))) n)
    (AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim (pullback.snd f (Spec.map (CommRingCat.ofHom x))) n)

theorem exists_fst_eq {k : Type u} [Field k] (x : S →+* k) (z : Z) (hz : RingHom.ker x = (f.base z).asIdeal) :
    ∃ w : ↥(pullback f (Spec.map (CommRingCat.ofHom x))), (pullback.fst f (Spec.map (CommRingCat.ofHom x))).base w = z := by
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := Spec.map (CommRingCat.ofHom x)) z
    (IsLocalRing.closedPoint k) (by rw [specMap_base_eq]; exact PrimeSpectrum.ext hz.symm)
  exact ⟨w, hw⟩

theorem main [IsProper f] [Smooth f]
    (hirr : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (g : ℕ) :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} := by
  let Zg : Set Z := {z | ∃ V : Z.Opens, z ∈ (V : Set Z) ∧ SmoothOfRelativeDimension g (V.ι ≫ f)}
  have hZg : IsOpen Zg := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨V, hzV, hV⟩
    exact ⟨V, fun z' hz' => ⟨V, hz', hV⟩, V.2, hzV⟩
  have key : {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} = f.base '' Zg := by
    ext s
    constructor
    · intro hs
      obtain ⟨k, _, _, x, hx⟩ := exists_geomPoint s
      haveI := hirr k x
      obtain ⟨w⟩ := (inferInstance : Nonempty ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
      let z := (pullback.fst f (Spec.map (CommRingCat.ofHom x))).base w
      have hfz : f.base z = s := by
        have hc := congrArg (fun φ => φ.base w) (pullback.condition (f := f) (g := Spec.map (CommRingCat.ofHom x)))
        simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hc
        show f.base ((pullback.fst f (Spec.map (CommRingCat.ofHom x))).base w) = s
        rw [hc, specMap_base_eq]
        exact PrimeSpectrum.ext hx
      obtain ⟨n, V, hzV, hV⟩ := exists_smoothOfRelativeDimension_nhd f z
      have hdim := topologicalKrullDim_pullback_eq f x n V w hzV
      have hg' := hs k x hx
      rw [hdim] at hg'
      have hng : n = g := by exact_mod_cast hg'
      subst hng
      exact ⟨z, ⟨V, hzV, hV⟩, hfz⟩
    · rintro ⟨z, ⟨V, hzV, hV⟩, rfl⟩ k _ _ x hx
      haveI := hirr k x
      obtain ⟨w, hw⟩ := exists_fst_eq f x z hx
      exact topologicalKrullDim_pullback_eq f x g V w (by rw [hw]; exact hzV)
  rw [key]
  exact f.isOpenMap _ hZg

end FibreDimensionLocusOpen

theorem solution
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f]
    (hirr : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (g : ℕ) :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} :=
  FibreDimensionLocusOpen.main f hirr g
end S_AlgebraicGeometry_isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~smoothOfRelativeDimension_of_irreducibleSpace"

universe u

theorem AlgebraicGeometry.isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S)) [IsProper f] [Smooth f]
    (hirr : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
    (g : ℕ) :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal → topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace H2a

theorem smooth_pullback_snd_of_range_subset {Z Y T : Scheme.{u}} (f : Z ⟶ Y) (V : Y.Opens) [Smooth (f ∣_ V)]
    (t : T ⟶ Y) (ht : Set.range t.base ⊆ (V : Set ↥Y)) : Smooth (pullback.snd f t) := by
  have hrange : Set.range t.base ⊆ Set.range V.ι.base := by rwa [Scheme.Opens.range_ι]
  let y := IsOpenImmersion.lift V.ι t hrange
  have hy : y ≫ V.ι = t := IsOpenImmersion.lift_fac _ _ _
  have houter : IsPullback (pullback.fst f t) (pullback.snd f t) f (y ≫ V.ι) := by
    rw [hy]; exact IsPullback.of_hasPullback _ _
  have hl : Set.range (pullback.fst f t).base ⊆ Set.range (f ⁻¹ᵁ V).ι.base := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hc := congrArg (fun φ => φ.base q) (pullback.condition (f := f) (g := t))
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hc
    change f.base ((pullback.fst f t).base q) ∈ V
    rw [hc]
    exact ht ⟨_, rfl⟩
  let s := IsOpenImmersion.lift (f ⁻¹ᵁ V).ι (pullback.fst f t) hl
  have hs : s ≫ (f ⁻¹ᵁ V).ι = pullback.fst f t := IsOpenImmersion.lift_fac _ _ _
  have hsq : IsPullback s (pullback.snd f t) (f ∣_ V) y := by
    refine IsPullback.of_right (by rw [hs]; exact houter) ?_ (isPullback_morphismRestrict f V).flip
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc, hs, hy, pullback.condition]
  exact MorphismProperty.of_isPullback (P := @Smooth) hsq inferInstance

section Transfer

variable {S S' k : Type u} [CommRing S] [CommRing S'] [CommRing k] {Z : Scheme.{u}}
  (f : Z ⟶ Spec (CommRingCat.of S)) (φ : S →+* S') (x' : S' →+* k)

noncomputable def fibreIso :
    pullback f (Spec.map (CommRingCat.ofHom (x'.comp φ))) ≅
      pullback (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (Spec.map (CommRingCat.ofHom x')) :=
  pullback.congrHom rfl (by rw [CommRingCat.ofHom_comp, Spec.map_comp]) ≪≫
    (pullbackLeftPullbackSndIso f (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom x'))).symm

private theorem _root_.SchemeGeometricProperties.irreducibleSpace_iff :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (x'.comp φ)))) ↔
      IrreducibleSpace ↥(pullback (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (Spec.map (CommRingCat.ofHom x'))) :=
  (Scheme.homeoOfIso (fibreIso f φ x')).irreducibleSpace_iff

p2m_export "SchemeGeometricProperties" "irreducibleSpace_iff"
private theorem _root_.SchemeGeometricProperties.topologicalKrullDim_eq :
    topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom (x'.comp φ)))) =
      topologicalKrullDim ↥(pullback (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (Spec.map (CommRingCat.ofHom x'))) :=
  IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (fibreIso f φ x')).isHomeomorph

p2m_export "SchemeGeometricProperties" "topologicalKrullDim_eq"
end Transfer

variable {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))

theorem ker_comp_eq {S' k : Type u} [CommRing S'] [Field k] (φ : S →+* S') (x' : S' →+* k) :
    RingHom.ker (x'.comp φ) = ((Spec.map (CommRingCat.ofHom φ)).base ⟨RingHom.ker x', RingHom.ker_isPrime x'⟩).asIdeal := by
  rw [Spec.map_apply]
  show RingHom.ker (x'.comp φ) = (PrimeSpectrum.comap φ ⟨RingHom.ker x', RingHom.ker_isPrime x'⟩).asIdeal
  rw [PrimeSpectrum.comap_asIdeal, RingHom.comap_ker]

theorem exists_lift_away (r : S) {k : Type u} [Field k] (x : S →+* k) (hx : r ∉ RingHom.ker x) :
    ∃ x' : Localization.Away r →+* k, x'.comp (algebraMap S (Localization.Away r)) = x := by
  have hu : IsUnit (x r) := by
    rw [RingHom.mem_ker] at hx
    exact isUnit_iff_ne_zero.mpr hx
  exact ⟨IsLocalization.Away.lift r hu, IsLocalization.Away.lift_comp r hu⟩

def P (g : ℕ) (s : ↥(Spec (CommRingCat.of S))) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k), RingHom.ker x = s.asIdeal →
    Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
    topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g

theorem main [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ) :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | P f g s} ∧
    ∀ V : (Spec (CommRingCat.of S)).Opens, (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | P f g s} → Smooth (f ∣_ V) := by

  obtain ⟨hU₁open, hU₁smooth⟩ :=
    AlgebraicGeometry.isOpen_setOf_forall_smooth_pullback_snd_of_universallyClosed_of_flat f
  let U₁ : (Spec (CommRingCat.of S)).Opens := ⟨_, hU₁open⟩
  have hPU₁ : {s : ↥(Spec (CommRingCat.of S)) | P f g s} ⊆ (U₁ : Set _) :=
    fun s hs k _ _ x hx => (hs k x hx).1
  refine ⟨?_, fun V hV => hU₁smooth V (hV.trans hPU₁)⟩
  haveI : Smooth (f ∣_ U₁) := hU₁smooth U₁ le_rfl
  rw [isOpen_iff_forall_mem_open]
  intro s hs

  obtain ⟨_, ⟨r, rfl⟩, hsr, hrU₁⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (hPU₁ hs) U₁.2
  let S₁ := Localization.Away r
  let loc₁ : Spec (CommRingCat.of S₁) ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom (algebraMap S S₁))
  have hrange₁ : Set.range loc₁.base = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum S)) := by
    show Set.range (PrimeSpectrum.comap (algebraMap S S₁)) = _
    exact PrimeSpectrum.localization_away_comap_range S₁ r
  let f₁ := pullback.snd f loc₁
  haveI : Smooth f₁ := smooth_pullback_snd_of_range_subset f U₁ loc₁ (hrange₁ ▸ hrU₁)

  have hU₂open := AlgebraicGeometry.isOpen_setOf_forall_irreducibleSpace_pullback_of_isProper_of_smooth f₁

  let U₂ : Set ↥(Spec (CommRingCat.of S)) := loc₁.base ''
    {s₁ | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S₁ →+* k), RingHom.ker x = s₁.asIdeal →
      IrreducibleSpace ↥(pullback f₁ (Spec.map (CommRingCat.ofHom x)))}
  have hU₂open' : IsOpen U₂ := loc₁.isOpenEmbedding.isOpenMap _ hU₂open
  have hsU₂ : s ∈ U₂ := by
    obtain ⟨s₁, hs₁⟩ : s ∈ Set.range loc₁.base := by rw [hrange₁]; exact hsr
    refine ⟨s₁, fun k _ _ x' hx' => ?_, hs₁⟩
    have hker : RingHom.ker (x'.comp (algebraMap S S₁)) = s.asIdeal := by
      rw [ker_comp_eq, ← hs₁]; congr 2; exact PrimeSpectrum.ext hx'
    exact (irreducibleSpace_iff f (algebraMap S S₁) x').mp (hs k _ hker).2.1

  have hU₂irr : ∀ t ∈ U₂, ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k), RingHom.ker x = t.asIdeal →
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) := by
    rintro t ⟨t₁, ht₁, rfl⟩ k _ _ x hx
    have hr : r ∉ RingHom.ker x := by
      rw [hx]; show loc₁.base t₁ ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum S))
      rw [← hrange₁]; exact ⟨t₁, rfl⟩
    obtain ⟨x', rfl⟩ := exists_lift_away r x hr
    have ht₁' : (⟨RingHom.ker x', RingHom.ker_isPrime x'⟩ : PrimeSpectrum S₁) = t₁ := by
      apply PrimeSpectrum.localization_comap_injective (S := S₁) (Submonoid.powers r)
      apply PrimeSpectrum.ext
      have := ker_comp_eq (algebraMap S S₁) x'
      rw [hx, Spec.map_apply] at this
      exact this.symm
    exact (irreducibleSpace_iff f (algebraMap S S₁) x').mpr (ht₁ k x' (by rw [← ht₁']))

  obtain ⟨_, ⟨r₂, rfl⟩, hsr₂, hr₂U₂⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hsU₂ hU₂open'
  let S₂ := Localization.Away r₂
  let loc₂ : Spec (CommRingCat.of S₂) ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom (algebraMap S S₂))
  have hrange₂ : Set.range loc₂.base = (PrimeSpectrum.basicOpen r₂ : Set (PrimeSpectrum S)) := by
    show Set.range (PrimeSpectrum.comap (algebraMap S S₂)) = _
    exact PrimeSpectrum.localization_away_comap_range S₂ r₂
  have hU₂U₁ : U₂ ⊆ (U₁ : Set _) := by
    rintro _ ⟨t₁, -, rfl⟩; apply hrU₁; beta_reduce; rw [← hrange₁]; exact ⟨t₁, rfl⟩
  let f₂ := pullback.snd f loc₂
  haveI : Smooth f₂ := smooth_pullback_snd_of_range_subset f U₁ loc₂ (hrange₂ ▸ (hr₂U₂.trans hU₂U₁))
  have hirr₂ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S₂ →+* k),
      IrreducibleSpace ↥(pullback f₂ (Spec.map (CommRingCat.ofHom x))) := by
    intro k _ _ x'
    refine (irreducibleSpace_iff f (algebraMap S S₂) x').mp (hU₂irr _ ?_ k _ (ker_comp_eq (algebraMap S S₂) x'))
    apply hr₂U₂; beta_reduce; rw [← hrange₂]; exact ⟨_, rfl⟩

  have hU₃open := AlgebraicGeometry.isOpen_setOf_forall_topologicalKrullDim_pullback_eq_of_isProper_of_smooth f₂ hirr₂ g
  let U₃ : Set ↥(Spec (CommRingCat.of S)) := loc₂.base ''
    {s₂ | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S₂ →+* k), RingHom.ker x = s₂.asIdeal →
      topologicalKrullDim ↥(pullback f₂ (Spec.map (CommRingCat.ofHom x))) = g}
  refine ⟨U₃, ?_, loc₂.isOpenEmbedding.isOpenMap _ hU₃open, ?_⟩
  ·
    rintro t ⟨t₂, ht₂, rfl⟩ k _ _ x hx
    have htU₂ : loc₂.base t₂ ∈ U₂ := by apply hr₂U₂; beta_reduce; rw [← hrange₂]; exact ⟨t₂, rfl⟩
    refine ⟨(hU₂U₁ htU₂) k x hx, hU₂irr _ htU₂ k x hx, ?_⟩
    have hr : r₂ ∉ RingHom.ker x := by
      rw [hx]; show loc₂.base t₂ ∈ (PrimeSpectrum.basicOpen r₂ : Set (PrimeSpectrum S))
      rw [← hrange₂]; exact ⟨t₂, rfl⟩
    obtain ⟨x', rfl⟩ := exists_lift_away r₂ x hr
    have ht₂' : (⟨RingHom.ker x', RingHom.ker_isPrime x'⟩ : PrimeSpectrum S₂) = t₂ := by
      apply PrimeSpectrum.localization_comap_injective (S := S₂) (Submonoid.powers r₂)
      apply PrimeSpectrum.ext
      have := ker_comp_eq (algebraMap S S₂) x'
      rw [hx, Spec.map_apply] at this
      exact this.symm
    rw [topologicalKrullDim_eq f (algebraMap S S₂) x']
    exact ht₂ k x' (by rw [← ht₂'])
  ·
    obtain ⟨s₂, hs₂⟩ : s ∈ Set.range loc₂.base := by rw [hrange₂]; exact hsr₂
    refine ⟨s₂, fun k _ _ x' hx' => ?_, hs₂⟩
    have hker : RingHom.ker (x'.comp (algebraMap S S₂)) = s.asIdeal := by
      rw [ker_comp_eq, ← hs₂]; congr 2; exact PrimeSpectrum.ext hx'
    rw [← topologicalKrullDim_eq f (algebraMap S S₂) x']
    exact (hs k _ hker).2.2

end H2a

theorem solution
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ) :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} ∧
    ∀ V : (Spec (CommRingCat.of S)).Opens,
      (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} →
      Smooth (f ∣_ V) :=
  H2a.main f g
end S_AlgebraicGeometry_isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat
    {S : Type u} [CommRing S] {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ) :
    IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} ∧
    ∀ V : (Spec (CommRingCat.of S)).Opens,
      (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : S →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} →
      Smooth (f ∣_ V) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat.solution
end
