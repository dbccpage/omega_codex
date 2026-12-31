import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Descent
set_option autoImplicit false
open scoped TensorProduct
namespace ArtinGaloisProofs.f6_63desc
open Algebra

attribute [local instance] FormallyEtale.of_formallyUnramified_of_field in
lemma isEtaleAt_of_flat_unramified {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (q : Ideal S) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime q)] [FormallyUnramified R (Localization.AtPrime q)] :
    Algebra.IsEtaleAt R q := by
  let p : Ideal R := q.under R
  let Rp := Localization.AtPrime p
  let Sp := Localization (algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom (M := algebraMapSubmonoid S p.primeCompl)
        (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩
      simpa using! IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap _ _ x,
        by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (algebraMapSubmonoid S p.primeCompl) _
    (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : FinitePresentation Rp Sp := by
    have : Algebra.IsPushout R Rp S Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  have : Module.Flat Rp Sq := (Module.flat_iff_of_isLocalization Rp p.primeCompl Sq).mpr inferInstance
  have : FormallyUnramified Rp Sq := FormallyUnramified.localization_base p.primeCompl
  have : EssFiniteType R Sq := EssFiniteType.comp R S Sq
  have : EssFiniteType Rp Sq := EssFiniteType.of_comp R Rp Sq
  have : FormallySmooth (IsLocalRing.ResidueField Rp) (IsLocalRing.ResidueField Rp ⊗[Rp] Sq) :=
    inferInstance
  have := FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (algebraMapSubmonoid _ q.primeCompl)
  have : FormallySmooth R Sq := .comp R Rp Sq
  exact FormallyEtale.of_formallyUnramified_and_formallySmooth

lemma formallyUnramified_descent {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Module.FaithfullyFlat S T]
    [FormallyEtale S T] [FormallyUnramified R T] : FormallyUnramified R S := by
  constructor
  have : Subsingleton (T ⊗[S] Ω[S⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality S T _

lemma flat_descent {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Module.FaithfullyFlat S T]
    [Module.Flat R T] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  change Function.Injective (f.baseChange S)
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective S T]
  have h2 : Function.Injective (f.baseChange T) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have : (f.baseChange S).lTensor T =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P).symm.toLinearMap.restrictScalars S ∘ₗ
        (f.baseChange T).restrictScalars S ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N).toLinearMap.restrictScalars S := by
    ext t s
    simp [LinearMap.baseChange_tmul]
  rw [this]
  simpa using h2
end ArtinGaloisProofs.f6_63desc
