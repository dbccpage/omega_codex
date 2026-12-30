import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.FinitenessAndEtale
import Gln.ArtinConjecture.GaloisFields.Algebra.EtaleAlgebras.FlatUnramifiedDescent
set_option autoImplicit false
open scoped TensorProduct
namespace ArtinGaloisProofs.f6_63desc
open Algebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem desc_main (A A' X : Type) [CommRing A] [CommRing A'] [CommRing X] [IsNoetherianRing A]
    [Algebra A A'] [Algebra.Etale A A'] [Algebra A X] [Module.Finite A X]
    (𝔮 : Ideal (A' ⊗[A] X)) [𝔮.IsPrime] (h : A' ⊗[A] X) (h𝔮 : h ∉ 𝔮)
    (hE : Algebra.Etale A' (Localization.Away h)) :
    ∃ g : X, g ∉ 𝔮.comap (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := X)).toRingHom ∧
      Algebra.Etale A (Localization.Away g) := by
  have : FinitePresentation A X := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let p : Ideal X := 𝔮.comap (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := X)).toRingHom
  have hp : p = 𝔮.comap (algebraMap X (A' ⊗[A] X)) := rfl
  have : p.IsPrime := Ideal.comap_isPrime _ _
  let Bh := Localization.Away h
  let Q : Ideal Bh := 𝔮.map (algebraMap _ Bh)
  have hdis : Disjoint (Submonoid.powers h : Set (A' ⊗[A] X)) 𝔮 := by
    rwa [Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical ‹_›)]
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) Bh 𝔮 ‹_› hdis
  have hQ : Q.comap (algebraMap _ Bh) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) Bh ‹_› hdis
  have : Q.LiesOver p := by
    constructor
    rw [Ideal.under, hp, ← hQ, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  let T := Localization.AtPrime Q
  let S := Localization.AtPrime p
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have : Algebra.Etale X (A' ⊗[A] X) := by
    let e : X ⊗[A] A' ≃ₐ[X] A' ⊗[A] X :=
      { Algebra.TensorProduct.comm A X A' with commutes' := fun x => rfl }
    exact Algebra.Etale.of_equiv e
  have : IsScalarTower X S T := inferInstance
  have : IsScalarTower A S T := inferInstance
  have : FormallyEtale X T := inferInstance
  have : FormallyEtale S T := FormallyEtale.localization_base p.primeCompl
  have : Module.Flat X T := inferInstance
  have : Module.Flat S T := (Module.flat_iff_of_isLocalization S p.primeCompl T).mpr inferInstance
  have : Module.FaithfullyFlat S T := .of_flat_of_isLocalHom
  have : FormallyEtale A' T := inferInstance
  have : FormallyEtale A T := FormallyEtale.comp A A' T
  have : Module.Flat A' T := inferInstance
  have : Module.Flat A T := .trans A A' T
  have : FormallyUnramified A S := formallyUnramified_descent (T := T)
  have : Module.Flat A S := flat_descent (T := T)
  have : IsEtaleAt A p := isEtaleAt_of_flat_unramified p
  exact exists_etale_of_isEtaleAt p
end ArtinGaloisProofs.f6_63desc

theorem ArtinGalois.Fam.etaleDescentAlongEtale_holds : ArtinGalois.Fam.EtaleDescentAlongEtale := by
  unfold ArtinGalois.Fam.EtaleDescentAlongEtale
  intro A A' X _ _ _ _ _ _ _ _ 𝔮 _ hh
  obtain ⟨h, h𝔮, hE⟩ := hh
  exact ArtinGaloisProofs.f6_63desc.desc_main A A' X 𝔮 h h𝔮 hE
