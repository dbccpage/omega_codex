import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.Ranks
set_option autoImplicit false
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open ArtinGaloisProofs.HomComplexMatrixModel ArtinGaloisProofs.NaturalModelCochainIso

theorem ArtinGalois.Fam.fMNatH_holds : ArtinGalois.Fam.NaturalModelSingleGroup := by
  unfold ArtinGalois.Fam.NaturalModelSingleGroup
  intro Γ _ Fr nn hcd A _ _ d ρA
  have hex := exists_differential_inner_inverse Fr nn hcd
  refine ⟨rk Fr nn hex ρA, dZ Fr nn hex ρA, modelDifferential_mul_eq_zero Fr nn hex ρA, ⟨nn, fun i hi => rk_gt Fr nn hex ρA hi⟩,
    fun R _ φ => ?_⟩
  let e := ((HomotopyEquiv.ofIso (isoBar (ArtinGalois.Fam.matRep ρA φ))).trans
      (homComplexHomotopyEquiv (ArtinGalois.Fam.matRep ρA φ) (ProjectiveResolution.homotopyEquiv (resT Fr nn hex)
        (Rep.barResolution ℤ Γ)))).trans (HomotopyEquiv.ofIso (truncatedCochainsIsoMatrixComplex Fr nn hex ρA φ))
  exact ⟨e.hom, fun i => (e.toHomologyIso i).toLinearEquiv.bijective⟩
