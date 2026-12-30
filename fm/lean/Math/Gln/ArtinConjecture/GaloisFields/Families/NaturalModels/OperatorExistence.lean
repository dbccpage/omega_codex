import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.UniformiserOperator
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem twistedWeightOperatorsExist_holds : TwistedWeightOperatorsExist := by
  unfold TwistedWeightOperatorsExist
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ _ _ _ _ I _ _ _ W ε εA cc U Uw hD πU hπ R _ _ φR _
  obtain ⟨-, -, -, -, hεA, hs⟩ := hD
  choose ψT hT using fun (w : PlaceOutsideLevel D 0) (i : Fin D.N) => exT W χ ε εA cc hεA hs φR w i
  choose ψU hU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => exU W χ ε εA cc hεA hs φR w.1 (πU w) (hπ w)
  exact ⟨ψT, ψU, hT, hU⟩

end ArtinGaloisProofs.WeightModuleCoefficientChange
