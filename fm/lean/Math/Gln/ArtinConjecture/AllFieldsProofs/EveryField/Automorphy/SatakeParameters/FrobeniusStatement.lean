import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def S5Frob : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : DworkFamily.St.Fld) [NumberField K] (m : ℕ) (r : DworkFamily.St.Rep p m)
  (P P' : Ideal DworkFamily.St.Zb) (g g' : DworkFamily.St.AbsGaloisRat), P.IsMaximal → P'.IsMaximal → DworkFamily.St.IsRep K r → P.under (𝓞 K) = P'.under (𝓞 K) →
  RegularReciprocity.St.UnrAt K P r → RegularReciprocity.St.UnrAt K P' r → DworkFamily.St.IsFrob K P g → DworkFamily.St.IsFrob K P' g' →
  (r g⁻¹).val.charpoly = (r g'⁻¹).val.charpoly

end ArtinAllFieldsProofs.EfAuto
