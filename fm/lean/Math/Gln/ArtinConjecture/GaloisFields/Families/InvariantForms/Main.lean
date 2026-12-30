import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.InvariantPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SimpleUnobstructed
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GoodPointsCuspidal
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.invariantForms_simple_good_holds : ArtinGalois.Fam.SimplePointsOfStrongMultiplicityOne := fun _ _ hL _ _ _ _ C hC =>
  ⟨fun n _ _ f hμ hF hS hE =>
    ⟨ArtinGaloisProofs.f7_71.simple_form C n f hC hμ hF hS hE,
      fun hG hI => ArtinGaloisProofs.f7_71.unobstructed_of_invariant_form C n f hC hL hG hμ hF hS hE hI⟩,
    fun _ _ _ hn hlev hμ hE hg => ArtinGaloisProofs.f7_71.good_form C hC hn hlev hμ hE hg⟩
