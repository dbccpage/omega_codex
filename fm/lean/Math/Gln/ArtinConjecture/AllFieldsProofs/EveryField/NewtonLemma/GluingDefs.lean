import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def aIdeal {E : PField p} (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) : Ideal B :=
  Ideal.span {b | ∃ a : IntegerSubring₂ E, ¬ IsUnit a ∧ b = algebraMap (IntegerSubring₂ E) B a * e PowerSeries.X}
def rB {E : PField p} (B : Dom E) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (g : 𝔾 p) : Mat n B := (r g).map (algebraMap (IntegerSubring₂ E) B)

end ArtinAllFieldsProofs.NewtonLifting
