import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.EventuallyVersal
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n j : ℕ} {y : Arc p n} {A : D.Cls}

theorem eventually_versal (hN : ¬ p ∣ n + 1) (S₀ : A.Level) (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) : ∀ᶠ S in far A, Versal S y :=
  ArtinAllFieldsProofs.EventuallyVersal.eventually_versal' hN S₀ hj hy

end ArtinAllFields.EF.EveryFieldAutomorphy
