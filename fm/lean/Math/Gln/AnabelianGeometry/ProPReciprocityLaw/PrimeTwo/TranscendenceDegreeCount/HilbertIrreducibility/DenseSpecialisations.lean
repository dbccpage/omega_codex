import Gln.AnabelianGeometry.HilbertianFields.MainTheorems
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.PadicApproximation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count

theorem Hilbert.hilbertIrreducibility : HilbertIrreducibility := fun n I _ P g hg h => by
  simpa using HilbertianTheorems.hilbert_irreducibility_finitely_generated.1 ℚ n (Set.finite_range P).toFinset g hg
    (by simpa using fun i => And.intro (h i) (h i).separable)

theorem hilbertApproximates {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : HilbertApproximates ι :=
  Hilbert.hilbertIrreducibility.approximates ι

end MainClauses.AnabelianReciprocity.ProP.Two.Count
