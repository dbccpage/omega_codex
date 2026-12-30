import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.LocalDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.SumOverPlaces

namespace PadicSections.G.SumFormula₂

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory

theorem sum_clause (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (hB : IsFunctionFieldCharPrimeToEll l p ka K) (H : Subgroup (GK K)) (hO : IsOpenGaloisSubgroup₂ H) (s : ClosureValuationSubring K) (hs : s ≠ ⊤) :
    ∀ H' ≤ H, IsOpenGaloisSubgroup₂ H' → ∑ᶠ (o : PlaceOrbitQuotient H') (_ : ∃ g ∈ H, act g s = o.out),
      ee H' o.out * dg p H' o.out = H'.relIndex H * (ee H s * dg p H s) := by
  intro H' hle hO'
  have : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨_, _⟩ := PadicSections.G.InertiaSubgroupAtPlace.charP_cl hB
  have := hB.2.2.1
  refine PadicSections.G.SumOfLocalTerms.sum_of_loc H H' hle hO' s hs fun t ht => ?_
  have := PadicSections.G.finite_residueField_below hB.2.2.2.2 t ht
  exact PadicSections.G.LocalDegreeFormula.loc H H' hO hO' hle t

end PadicSections.G.SumFormula₂
