import Gln.GaussianModel.Cohomology.Rank.Defs
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension

noncomputable section
namespace GaussianCohomology
open RamanujanBound GaussianFoundations GaussianFoundations.Laurent

variable (k R : Type) [Field k] [OpField R] [Algebra k R]

def copyAlg (e : Site ↪ Site) : R →ₐ[k] R := ⟨copyAlong e, copyAlong_algebraMap⟩

@[simps] def Pairing.copies (e e' : Site ↪ Site) (h : Disjoint (Set.range e) (.range e')) : Pairing k R R R :=
  ⟨copyAlg k R e, copyAlg k R e', fun x y => ((lies_copyAlong e x).apart (lies_copyAlong e' y) h).commute⟩

theorem disjoint_even_odd : Disjoint (Set.range TestsBoundedBy.even) (.range TestsBoundedBy.odd) :=
  Set.disjoint_range_iff.2 fun _ _ => by simp [TestsBoundedBy.even, TestsBoundedBy.odd]

def Pairing.sites : Pairing k R R R := .copies k R _ _ disjoint_even_odd

end GaussianCohomology
