import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.GaussField.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.GaussField.RelativelyAlgebraicallyClosed

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

theorem gauss_exists (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (d : ℕ) : Nonempty (GaussField K d) :=
  gauss_exists_of K d

theorem gaussField_mem_fieldRange_of_isAlgebraic (p : ℕ) [Fact p.Prime] {d : ℕ} (P : GaussField (completedMaxUnramified p) d) (x : P.H)
    (hx : IsAlgebraic P.iK.fieldRange x) : x ∈ P.iK.fieldRange :=
  mem_fieldRange_completedMaxUnramified_of_isAlgebraic P x hx

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
