import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Generators.Construction
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Solvable.Basic
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev}

theorem ShaVanishes.solves (h : ShaVanishes S) (st : IsStable D.F S.set) : Solves D.k.toSubgroup S.set := SahCentralEmbeddingProblem.solves h st

theorem exists_gens {A : D.Cls} (lev : D.IsLevel A.set S) (h : S.L1) (M : Mark D S) : ShaVanishes S ∧ ∃ (x y : ℕ) (b : Fin x ⊕ Fin y → ℕ → GQ),
    Fintype.card M.U + Fintype.card M.V + Fintype.card M.Q ≤ y ∧ 1 + Fintype.card M.U + 2 * (Fintype.card M.V + Fintype.card M.Q) ≤ x + y ∧
    IsGens D.k S.set (fun i => ofSeq p (b i)) ∧ ∀ i, IsEig D.k i.isLeft (ofSeq p (b i)) ∧ ∀ᶠ m in NatHyperfilter, IsEig D.k i.isLeft (ofAbsGaloisRat p (b i m)) :=
  PlusMinusDualBases.exists_gens' lev h M

end ArtinAllFields.EF.MC.ParallelDensity
