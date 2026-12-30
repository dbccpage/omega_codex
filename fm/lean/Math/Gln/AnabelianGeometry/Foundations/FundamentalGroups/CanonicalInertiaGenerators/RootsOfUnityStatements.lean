import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def ResiduesCompatibleRoots : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l : ℕ) (ze : ℕ → HE.Cl K) (u : ValuationSubring (HE.Cl K)),
    l.Prime → GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze → ((l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) → twRoots (GenusZeroSpecialisation.ClosureResidueField u) l (fun m => GenusZeroSpecialisation.resOr u (ze m))

def NormPowerCompatibleRoots : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l : ℕ) (u : ValuationSubring (HE.Cl K)) (g : HE.GK K)
    (z : ℕ → GenusZeroSpecialisation.ClosureResidueField u), l.Prime → HE.FrobAt g u → ((l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) → twRoots (GenusZeroSpecialisation.ClosureResidueField u) l z →
    twRoots (GenusZeroSpecialisation.ClosureResidueField u) l (fun m => z m ^ GenusZeroNumberField.nrm u)

end G
end PadicSections
