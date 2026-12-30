import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def BrK : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (L : Type) [Field L] [Algebra (kF (K := K) p) L]
    [Algebra L (HE.Cl K)] (S : Set (HPlace (kF (K := K) p) L))
    (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)), GeometricFunctionFieldClauses p l X L S rs →
  ∀ (g : X.G) (d : ℕ), 1 ≤ d → (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ d) →
  ∃ s : ConstantPreservingAut₃ (kF (K := K) p) L, (∀ x : L, algebraMap L (HE.Cl K) (s.σ x) = g.1 (algebraMap L (HE.Cl K) x)) ∧
    (∃ g₀ : ℕ, WeilBoundSetting.Frob p (kF (K := K) p) L g₀ d s) ∧
    ∀ V : HPlace (kF (K := K) p) L, HPlace.push s V = V ↔ CurveTraceFormula.phFix (rs g) V

end AffineCurveCorrespondences
end G
end PadicSections
