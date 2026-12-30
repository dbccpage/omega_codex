import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

open RationalSubfieldSection

def R1t : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b : ℕ) (y : HE.Cl K), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → l ^ b ∣ p ^ a - 1 →
  ∃ D : FourCuspKummerTowerData l Y, IsFourCuspKummerTower l Y y (l ^ b) D

end AffineCurveCorrespondences
end G
end PadicSections
