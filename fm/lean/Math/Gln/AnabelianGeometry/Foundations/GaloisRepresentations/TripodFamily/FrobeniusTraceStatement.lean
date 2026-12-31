import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

open RationalSubfieldSection

def FrobeniusTraceEqNegCharSum : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b x₁ x₂ : ℕ) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l),
  Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → Function.Injective θ → l ^ b ∣ p ^ a - 1 → ¬ l ^ b ∣ x₁ → ¬ l ^ b ∣ x₂ →
  ∀ (D : FourCuspKummerTowerData l Y) (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)), IsFourCuspKummerTower l Y y (l ^ b) D →
    R1H p l Y θ x₁ x₂ D ρ → (∀ w, Gd Y.F Y.S w → FourCuspLineGoodReduction l D w) → RankTwoUnramifiedOffCusps l Y ρ ∧ RankTwoFrobeniusTrace p l Y y θ (l ^ b) x₁ x₂ ρ

end AffineCurveCorrespondences
end G
end PadicSections
