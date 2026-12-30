import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.KummerCover

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

open B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

def DEo : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (X : Cv K) a s (V : Fin s → (X.G →* G2 l)) τ dg g (u : (od p l 𝒪 X fun i => tr l (V i)).I → Fin s → EllAdicAlgClosure l), X.IsAdmissibleCurve p a →
  IsOpenKernelTowerCharacter p l 𝒪 θ X ⊤ V τ → (od p l 𝒪 X fun i => tr l (V i)).S.Finite → AreDegreesAndFrobeniusElements p (od p l 𝒪 X fun i => tr l (V i)) a dg g →
  (∀ i w h n, Gd X.F X.S w → h ∈ X.G → HE.Fr p h w n → IsAlgebraic ℚ (tr l (V i) h)) →
  (∀ v i, 𝒪.valuation (u v i) = 1 ∧ u v i ^ 2 - tr l (V i) (g v).1 * u v i + dt l (V i) (g v).1 = 0) → ∃ k₀ : ℕ, ∀ k Λ, (∀ i, k₀ ≤ k i) →
    IsTwistedLSeries p l θ X a (fun i => tr l (V i)) (fun i => dt l (V i)) τ k Λ → ∃ R : PowerSeries (EllAdicAlgClosure l), (∀ n, PowerSeries.coeff n R / ((p : EllAdicAlgClosure l) ^ a) ^ n ∈ 𝒪) ∧
      Λ = EulerProductSeries dg (fun v => θ (τ (g v) : kF (K := K) p) * ∏ i, u v i ^ k i) * R
def UnB : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ _ => ∀ (X : Cv K) a V, X.IsAdmissibleCurve p a → IsIrreducibleOnOpenSubgroups p l X V → ∃ m e : ℕ, ¬ p ∣ m ∧ ∀ w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n →
  IsAlgebraic ℚ (tr l V g) ∧ ∀ u : EllAdicAlgClosure l, 𝒪.valuation u = 1 → u ^ 2 - tr l V g * u + dt l V g = 0 → (u ^ (m * p ^ e) - 1) / (p : EllAdicAlgClosure l) ∈ 𝒪
def UnitRootFactorReduction : Prop := Cov3 → AbN → EisensteinEmbeddingExists → EmL → W4 → UnB
def UnitRootFactorMainReduction : Prop := HighFamilyPullbackProperties → TripodSystemKummerElement → IrX → IntX → KbX → UnB → DEo → EisensteinEmbeddingExists → EmL → CorrespondenceLSeriesComparison → FzN → EulerProductBoundPassesToLimit → TripodSmallImage

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
