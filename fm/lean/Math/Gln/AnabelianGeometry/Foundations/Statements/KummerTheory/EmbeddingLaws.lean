import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Determinant
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.DivisorExponents

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def EmL : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ E a Fd em, Eis p E → IsEmbeddingOverResidueMap p l E a 𝒪 r₀ Fd em → (∃ h : (𝒪.toSubring ⊓ Fd.toSubring : Subring (EllAdicAlgClosure l)) →+* RamifiedWittVector p E (kF (K := K) p),
    Function.Injective h ∧ ∀ x, h x = em x) ∧ (∀ c : kF (K := K) p, θ c ∈ Fd → em (θ c) = tc p E c) ∧ ∀ x ∈ 𝒪, x ∈ Fd → (IsUnit (em x) ↔ 𝒪.valuation x = 1) ∧
  ∀ n : ℕ, (p : RamifiedWittVector p E (kF (K := K) p)) ^ n ∣ em x ↔ x / (p : EllAdicAlgClosure l) ^ n ∈ 𝒪
def PowersTendToTeichmueller : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ E (a κ k₀ j : ℕ), Eis p E → 1 ≤ a → ∃ k, k₀ ≤ k ∧ ∀ (u : RamifiedWittVector p E (kF (K := K) p)) (c : kF (K := K) p), c ^ (p ^ a - 1) = 1 →
  pw p E _ ∣ u - tc p E c → pw p E _ ^ κ ∣ u ^ k - tc p E (c ^ j)
def DK : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (X Y : Cv K) a C s (V : Fin s → (X.G →* G2 l)) (ρ : Fin s → (Y.G →* G2 l)) τX τY E a₁ Fd em dX gX dY gY
  (uX : _ → Fin s → RamifiedWittVector p E (kF (K := K) p)) (uY : _ → Fin s → RamifiedWittVector p E (kF (K := K) p)), X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X Y C → Eis p E → IsEmbeddingOverResidueMap p l E a₁ 𝒪 r₀ Fd em →
  IsOpenKernelTowerCharacter p l 𝒪 θ X Fd V τX → IsOpenKernelTowerCharacter p l 𝒪 θ Y Fd ρ τY → (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → τX g = τY g' ∧ ∀ i, V i g = ρ i g') →
  (od p l 𝒪 X fun i => tr l (V i)).S.Finite → (od p l 𝒪 Y fun i => tr l (ρ i)).S.Finite → AreDegreesAndFrobeniusElements p (od p l 𝒪 X fun i => tr l (V i)) a dX gX →
  AreDegreesAndFrobeniusElements p (od p l 𝒪 Y fun i => tr l (ρ i)) a dY gY → (∀ v i, IsUnit (uX v i) ∧ uX v i ^ 2 - em (tr l (V i) (gX v).1) * uX v i + em (dt l (V i) (gX v).1) = 0) →
  (∀ v i, IsUnit (uY v i) ∧ uY v i ^ 2 - em (tr l (ρ i) (gY v).1) * uY v i + em (dt l (ρ i) (gY v).1) = 0) → ∃ k₀ : ℕ, ∀ k : Fin s → ℕ, (∀ i, k₀ ≤ k i) → ∃ D,
    EulerProductSeries dX (fun v => tc p E (τX (gX v) : kF (K := K) p) * ∏ i, uX v i ^ k i) = EulerProductSeries dY (fun v => tc p E (τY (gY v) : kF (K := K) p) * ∏ i, uY v i ^ k i) * D ∧
    Rst (pw p E _) D ∧ Rst (pw p E _) (EulerProductSeries dY fun v => tc p E (τY (gY v) : kF (K := K) p) * ∏ i, uY v i ^ k i) ∧ ∀ (Z : Cv K) i, Z.IsAdmissibleCurve p a → X.F ≤ Z.F →
      (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → (∀ g : X.G, g.1 ∈ Z.G → τX g = 1) → (∀ Λ, IsTwistedLSeries p l θ Z a (fun i => tr l (V i)) (fun i => dt l (V i)) 1 k Λ → HasScaledIntegralCoefficients p l 𝒪 a i Λ) →
      ∀ n, ((p : RamifiedWittVector p E (kF (K := K) p)) ^ a) ^ (n - i) ∣ PowerSeries.coeff n D
def Lki : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (X : Cv K) a s (V : Fin s → (X.G →* G2 l)) τ (Z : Cv K) τ' k Λ, IsOpenKernelTowerCharacter p l 𝒪 θ X ⊤ V τ → Z.IsAdmissibleCurve p a → X.F ≤ Z.F →
  (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → IsTwistedLSeries p l θ Z a (fun i => tr l (V i)) (fun i => dt l (V i)) τ' k Λ → ∀ n, PowerSeries.coeff n Λ ∈ 𝒪
def EmbeddingLawsReduction : Prop := W1 → EmL → CorrespondenceLSeriesComparison → OrdinaryEulerProductStatement → DK

end AffineCurveCorrespondences
end G
end PadicSections
