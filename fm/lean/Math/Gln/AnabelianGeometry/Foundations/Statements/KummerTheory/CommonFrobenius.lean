import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Part01
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Part02
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev GeometricGaloisSubgroup₃ (X : Cv K) : Subgroup (HE.GK K) := X.G ⊓ fixingSubgroup (HE.GK K) (HE.kSet (K := K) p)
def HasFrobeniusDegree₃ (g : HE.GK K) (n : ℕ) : Prop := ∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n
def Kx (ζ : ℕ → HE.Cl K) (cy : HE.GK K → ℤ_[l]ˣ) (χ : HE.Cl K → HE.GK K → ℤ_[l]) : Prop := (∀ e, IsPrimitiveRoot (ζ e) (l ^ e) ∧ ζ (e + 1) ^ l = ζ e) ∧
  (∀ σ e, σ (ζ e) = ζ e ^ (cy σ : ℤ_[l]).appr e) ∧ ∀ f g, f ≠ 0 → HasFrobeniusDegree₃ p g 0 → g f = f → ∀ e φ, φ ^ l ^ e = f → g φ = ζ e ^ (χ f g).appr e * φ
def KummerCharacterDataExists₂ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => (∃ ζ cy χ, Kx (K := K) p l ζ cy χ) ∧ ∀ ζ cy χ, Kx (K := K) p l ζ cy χ →
  (∀ σ σ' : HE.GK K, (∀ c ∈ HE.kSet (K := K) p, σ c = σ' c) → cy σ = cy σ') ∧ (∀ σ n, HasFrobeniusDegree₃ p σ n → (cy σ : ℤ_[l]) = (p : ℤ_[l]) ^ n) ∧
  (∀ f, f ≠ 0 → ContinuousOn (χ f) {g | HasFrobeniusDegree₃ p g 0 ∧ g f = f}) ∧ (∀ f g, f ≠ 0 → HasFrobeniusDegree₃ p g 0 → g f = f → (f ∈ HE.kSet (K := K) p → χ f g = 0) ∧
    (∀ f', f' ≠ 0 → g f' = f' → χ (f * f') g = χ f g + χ f' g) ∧ (∀ g', HasFrobeniusDegree₃ p g' 0 → g' f = f → χ f (g * g') = χ f g + χ f g') ∧
    ∀ σ : HE.GK K, χ (σ f) (σ * g * σ⁻¹) = cy σ * χ f g) ∧
  (∀ (C : Subgroup (HE.GK K × HE.GK K)) f u, f ≠ 0 → u ≠ 0 → (∀ q ∈ C, HasFrobeniusDegree₃ p q.1 0 → HasFrobeniusDegree₃ p q.2 0 ∧ q.1 u = u ∧ q.2 f = f) →
    (∀ e n, KummerCharactersAgreeUpToPower p l C e f u n ↔ ∀ q ∈ C, HasFrobeniusDegree₃ p q.1 0 → (l : ℤ_[l]) ^ e ∣ χ f q.2 - n * χ u q.1) ∧ ∀ κ, KummerCharactersAgreeLAdicPower p l C f u κ ↔ ∀ q ∈ C, HasFrobeniusDegree₃ p q.1 0 → χ f q.2 = κ * χ u q.1) ∧
  ∀ X : Cv K, FiniteDimensional K X.F → ∀ u ∈ ConstantFieldCompositum₄ p X, u ≠ 0 → (∀ g ∈ GeometricGaloisSubgroup₃ p X, χ u g = 0) → u ∈ HE.kSet (K := K) p
def Tm : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ ζ cy χ, Kx (K := K) p l ζ cy χ → ∀ (X : Cv K) w t, FiniteDimensional K X.F → IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t →
  (∀ κ : ℤ_[l], ∃ i ∈ X.G, HE.InertAt i w ∧ χ t i = κ) ∧ ∀ i ∈ X.G, HE.InertAt i w → (χ t i = 0 → i ∈ GeometricProLKernelSet p l X) ∧
    ∀ u ∈ ConstantFieldCompositum₄ p X, ∀ n : ℤ, w.valuation u = w.valuation t ^ n → χ u i = n * χ t i
def LargeOrderRotations : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ _ Y C _ => ∀ f ∈ ConstantFieldCompositum₄ p Y, f ∉ HE.kSet (K := K) p → ∃ e₀ : ℕ, ∀ (e : ℕ) (w : HE.Cl K), w ^ l ^ (e₀ + e) = f →
  ∃ q ∈ C, ∃ η, HasFrobeniusDegree₃ p q.1 0 ∧ IsPrimitiveRoot η (l ^ e) ∧ q.2 w = η * w
def IsTripodRadical (y : HE.Cl K) (φ : HE.Cl K) : Prop := ∃ e : ℕ, φ ^ l ^ e = y ∨ φ ^ l ^ e = 1 - y
def TripodMagnusFiltration : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) a y, Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → ∃ D : ℕ → Subgroup (HE.GK K), D 0 = GeometricGaloisSubgroup₃ p Y ∧ Antitone D ∧
  (∀ m, ∀ σ ∈ Y.G, ∀ g ∈ D m, σ * g * σ⁻¹ ∈ D m) ∧ (∀ g, (∀ m, g ∈ D m) ↔ g ∈ GeometricProLKernelSet p l Y) ∧ (∀ m, ⁅D 0, D m⁆ ≤ D (m + 1)) ∧
  (∀ g ∈ D 0, (∀ φ, IsTripodRadical l y φ → g φ = φ) → g ∈ D 1) ∧ ∀ m, IsClosed (D m : Set (HE.GK K)) ∧ ∃ (N : ℕ) (e : HE.GK K → Fin N → ℤ_[l]), ContinuousOn e (D m) ∧
    ∀ g ∈ D m, (∀ h ∈ D m, e (g * h) = e g + e h) ∧ (e g = 0 ↔ g ∈ D (m + 1)) ∧ ∀ σ ∈ Y.G, ∀ n, HasFrobeniusDegree₃ p σ n → e (σ * g * σ⁻¹) = ((p : ℤ_[l]) ^ n) ^ (m + 1) • e g
def FrobeniusWeightsStatement : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) a (F : HE.GK K) (n m : ℕ) (e : HE.GK K → ℤ_[l]), X.IsAdmissibleCurve p a → F ∈ X.G → HasFrobeniusDegree₃ p F n → 1 ≤ n → 2 ≤ m →
  ContinuousOn e (GeometricGaloisSubgroup₃ p X) → (∀ g ∈ GeometricProLKernelSet p l X, e g = 0) → (∀ g ∈ GeometricGaloisSubgroup₃ p X, (∀ h ∈ GeometricGaloisSubgroup₃ p X, e (g * h) = e g + e h) ∧ e (F * g * F⁻¹) = ((p : ℤ_[l]) ^ n) ^ m * e g) →
  ∀ g ∈ GeometricGaloisSubgroup₃ p X, e g = 0
def Sk (C C₀ : Subgroup (HE.GK K × HE.GK K)) (y : HE.Cl K) : Prop := ∀ h h' h'', HasFrobeniusDegree₃ p h 0 → (h, h') ∈ C → (h, h'') ∈ C₀ → ∀ φ, IsTripodRadical l y φ → h' φ = h'' φ
def Eqv (Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (pi : HE.Cl K →+* HE.Cl K) : Prop := ∀ q ∈ C, ∀ t, (∀ g ∈ GeometricProLKernelSet p l Y, g t = t) → pi (q.2 t) = q.1 (pi t)
def E4g : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => ∀ y g κ, IsTripodCoordinate p Y a y → g ∈ ConstantFieldCompositum₄ p X → g ∉ HE.kSet (K := K) p → InP p l κ → KummerCharactersAgreeLAdicPower p l C y g κ →
  KummerCharactersAgreeLAdicPower p l C (1 - y) (1 - g) κ → (∀ σ ∈ X.G, σ g = g) ∧ ∀ w, Gd X.F X.S w → w.valuation g = 1 ∧ w.valuation (g - 1) = 1
def E4p : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) a y g κ, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → g ∉ HE.kSet (K := K) p → InP p l κ → (∀ σ ∈ X.G, σ g = g) →
  (∀ w, Gd X.F X.S w → w.valuation g = 1 ∧ w.valuation (g - 1) = 1) → ∃ C₀ pi, Cor p l X Y C₀ ∧ Eqv p l Y C₀ pi ∧ KummerCharactersAgreeLAdicPower p l C₀ y g κ ∧ KummerCharactersAgreeLAdicPower p l C₀ (1 - y) (1 - g) κ
def E4c : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C a => ∀ y C₀, IsTripodCoordinate p Y a y → Cor p l X Y C₀ → Sk p l C C₀ y →
  ∃ δ ∈ GeometricGaloisSubgroup₃ p Y, ∃ F F' n, 1 ≤ n ∧ HasFrobeniusDegree₃ p F n ∧ (F, F') ∈ C₀ ∧ (F, δ * F' * δ⁻¹) ∈ C
def E4m : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C a => ∀ y C₀ F F' n, IsTripodCoordinate p Y a y → Cor p l X Y C₀ → Sk p l C C₀ y → 1 ≤ n → HasFrobeniusDegree₃ p F n → (F, F') ∈ C₀ → (F, F') ∈ C → C = C₀
def E4 : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C a => ∀ y, IsTripodCoordinate p Y a y → EndC p l X C y → ∃ pi, Eqv p l Y C pi
def TameKummerReduction : Prop := KummerCharacterDataExists₂ → TameLocalGroupStructure → Tm
def CommonFrobeniusReductionOne : Prop := KummerCharacterDataExists₂ → LargeOrderRotations
def CommonFrobeniusReductionTwo : Prop := GeometricFunctionFieldTowerExists → TripodProfiniteGroupLemma → KummerCharacterDataExists₂ → TripodMagnusFiltration
def WtOf : Prop := GeometricFunctionFieldTowerExists → MoreConstantsStatement → FrobeniusElementsExist₃ → EulerProductLogDerivative → LogDerivativeLaws → FrobeniusWeightsStatement
def CommonFrobeniusReductionFour : Prop := KummerCharacterDataExists₂ → Tm → E4g
def CommonFrobeniusReductionFive : Prop := KummerCharacterDataExists₂ → Tm → H6 → E4c
def CommonFrobeniusReductionSix : Prop := TripodTopologicalGroupLemma → TripodMagnusFiltration → FrobeniusWeightsStatement → E4m
def CommonFrobeniusFinalReduction : Prop := E4g → E4p → E4c → E4m → E4
def CommonClosureCaseReduction : Prop := MoreConstantsStatement → H6 → EndAll → E4 → CommonClosureCase


end AffineCurveCorrespondences
end G
end PadicSections

end
