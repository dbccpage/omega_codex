import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.LineMinusPoints

namespace PadicSections
namespace G
namespace LineMinusPoints

open AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def CoordinateChangeFirstReduction : Prop := FillingDownToTripod → Kpr → PowerRelationTwoFunctions → Sep → E4 → K3a
def RyT (y : HE.Cl K) (T : Finset (HE.Cl K)) (φ : HE.Cl K) : Prop := ∃ e : ℕ, ∃ t ∈ T, φ ^ l ^ e = y - t
def IsFrobeniusPowerApproximation (T : Finset (HE.Cl K)) (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K) : Prop := ∀ e : ℕ, ∃ i : ℕ, (l : ℤ_[l]) ^ e ∣ κ - (p : ℤ_[l]) ^ i ∧ ∀ t ∈ T, t = c t ^ p ^ i
def DmT : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) a y (T : Finset (HE.Cl K)), Y.IsAdmissibleCurve p a → Lin p Y a y T → ∃ D : ℕ → Subgroup (HE.GK K), D 0 = GeometricGaloisSubgroup₃ p Y ∧ Antitone D ∧
  (∀ m, ∀ σ ∈ Y.G, ∀ g ∈ D m, σ * g * σ⁻¹ ∈ D m) ∧ (∀ g, (∀ m, g ∈ D m) ↔ g ∈ GeometricProLKernelSet p l Y) ∧ (∀ m, ⁅D 0, D m⁆ ≤ D (m + 1)) ∧
  (∀ g ∈ D 0, (∀ φ, RyT l y T φ → g φ = φ) → g ∈ D 1) ∧ ∀ m, IsClosed (D m : Set (HE.GK K)) ∧ ∃ (N : ℕ) (e : HE.GK K → Fin N → ℤ_[l]), ContinuousOn e (D m) ∧
    ∀ g ∈ D m, (∀ h ∈ D m, e (g * h) = e g + e h) ∧ (e g = 0 ↔ g ∈ D (m + 1)) ∧ ∀ σ ∈ Y.G, ∀ n, HasFrobeniusDegree₃ p σ n → e (σ * g * σ⁻¹) = ((p : ℤ_[l]) ^ n) ^ (m + 1) • e g
def EgT : Prop := HLn fun p l _ _ _ _ _ X _ C _ y T => ∀ f κ c, 0 ∈ T → 1 ∈ T → c 0 = 0 → c 1 = 1 → IsKummerPullbackDatum p l X C y T f κ c →
  (∀ σ ∈ X.G, σ f = f) ∧ ∀ w, Gd X.F X.S w → ∀ t ∈ T, w.valuation (f - c t) = 1
def EpT : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) a y T f κ c, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Lin p Y a y T → f ∉ HE.kSet (K := K) p → IsFrobeniusPowerApproximation p l T κ c → (∀ σ ∈ X.G, σ f = f) →
  (∀ w, Gd X.F X.S w → ∀ t ∈ T, w.valuation (f - c t) = 1) → ∃ C₀ pi, Cor p l X Y C₀ ∧ Eqv p l Y C₀ pi ∧ ∀ t ∈ T, KummerCharactersAgreeLAdicPower p l C₀ (y - t) (f - c t) κ
def EcT : Prop := HLn fun p l _ _ _ _ _ X Y C _ y T => ∀ C₀, 0 ∈ T → 1 ∈ T → Cor p l X Y C₀ → Sk p l C C₀ y →
  ∃ δ ∈ GeometricGaloisSubgroup₃ p Y, ∃ F F' n, 1 ≤ n ∧ HasFrobeniusDegree₃ p F n ∧ (F, F') ∈ C₀ ∧ (F, δ * F' * δ⁻¹) ∈ C
def EmT : Prop := HLn fun p l _ _ _ _ _ X Y C _ y T => ∀ C₀ F F' n, Cor p l X Y C₀ → (∀ h h' h'', HasFrobeniusDegree₃ p h 0 → (h, h') ∈ C → (h, h'') ∈ C₀ → ∀ φ, RyT l y T φ → h' φ = h'' φ) →
  1 ≤ n → HasFrobeniusDegree₃ p F n → (F, F') ∈ C₀ → (F, F') ∈ C → C = C₀
def E4T : Prop := HLn fun p l _ _ _ _ _ _ Y C _ _ T => 0 ∈ T → 1 ∈ T → ∃ pi, Eqv p l Y C pi
def UqT : Prop := HLn fun p l _ _ K _ _ _ Y C _ _ T => 0 ∈ T → 1 ∈ T → ∀ pi pi', Eqv p l Y C pi → Eqv p l Y C pi' → (∀ c ∈ HE.kSet (K := K) p, pi c = pi' c) →
  ∀ t, (∀ g ∈ GeometricProLKernelSet p l Y, g t = t) → pi t = pi' t
def LgK (Y : Cv K) (a : ℕ) (y : HE.Cl K) (T : Finset (Option (HE.Cl K))) : Prop := FiniteDimensional K Y.F ∧ Y.S.Finite ∧ 1 ≤ a ∧ Y.F.toSubfield = SubfieldWithFiniteConstants p {y} a ∧
  (∀ c, some c ∈ T → c ∈ HE.kSet (K := K) p) ∧ ∀ v : ValuationSubring (HE.Cl K), v ≠ ⊤ → (¬ Gd Y.F Y.S v ↔ (none ∈ T ∧ y ∉ v) ∨ ∃ c, some c ∈ T ∧ v.valuation (y - c) < 1)
def ConstantExtensionNewCoordinate : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) a y T, LgK p Y a y T → 3 ≤ T.card → ∃ a₀, 1 ≤ a₀ ∧ ∀ a', 1 ≤ a' → a₀ ∣ a' → ∃ Y' y' T', IsConstantFieldExtension₃ p Y a' Y' ∧ GeometricProLKernelSet p l Y' = GeometricProLKernelSet p l Y ∧
  Lin p Y' a' y' T' ∧ 0 ∈ T' ∧ 1 ∈ T'
def CorrespondenceToLineMinusPoints : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y T, FiniteDimensional K X.F → X.S.Finite → LgK p Y a y T → 3 ≤ T.card → Cor p l X Y C → ∃ pi, Eqv p l Y C pi
def CoordinateChangeSecondReduction : Prop := FillingDownToTripod → E4g → EgT
def EmTOf : Prop := DmT → FrobeniusWeightsStatement → EmT
def CoordinateChangeThirdReduction : Prop := EgT → EpT → EcT → EmT → EndK → E4T
def CoordinateChangeUniquenessReduction : Prop := DmT → UqT
def LineCorrespondenceReduction : Prop := ConstantExtensionNewCoordinate → H6 → UqT → E4T → CorrespondenceToLineMinusPoints

end LineMinusPoints
end G
end PadicSections
