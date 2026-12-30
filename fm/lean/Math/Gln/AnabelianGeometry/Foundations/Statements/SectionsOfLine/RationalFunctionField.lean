import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.SimultaneousPoints
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Statements.Places.BoundedOrders
import Gln.AnabelianGeometry.Foundations.Statements.Places.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def RationalSubfieldStatement : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (y : HE.Cl K) (M : Subfield (HE.Cl K)), y ∉ HE.kSet (K := K) p → M = Subfield.closure (insert y (HE.kSet (K := K) p)) →
  (∀ u ∈ M, u ≠ 0 → ∃ (c₀ : kF (K := K) p) (n : kF (K := K) p →₀ ℤ), u = (c₀ : HE.Cl K) * n.prod fun c m => (y - (c : HE.Cl K)) ^ m) ∧
  ∀ w : ValuationSubring (HE.Cl K), w.valuation y < 1 → RamifiedWittVectors.IsUniformiserOfSubfield M w y ∧ ∀ w' : ValuationSubring (HE.Cl K), w'.valuation y < 1 → ∀ z ∈ M, z ∈ w ↔ z ∈ w'
def TripodCharacters₂ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (y : HE.Cl K) (e : HE.GK K → ℤ_[l]), Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → ContinuousOn e (GeometricGaloisSubgroup₃ p Y) →
  (∀ g ∈ GeometricGaloisSubgroup₃ p Y, ∀ h ∈ GeometricGaloisSubgroup₃ p Y, e (g * h) = e g + e h) → (∀ g ∈ GeometricProLKernelSet p l Y, e g = 0) → ∀ g ∈ GeometricGaloisSubgroup₃ p Y, (∀ φ, IsTripodRadical l y φ → g φ = φ) → e g = 0
def GeometricQuotientIsFree : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
  (_ : TotallyDisconnectedSpace G) (n : ℕ) (x : Fin n → G) (π : GeometricGaloisSubgroup₃ p X →* G), CgProL l G ∧ CgFreeOn l x ∧ Continuous π ∧ Function.Surjective π ∧
    (∀ g : GeometricGaloisSubgroup₃ p X, π g = 1 ↔ g.1 ∈ GeometricProLKernelSet p l X) ∧ ∀ σ ∈ X.G, ∃ α : G ≃* G, Continuous α ∧ ∀ g g' : GeometricGaloisSubgroup₃ p X, g'.1 = σ * g.1 * σ⁻¹ → π g' = α (π g)
def Hh (C : Subgroup (HE.GK K × HE.GK K)) (y g : HE.Cl K) : Prop := ∀ (b : ℕ) (s S : HE.Cl K), 3 ≤ b → s ^ l ^ b = y → S ^ l ^ b = g → (∀ q ∈ StabilizerSubcorrespondence C s, HasFrobeniusDegree₃ p q.1 0 → q.1 S = S) ∧
  ∃ (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K) (c₀ : HE.Cl K), InP p l κ ∧ c₀ ∈ HE.kSet (K := K) p ∧ c₀ ≠ 0 ∧ ∀ ζ₁ ζ₂ : HE.Cl K, ζ₁ ^ l ^ b = 1 → ζ₂ ^ l ^ b = 1 → c ζ₁ ^ l ^ b = c₀ ∧
    ((c ζ₁ / c ζ₂) ^ κ.appr b = ζ₁ / ζ₂ ∨ (c ζ₁ / c ζ₂) ^ κ.appr b = ζ₂ / ζ₁) ∧ KummerCharactersAgreeLAdicPower p l (StabilizerSubcorrespondence C s) ((s - ζ₁) / (s - ζ₂)) ((S - c ζ₁) / (S - c ζ₂)) κ
def KummerRootCompatibleMinusOneCase : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => ∀ y g : HE.Cl K, InP p l (-1) → IsTripodCoordinate p Y a y → g ∈ ConstantFieldCompositum₄ p X → g ∉ HE.kSet (K := K) p → Hh p l C y g →
  ∀ b : ℕ, ∃ κ' : ℤ_[l], InP p l κ' ∧ KummerCharactersAgreeUpToPower p l C b y g (κ'.appr b)
def KummerRootCompatibleExistence : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => ∀ y g : HE.Cl K, IsTripodCoordinate p Y a y → g ∈ ConstantFieldCompositum₄ p X → g ∉ HE.kSet (K := K) p → Hh p l C y g → ∃ (κ : ℤ_[l]) (c₀ : HE.Cl K), κ ≠ 0 ∧
  c₀ ∈ HE.kSet (K := K) p ∧ c₀ ≠ 0 ∧ ∀ (w : ValuationSubring (HE.Cl K)) (n : ℤ) (κ₁ : ℤ_[l]), w ≠ ⊤ → Og p X w (c₀ - g) n → HasKummerOrderAt p l X C w (1 - y) κ₁ → HasKummerOrderAt p l X C w y 0 → κ₁ = κ * (max n 0 : ℤ)
def RatFuncSectionOfTorsionZeros : Prop := KummerCharacterDataExists₂ → Tm → OrdersOfDifferencesBounded → H9 → FixedElementStatement → RationalSubfieldStatement → TripodCharacters₂
def RatFuncSectionFirstReduction : Prop := GeometricFunctionFieldTowerExists → GeometricQuotientIsFree
def RatFuncSectionSecondReduction : Prop := TripodProfiniteGroupLemma → KummerCharacterDataExists₂ → CoversAndCorrespondences → TripodCharacters₂ → GeometricQuotientIsFree → TripodMagnusFiltration
def KummerRootMinusOneCaseReduction : Prop := KummerCharacterDataExists₂ → CoversAndCorrespondences → KummerCharactersIndependent → KummerRootCompatibleMinusOneCase
def Et2Of : Prop := PlacesBasicProperties → CoversAndCorrespondences → RationalSubfieldStatement → KummerOrdersOnCover → KummerCoverOfTripod → E2a → DisjointSupportFamiliesAgree → KummerRootCompatibleExistence
def RatFuncSectionThirdReduction : Prop := KummerRootCompatibleMinusOneCase → KummerRootCompatibleExistence → E2h → E2t

end

end AffineCurveCorrespondences
end G
end PadicSections
