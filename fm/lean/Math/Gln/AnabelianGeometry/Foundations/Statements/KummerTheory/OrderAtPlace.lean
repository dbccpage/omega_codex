import Gln.AnabelianGeometry.Foundations.Statements.Places.SmallerCurve
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure
import Gln.AnabelianGeometry.Foundations.Combinatorics.Cocycles.TrianglesAndStars
import Gln.AnabelianGeometry.Foundations.Algebra.PadicExponents.Statement
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Part01
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Part02
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def Og (w : ValuationSubring (HE.Cl K)) (u : HE.Cl K) (n : ℤ) : Prop := ∃ t, IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t ∧ w.valuation u = w.valuation t ^ n
def HasKummerOrderAt (w : ValuationSubring (HE.Cl K)) (f : HE.Cl K) (κ : ℤ_[l]) : Prop := ∃ t, IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t ∧ ∀ (e : ℕ) (φ ψ : HE.Cl K), φ ^ l ^ e = f → ψ ^ l ^ e = t →
  ∀ q ∈ C, HE.InertAt q.1 w → q.2 φ * ψ ^ κ.appr e = φ * q.1 ψ ^ κ.appr e
def IsGeometricUnitOnCurve (f : HE.Cl K) : Prop := f ∈ ConstantFieldCompositum₄ p Y ∧ f ≠ 0 ∧ ∀ v, Gd Y.F Y.S v → v.valuation f = 1
def KummerCharactersAgreeLAdicPower (f u : HE.Cl K) (κ : ℤ_[l]) : Prop := ∀ e, KummerCharactersAgreeUpToPower p l C e f u (κ.appr e)
def ForallCurveCorrespondence (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ _ : Cv K) (_ : Subgroup (HE.GK K × HE.GK K)) (_ : ℕ), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X Y C → P p l K X Y C a
def E2a : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C _ => ∃ (cu : ValuationSubring (HE.Cl K) → ValuationSubring (HE.Cl K)) (α : ValuationSubring (HE.Cl K) → ℤ_[l]),
  (∀ w, w ≠ ⊤ → cu w ≠ ⊤ ∧ (Gd X.F X.S w → α w = 0) ∧ ∀ f n κ, IsGeometricUnitOnCurve p Y f → Og p Y (cu w) f n → (HasKummerOrderAt p l X C w f κ ↔ κ = α w * n)) ∧
  (∀ v, v ≠ ⊤ → ¬ Gd Y.F Y.S v → ∃ w, w ≠ ⊤ ∧ α w ≠ 0 ∧ ∀ z ∈ ConstantFieldCompositum₄ p Y, z ∈ cu w ↔ z ∈ v) ∧ ∀ f, IsGeometricUnitOnCurve p Y f →
    (∀ (T : Finset (ValuationSubring (HE.Cl K))) (κ : _ → ℤ_[l]), (∀ w ∈ T, w ≠ ⊤ ∧ HasKummerOrderAt p l X C w f (κ w)) →
      (∀ w, w ≠ ⊤ → α w ≠ 0 → ∃! w', w' ∈ T ∧ ∀ z ∈ ConstantFieldCompositum₄ p X, z ∈ w ↔ z ∈ w') → ∑ w ∈ T, κ w = 0) ∧ ∀ u ∈ ConstantFieldCompositum₄ p X, u ≠ 0 →
    (∀ κ₀, (∀ w n, w ≠ ⊤ → Og p X w u n → HasKummerOrderAt p l X C w f (κ₀ * n)) → KummerCharactersAgreeLAdicPower p l C f u κ₀) ∧
    ∀ e m w n κ, w ≠ ⊤ → KummerCharactersAgreeUpToPower p l C e f u m → Og p X w u n → HasKummerOrderAt p l X C w f κ → (l : ℤ_[l]) ^ e ∣ κ - m * n
def InP (κ : ℤ_[l]) : Prop := ∀ e : ℕ, ∃ i : ℕ, (l : ℤ_[l]) ^ e ∣ κ - (p : ℤ_[l]) ^ i
def IsTripodCoordinate (a : ℕ) (y : HE.Cl K) : Prop := Y.F.toSubfield = SubfieldWithFiniteConstants p {y} a ∧ ∀ v, v ≠ ⊤ → (Gd Y.F Y.S v ↔ v.valuation y = 1 ∧ v.valuation (y - 1) = 1)
def EndC (y : HE.Cl K) : Prop := ∃ g ∈ ConstantFieldCompositum₄ p X, ∃ κ, g ∉ HE.kSet (K := K) p ∧ InP p l κ ∧ KummerCharactersAgreeLAdicPower p l C y g κ ∧ KummerCharactersAgreeLAdicPower p l C (1 - y) (1 - g) κ
def KummerClassAndPlacesOverOne (y : HE.Cl K) : Prop := ∃ g ∈ ConstantFieldCompositum₄ p X, ∃ κ κ', g ∉ HE.kSet (K := K) p ∧ InP p l κ' ∧ κ ≠ 0 ∧ KummerCharactersAgreeLAdicPower p l C y g κ' ∧ ∀ w n κ₁, w ≠ ⊤ → Og p X w (1 - g) n →
  HasKummerOrderAt p l X C w (1 - y) κ₁ → (HasKummerOrderAt p l X C w y 0 → κ₁ = κ * (max n 0 : ℤ))
def E3 : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C a => ¬ InP p l (-1) → ∀ y, IsTripodCoordinate p Y a y → EndC p l X C y
def E2d : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C a => InP p l (-1) → ∀ y, IsTripodCoordinate p Y a y → KummerClassAndPlacesOverOne p l X C y
def E2e : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C a => InP p l (-1) → ∀ y, IsTripodCoordinate p Y a y → KummerClassAndPlacesOverOne p l X C y → KummerClassAndPlacesOverOne p l X C (1 - y) → KummerClassAndPlacesOverOne p l X C ((y - 1) / y) → EndC p l X C y
def EndAll : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C a => ∀ y, IsTripodCoordinate p Y a y → EndC p l X C y
def EndAllOf : Prop := E3 → E2d → E2e → EndAll
def CommonClosureCaseReduction₂ : Prop := Br → MoreConstantsStatement → CorrespondenceConstructions → H6 → DivisibilityAlongTwoMaps → E2a → TripodTopologicalGroupLemma → TripodProfiniteGroupLemma → EndAll → CommonClosureCase


end AffineCurveCorrespondences
end G
end PadicSections
