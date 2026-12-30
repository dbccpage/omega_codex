import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.RootsOfUnits
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Main
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import Gln.AnabelianGeometry.Foundations.Statements.Places.BoundedOrdersVariant
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SingleLevel
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

namespace PadicSections
namespace G
namespace LineMinusPoints

open AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def Lin (Y : Cv K) (a : ℕ) (y : HE.Cl K) (T : Finset (HE.Cl K)) : Prop := Y.F.toSubfield = SubfieldWithFiniteConstants p {y} a ∧ (∀ t ∈ T, t ^ p ^ a = t) ∧
  ∀ v : ValuationSubring (HE.Cl K), v ≠ ⊤ → (Gd Y.F Y.S v ↔ ∀ t ∈ T, v.valuation (y - t) = 1)
def IsKummerPullbackDatum (X : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (y : HE.Cl K) (T : Finset (HE.Cl K)) (f : HE.Cl K) (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K) : Prop := f ∈ ConstantFieldCompositum₄ p X ∧
  f ∉ HE.kSet (K := K) p ∧ InP p l κ ∧ Set.InjOn c T ∧ ∀ t ∈ T, c t ∈ HE.kSet (K := K) p ∧ KummerCharactersAgreeLAdicPower p l C (y - t) (f - c t) κ
def HLn (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ _ : Cv K) (_ : Subgroup (HE.GK K × HE.GK K)) (_ : ℕ) (_ : HE.Cl K)
    (_ : Finset (HE.Cl K)), Prop) : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => ∀ (y : HE.Cl K) (T : Finset (HE.Cl K)), Lin p Y a y T → P p l K X Y C a y T
def FillingDownToTripod : Prop := HLn fun p l _ _ K _ _ X Y C a y T => ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∃ (S : Set (ValuationSubring Y.F)) (C' : Subgroup (HE.GK K × HE.GK K)), (⟨Y.F, S⟩ : Cv K).IsAdmissibleCurve p a ∧
  IsTripodCoordinate p ⟨Y.F, S⟩ a ((y - s) / (t - s)) ∧ Cor p l X ⟨Y.F, S⟩ C' ∧ C ≤ C'
def Kpr : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (ζ : ℕ → HE.Cl K) (cy : HE.GK K → ℤ_[l]ˣ) (χ : HE.Cl K → HE.GK K → ℤ_[l]), Kx p l ζ cy χ → ∀ (U : Subgroup (HE.GK K)) (u u' : HE.Cl K)
  (κ κ' : ℤ_[l]), IsOpen (U : Set (HE.GK K)) → u ∉ HE.kSet (K := K) p → u' ≠ 0 → κ ≠ 0 → (∀ g ∈ U, HasFrobeniusDegree₃ p g 0 → g u = u → g u' = u' → κ * χ u g = κ' * χ u' g) →
  (∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ κ * b = κ' * a) ∧ ∀ a b : ℤ, κ * b = κ' * a → u' ^ b / u ^ a ∈ HE.kSet (K := K) p
def PowerRelationTwoFunctions : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (f g : HE.Cl K) (a b : ℤ), f ∉ HE.kSet (K := K) p → g ∉ HE.kSet (K := K) p → a ≠ 0 → g ^ b / f ^ a ∈ HE.kSet (K := K) p →
  (g - 1) ^ b / (f - 1) ^ a ∈ HE.kSet (K := K) p → ∃ i j : ℕ, g ^ p ^ i = f ^ p ^ j ∧ a * (p : ℤ) ^ i = b * (p : ℤ) ^ j
def PowerRelationThreeFunctions : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (f g h : HE.Cl K) (a b a' b' : ℤ), f ∉ HE.kSet (K := K) p → g ∉ HE.kSet (K := K) p → h ∉ HE.kSet (K := K) p → a ≠ 0 → a' ≠ 0 →
  g ^ b / f ^ a ∈ HE.kSet (K := K) p → h ^ b' / (f - 1) ^ a' ∈ HE.kSet (K := K) p → (g - 1) ^ (b * a') / (h - 1) ^ (b' * a) ∈ HE.kSet (K := K) p →
  ∃ i j : ℕ, a * (p : ℤ) ^ i = b * (p : ℤ) ^ j
def KdE : Prop := HLn fun p l _ _ K _ _ X _ C _ y T => 0 ∈ T → 1 ∈ T → ∃ (f : HE.Cl K) (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K), c 0 = 0 ∧ c 1 = 1 ∧ IsKummerPullbackDatum p l X C y T f κ c
def Sep : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a n : ℕ) (y y₀ y₁ : HE.Cl K) (w₀ w₁ : ValuationSubring (HE.Cl K)) (g₀ g₁ : HE.GK K), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y →
  TwF p l Y n w₀ w₁ g₀ g₁ → HasConstantValueAt p w₀ y y₀ → HasConstantValueAt p w₁ y y₁ → ∀ e : ℕ, ∃ i : ℕ, l ^ e ∣ p ^ i - 1 ∧ y₁ = y₀ ^ p ^ i
def K3a : Prop := HLn fun p l _ _ K _ _ X _ C _ y T => ∀ (f : HE.Cl K) (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K), IsKummerPullbackDatum p l X C y T f κ c → ∀ t₀ ∈ T, ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₀ ≠ t₁ →
  ∀ e : ℕ, ∃ i : ℕ, (l : ℤ_[l]) ^ e ∣ κ - (p : ℤ_[l]) ^ i ∧ (t₂ - t₀) / (t₁ - t₀) = ((c t₂ - c t₀) / (c t₁ - c t₀)) ^ p ^ i
def KummerCoverOfLine : Prop := HLn fun p l _ _ K _ _ X Y C _ y T => 0 ∈ T → ∀ (b : ℕ) (s : HE.Cl K), s ^ l ^ b = y → ∃ (X' Y' : Cv K) (C' : Subgroup (HE.GK K × HE.GK K)) (a' : ℕ)
  (T' : Finset (HE.Cl K)), Cov p l X Y C X' Y' C' a' ∧ Lin p Y' a' s T' ∧ ∀ z, z ∈ T' ↔ z ^ l ^ b ∈ T
def MultiplicativeSetPigeonhole : Prop := ∀ (F : Type) [Field F] (μ : Finset F) (P : Finset (F × F)) (t₁ t₂ : F), 2 * P.card < μ.card → 0 ∉ μ →
  (∀ ζ ∈ μ, ∀ η ∈ μ, ∃ x ∈ P, (ζ * t₁ - η) * (x.2 - η) = (ζ * x.1 - η) * (t₂ - η)) → (t₁, t₂) ∈ P
def Fcj : Prop := ∀ (p l a : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l → 1 ≤ a → ∀ b : ℕ, ∃ e : ℕ, ∀ (F : Type) [Field F] (x : F) (i j : ℕ), (x ^ l ^ b) ^ p ^ a = x ^ l ^ b →
  (l : ℤ) ^ e ∣ (p : ℤ) ^ i - (p : ℤ) ^ j → i % a = j % a → x ^ p ^ i = x ^ p ^ j
def PairwiseCongruencesSolvable : Prop := ∀ (ι : Type) [Finite ι] (m r : ι → ℕ), (∀ s, 1 ≤ m s) → (∀ s s', ∃ i, i ≡ r s [MOD m s] ∧ i ≡ r s' [MOD m s']) → ∃ i, ∀ s, i ≡ r s [MOD m s]
def K3b : Prop := HLn fun p l _ _ K _ _ X _ C _ y T => ∀ (f : HE.Cl K) (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K), 0 ∈ T → 1 ∈ T → c 0 = 0 → c 1 = 1 → IsKummerPullbackDatum p l X C y T f κ c →
  ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∃ i : ℕ, t₁ = c t₁ ^ p ^ i ∧ t₂ = c t₂ ^ p ^ i
def EndK : Prop := HLn fun p l _ _ K _ _ X _ C _ y T => 0 ∈ T → 1 ∈ T → ∃ (f : HE.Cl K) (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K), c 0 = 0 ∧ c 1 = 1 ∧ IsKummerPullbackDatum p l X C y T f κ c ∧
  ∀ e : ℕ, ∃ i : ℕ, (l : ℤ_[l]) ^ e ∣ κ - (p : ℤ_[l]) ^ i ∧ ∀ t ∈ T, t = c t ^ p ^ i
def LineMinusPointsFirstReduction : Prop := PowerRelationTwoFunctions → PowerRelationThreeFunctions
def LineMinusPointsSecondReduction : Prop := FillingDownToTripod → Kpr → PowerRelationThreeFunctions → EndAll → KdE
def LineMinusPointsThirdReduction : Prop := Kpr → PowerRelationTwoFunctions → KummerCoverOfLine → MultiplicativeSetPigeonhole → Fcj → KdE → K3a → K3b
def EndKOf : Prop := PairwiseCongruencesSolvable → KdE → K3a → K3b → EndK
def SepOf : Prop := Fcj → RootsOfUnitsAtTwoPlaces → SpV → Sep

end LineMinusPoints
end G
end PadicSections
