import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SingleLevel
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.PadicExponents.CompatibleSystems
import Gln.AnabelianGeometry.Foundations.Combinatorics.Cocycles.TrianglesAndStars
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev StabilizerSubcorrespondence (C : Subgroup (HE.GK K × HE.GK K)) (s : HE.Cl K) : Subgroup (HE.GK K × HE.GK K) := C ⊓ (MulAction.stabilizer (HE.GK K) s).comap (MonoidHom.snd _ _)
def KummerCoverOfTripod : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => ∀ y (b : ℕ) s, IsTripodCoordinate p Y a y → 1 ≤ b → s ^ l ^ b = y → ∃ (X' Y' : Cv K) (C' : _) (a' τ : ℕ) (ξ : Fin τ → Option (HE.Cl K)),
  Cov p l X Y C X' Y' C' a' ∧ IsLineWithRationalCusps p Y' a' s ξ ∧ (∀ o, o ∈ Set.range ξ ↔ ∀ c, o = some c → c = 0 ∨ c ^ l ^ b = 1) ∧
    ∀ q ∈ C, HasFrobeniusDegree₃ p q.1 0 → (∃ ζ, Rtn p C X' s ξ q ζ) ∧ (q.2 s = s → q ∈ C')
def MoebiusKummerCoverOfLine : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => ∀ y (b e : ℕ) s ζ₂ x w, IsTripodCoordinate p Y a y → 1 ≤ e → s ^ l ^ b = y → ζ₂ ^ l ^ b = 1 → x ^ l ^ b = 1 → x ^ 2 ≠ 1 →
  w ^ l ^ e * (x * (s - ζ₂)) = s - x ^ 2 * ζ₂ → ∃ (X' Y' : Cv K) (C' : _) (a' τ : ℕ) (ξ : Fin τ → Option (HE.Cl K)), Cov p l X Y C X' Y' C' a' ∧ IsLineWithRationalCusps p Y' a' w ξ ∧
    (∀ o, o ∈ Set.range ξ ↔ ∃ c, o = some c ∧ (c ^ l ^ e = x ∨ c ^ l ^ e * x = 1)) ∧ ∀ q ∈ StabilizerSubcorrespondence C s, HasFrobeniusDegree₃ p q.1 0 → ∃ ζ, Rtn p C X' w ξ q ζ
def MoebiusCircleIsLine : Prop := ∀ (p : ℕ) [Fact p.Prime] (F T : Type) [Field F] [IsAlgClosed F] [CharP F p] (f : ℕ) (ξ : T → Option F), 1 ≤ f →
  (∀ t, ∃ c, ξ t = some c ∧ c ^ (p ^ f + 1) = 1) → ∃ ξ', CharacterSumRootsModLevel.Mob ξ ξ' ∧ ∀ t c, ξ' t = some c → c ^ p ^ f = c
def IsLimitOfKummerClasses (f₁ : ℕ) (u : ℕ → ℕ → (HE.Cl K)ˣ) (h : (HE.Cl K)ˣ) (N : ℕ) (la : ℤ_[l]) : Prop := 1 ≤ N ∧ ∃ (F : IntermediateField K (HE.Cl K)) (B i₁ : ℕ), FiniteDimensional K F ∧
  ∀ i r, i₁ ≤ i → r.Prime → B < r → IsPowerInSubfield F (r ^ (p ^ (f₁ * l ^ i) - 1).factorization r) (u i r ^ N / h ^ p ^ (f₁ * la.appr i))
def E2u : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ f₁ u (h : (HE.Cl K)ˣ) N la, 1 ≤ f₁ → IsLimitOfKummerClasses p l f₁ u h N la →
  (∀ γ : HE.GK K, (∀ i r, γ (u i r : HE.Cl K) = u i r) → γ (h : HE.Cl K) / h ∈ HE.kSet (K := K) p) ∧ ∀ h' N' la', ¬ l ∣ p ^ f₁ - 1 → IsLimitOfKummerClasses p l f₁ u h' N' la' →
    ∃ j j' : ℕ, (h : HE.Cl K) ^ (N' * p ^ j) / (h' : HE.Cl K) ^ (N * p ^ j') ∈ HE.kSet (K := K) p
def E2s : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C a => ∀ (y : (HE.Cl K)ˣ) (f₁ b e B₀ : ℕ) s ζ₁ ζ₂ (u : ℕ → ℕ → (HE.Cl K)ˣ), IsTripodCoordinate p Y a y → l ≠ 2 → HasPlusMinusOrderPattern p l f₁ →
  (∀ m, ∃ i, l ^ m ∣ p ^ (f₁ * l ^ i) + 1) → s ^ l ^ b = y → ζ₁ ^ l ^ b = 1 → ζ₂ ^ l ^ b = 1 → ζ₁ ≠ ζ₂ →
  (∀ i r, r.Prime → B₀ < r → (y, u i r) ∈ PPm p l 𝒪 r₀ θ X Y C (r ^ (p ^ (f₁ * l ^ i) - 1).factorization r)) →
  ∃ (S : HE.Cl K) (ep : ℤ) (h : (HE.Cl K)ˣ) (N : ℕ) (la : ℤ_[l]), S ∉ HE.kSet (K := K) p ∧ (ep = 1 ∨ ep = -1) ∧ IsLimitOfKummerClasses p l f₁ u h N la ∧
    (h : HE.Cl K) / (S ^ l ^ b) ^ (ep * N) ∈ HE.kSet (K := K) p ∧ (∀ q ∈ StabilizerSubcorrespondence C s, HasFrobeniusDegree₃ p q.1 0 → q.1 S = S) ∧ KummerCharactersAgreeUpToPower p l (StabilizerSubcorrespondence C s) e ((s - ζ₁) / (s - ζ₂)) ((S - ζ₁) / (S - ζ₂)) 1
def KummerCharactersIndependent : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ ζ cy χ, Kx (K := K) p l ζ cy χ → ∀ (U : Subgroup (HE.GK K)) z (n : kF (K := K) p →₀ ℤ_[l]), IsOpen (U : Set (HE.GK K)) →
  z ∉ HE.kSet (K := K) p → (∀ g ∈ U, HasFrobeniusDegree₃ p g 0 → g z = z → (n.sum fun c κ => κ * χ (z - (c : HE.Cl K)) g) = 0) → n = 0
def KummerOrdersOnCover : Prop := ForallCurveCorrespondence fun p l _ _ _ _ _ X Y C _ => ∀ X' Y' C' a' w, Cov p l X Y C X' Y' C' a' → w ≠ ⊤ → ∃ e : ℕ, 1 ≤ e ∧ (∀ u n, Og p X w u n → Og p X' w u (e * n)) ∧
  ∀ f κ, IsGeometricUnitOnCurve p Y f → HasKummerOrderAt p l X C w f κ → HasKummerOrderAt p l X' C' w f (e * κ)
def ForallTripodCorrespondence (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : Cv K) (_ : Subgroup (HE.GK K × HE.GK K)) (_ _ : HE.Cl K), Prop) : Prop :=
  ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => InP p l (-1) → ∀ y, IsTripodCoordinate p Y a y → ∃ g ∈ ConstantFieldCompositum₄ p X, g ∉ HE.kSet (K := K) p ∧ P p l K X C y g
def E2h : Prop := ForallTripodCorrespondence fun p l _ _ K _ _ _ C y g => ∀ (b : ℕ) s S, 3 ≤ b → s ^ l ^ b = y → S ^ l ^ b = g → (∀ q ∈ StabilizerSubcorrespondence C s, HasFrobeniusDegree₃ p q.1 0 → q.1 S = S) ∧
  ∃ (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K) (c₀ : HE.Cl K), InP p l κ ∧ c₀ ∈ HE.kSet (K := K) p ∧ c₀ ≠ 0 ∧ ∀ ζ₁ ζ₂, ζ₁ ^ l ^ b = 1 → ζ₂ ^ l ^ b = 1 → c ζ₁ ^ l ^ b = c₀ ∧
    ((c ζ₁ / c ζ₂) ^ κ.appr b = ζ₁ / ζ₂ ∨ (c ζ₁ / c ζ₂) ^ κ.appr b = ζ₂ / ζ₁) ∧ KummerCharactersAgreeLAdicPower p l (StabilizerSubcorrespondence C s) ((s - ζ₁) / (s - ζ₂)) ((S - c ζ₁) / (S - c ζ₂)) κ
def E2t : Prop := ForallTripodCorrespondence fun p l _ _ K _ _ X C y g => (∀ b, ∃ κ', InP p l κ' ∧ KummerCharactersAgreeUpToPower p l C b y g (κ'.appr b)) ∧ ∃ (κ : ℤ_[l]) (c₀ : HE.Cl K), κ ≠ 0 ∧
  c₀ ∈ HE.kSet (K := K) p ∧ c₀ ≠ 0 ∧ ∀ w n κ₁, w ≠ ⊤ → Og p X w (c₀ - g) n → HasKummerOrderAt p l X C w (1 - y) κ₁ → HasKummerOrderAt p l X C w y 0 → κ₁ = κ * (max n 0 : ℤ)
def KummerCoverOfTripodReduction : Prop := CoversByFinitelyManyElements → KummerCoverOfTripod
def MoebiusKummerCoverReduction : Prop := CoversByFinitelyManyElements → MoebiusKummerCoverOfLine
def SimultaneousPointsOfCharacterSumLine : Prop := ExistsResidueMapAndLift → TowerOfBasesAndSigns → KummerCharacterDataExists₂ → LargeOrderRotations → KummerCoverOfTripod → CharacterSumLineConsequence → E3
def SimultaneousPointsReductionOne : Prop := TowerOfBasesAndSigns → InfinitelyManyPrimesDividingPowers → TwoCompatibleExponentSystems → DivisorsDetectExponents → E2u
def SimultaneousPointsMoebiusReduction : Prop := KummerCharacterDataExists₂ → LargeOrderRotations → KummerCoverOfTripod → MoebiusKummerCoverOfLine → MoebiusCircleIsLine → P2e → CharacterSumLineConsequence → E2s
def SimultaneousPointsReductionTwo : Prop := ExistsResidueMapAndLift → TowerOfBasesAndSigns → KummerCharacterDataExists₂ → P2 → P2s → E2s → E2u → E2b
def KummerIndependenceReduction : Prop := KummerCharacterDataExists₂ → Tm → KummerCharactersIndependent
def KummerOrdersOnCoverReduction : Prop := KummerCharacterDataExists₂ → Tm → KummerOrdersOnCover
def SimultaneousPointsOfTriangleOrStar : Prop := KummerCharacterDataExists₂ → KummerCharactersIndependent → CocycleEdgesTriangleOrStar → E2c → E2h
def SimultaneousPointsOfDisjointSupport : Prop := KummerCharacterDataExists₂ → KummerCharactersIndependent → KummerOrdersOnCover → KummerCoverOfTripod → E2a → DisjointSupportFamiliesAgree → E2h → E2t
def SimultaneousPointsReductionFour : Prop := KummerCharacterDataExists₂ → E2t → E2d
def SimultaneousPointsReductionFive : Prop := E2a → DivisorsDetectExponents → E2e


end AffineCurveCorrespondences
end G
end PadicSections

end
