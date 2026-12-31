import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Filter ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (IsModelSubfield CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.W (Lw HasPowerOrderAt LiesOverCircle HoldsNearBoundary)
open ProPGrothendieck.CurveTowers.V (ClassHasNonvanishingForm HasRamifiedLayersOver)
open ProPGrothendieck.CurveTowers.X.E (NormsSupportedOn SurjectsOntoAllLevelsOver FreeClassesOnHighLevels EnoughLayersLemma CompleteConclusion)
open AbsoluteGrothendieck.L0 (Qb)
def ForAllGroupsWithCharacter (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p), Lw Y → Subgroup Y.Q → (Y.Q →* Multiplicative ℤ_[p]) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (a b : Fin Y.g → Y.Q) (l : Lw Y) I (τ : Y.Q →* Multiplicative ℤ_[p]),
  IsProPSurfaceGroup p a b → l.U = ⊤ → (∀ d, l.τ d = τ d) → R p Y l I τ
def CompleteNormSupportLemma : Prop := ForAllGroupsWithCharacter fun p _ _ l I τ => ∀ (d : l.U.toSubgroup) e w, d.1 ∈ I → τ d = ofAdd 1 → l.IsNormCompatibleCuspidalFamily ⊤ d e w → (∃ a ∈ I, τ a = 1 ∧ ¬ (p : ℤ_[p]) ∣ e 0 a) → NormsSupportedOn I τ
def CompleteLayerLemma : Prop := ForAllGroupsWithCharacter fun _ _ Y l I τ => IsClosed (I : Set Y.Q) → NormsSupportedOn I τ → ∀ H : OpenSubgroup Y.Q, SurjectsOntoAllLevelsOver I τ H → HasRamifiedLayersOver l H I
def ForAllCompleteCurveDiscs (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → IntermediateField (Qb p) T.KK → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  A.P.ForAllCoversWithDerivation fun p _ Y T v D s => ∀ (ζ : ℕ → Qb p) (a b : Fin Y.g → Y.Q) W, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsProPSurfaceGroup p a b → T.IsFreeOnPlacesWithGenus Y.g → IsSmoothWithCoordinate v D (fx _ T.af ⊤) s → CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af ⊤) W s →
    R p Y T v D ζ (fx _ T.af ⊤) W s
section
variable {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (l : Lw Y)
def ClassWithFormAndTowers (V : OpenSubgroup Y.Q) (m' : T.KK) : Prop := A.P.DistinguishedElements T v ⊆ V ∧ m' ∈ fx (Qb p) T.af V ∧ v m' ≤ 1 ∧ ∃ e₀ : V.toSubgroup →* Multiplicative ℤ_[p], IsLeadApproximation T v D ζ e₀ m' 1 ∧
  ∀ d : l.U.toSubgroup, l.τ d = ofAdd 1 → d.1 ∈ V → ∃ e w, l.IsNormCompatibleCuspidalFamily V d e w ∧ ∀ c, (e₀ c).toAdd = e 0 c
variable (ϱ : ℕ → Qb p) (X : T.KK) (n : ℕ)
def CompleteCircleCondition : Prop := D X = 1 ∧ v X = 1 ∧ ‖ϱ 0‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ (p ^ 3 * (n + 1)) ∧ (∀ k, ϱ (k + 1) ^ p = ϱ k ∧ ∃ y, Km T ζ l.τ k y ∧ v (y ^ p ^ k - 1 - ϱ 0 • X) < ‖ϱ 0‖) ∧
  ∃ (t : l.U.toSubgroup) (e w : _) (e' : (⊤ : OpenSubgroup Y.Q).toSubgroup →* Multiplicative ℤ_[p]) (c : Qb p), t.1 ∈ A.P.DistinguishedElements T v ∧ l.τ t = ofAdd 1 ∧ l.IsNormCompatibleCuspidalFamily ⊤ t e w ∧ (∀ d, (e' d).toAdd = e 0 d) ∧ ‖c‖ = 1 ∧
    IsLeadApproximation T v D ζ e' ((c * ϱ 0 ^ (n + 1)) • X ^ n) (‖ϱ 0‖ ^ (n + 1))
def CompleteModelCondition (N : Subfield T.KK) (H : OpenSubgroup Y.Q) : Prop := ∃ (l : Lw Y) (v : AbsoluteValue T.KK ℝ) (D : _) (ζ ϱ : ℕ → Qb p) (X : _) (n : ℕ), l.U = ⊤ ∧ l.K = ⊥ ∧ IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧
  (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) ∧ IsSmoothWithCoordinate v D (fx _ T.af ⊤) X ∧ ¬ p ∣ n ∧ HasRamifiedLayersOver l H (A.P.DistinguishedElements T v) ∧ CompleteCircleCondition T v D ζ l ϱ X n ∧ V.HyperellipticDiscCondition T l N v D X n ∧ V.HyperellipticLeadCondition T v D ζ X n H
end
def TwoTowersOverClassLemma : Prop := ForAllCompleteCurveDiscs fun _ _ _ T v D ζ _ W s => ∀ N n, IsModelSubfield T N → IsUnramifiedKeepingDisc T v N W s → HasTwoLogarithmicForms T v D W s n → ∃ l m θ V m', ClassHasNonvanishingForm T v D ζ W s l m ∧ ClassWithFormAndTowers T v D ζ l ⊤ θ ∧ W.valuation θ = W.valuation s ^ n ∧ ClassWithFormAndTowers T v D ζ l V m' ∧ W.valuation (D (m' / m)) = 1
def TM : Prop := ForAllCompleteCurveDiscs fun p _ _ T v _ ζ _ W s => ∀ N n, IsModelSubfield T N → IsUnramifiedKeepingDisc T v N W s → ¬ p ∣ n → n ≠ 1 → HasClassFieldIndexCoprime T N n → ∀ (k : ℕ) (b : Qb p), ‖b‖ ^ n = ‖ζ (k + 1) - 1‖ →
  ∃ Φ ∈ B.InertialCentralizerPResidual T N ∅, ∃ b' ω, Φ (algebraMap _ _ b) = algebraMap _ _ b' ∧ IsPrimitiveRoot ω n ∧ ‖b' / b - ω‖ < 1
def E2 : Prop := ForAllCompleteCurveDiscs fun p _ _ T v D ζ L W s => ∀ l m V m', ClassHasNonvanishingForm T v D ζ W s l m → ClassWithFormAndTowers T v D ζ l V m' → W.valuation (D (m' / m)) = 1 → ∀ k ≥ 2,
  ∃ (e : B.CharacterLevelSubgroup₂ l.τ k →* Multiplicative ℤ_[p]) (ξ : _), IsLeadApproximation T v D ζ e ξ (v ξ) ∧ v ξ = ‖ζ k - 1‖ ∧ HasPowerOrderAt T v D L W s ξ k 0
def CircleAuxiliaryStatement₂ : Prop := ForAllCompleteCurveDiscs fun p _ _ T v D ζ L W s => ∀ l m k (e : B.CharacterLevelSubgroup₂ l.τ k →* Multiplicative ℤ_[p]) ξ C, ClassHasNonvanishingForm T v D ζ W s l m → IsLeadApproximation T v D ζ e ξ (v ξ) → HasPowerOrderAt T v D L W s ξ C 0 →
  ∃ κ : Qb p, ‖κ‖ = v ξ ∧ ∀ (ϖ : Qb p) w, ϖ ≠ 0 → ‖ϖ‖ < 1 → LiesOverCircle T W s ‖ϖ‖ w → IsLeadApproximation T w D ζ e (algebraMap _ _ κ) ‖κ‖
def CompleteCurveBoundary : Prop := ForAllCompleteCurveDiscs fun p _ Y T v D ζ L W s => ∀ ξ ∈ L, (W.valuation ξ < 1 → HoldsNearBoundary T W s (· ξ < 1)) ∧ ∀ e : (⊤ : OpenSubgroup Y.Q).toSubgroup →* Multiplicative ℤ_[p], IsLeadApproximation T v D ζ e ξ 1 → ∃ ρ < 1, HoldsNearBoundary T W s (IsLeadApproximation T · D ζ e ξ ρ)
def OneCircleForRamifiedLayers : Prop := ForAllCompleteCurveDiscs fun p _ Y T v D _ _ W s => ∀ N, IsModelSubfield T N → ¬ p ∣ 2 * Y.g - 2 → HasClassFieldIndexCoprime T N (2 * Y.g - 2) → IsUnramifiedKeepingDisc T v N W s → HasTwoLogarithmicForms T v D W s (2 * Y.g - 2) →
  ∃ (I : _) (τ : Y.Q →* Multiplicative ℤ_[p]), NormsSupportedOn I τ ∧ ∀ H : OpenSubgroup Y.Q, SurjectsOntoAllLevelsOver I τ H → ∃ H' ≤ H, CompleteModelCondition T N H'
def CircleConnectingLemma : Prop := B.ForAllTowersWithSubfield fun p _ Y T N => CentralizerFixesRootsOfUnity T → 2 ≤ Y.g → (∀ O : OpenSubgroup Y.Q, Y.nn O.toSubgroup = O.toSubgroup.index * (2 * Y.g - 2)) → ∀ H, CompleteModelCondition T N H → ∃ O ≤ H, ContainsCharacterBall p (A.P.CoverCharacterCondition T N O.toSubgroup)
def CompleteOrbitLemma : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D s => ∀ N, M.IsNormalFormOfCurve T N → HasLogFormOfOrderOnDisc T v D N s (2 * Y.g - 2) → ∃ (I : _) (τ : Y.Q →* Multiplicative ℤ_[p]), NormsSupportedOn I τ ∧ ∀ S : OpenSubgroup Y.Q, SurjectsOntoAllLevelsOver I τ S → ∃ O ≤ S, ContainsCharacterBall p (M.CharacterHasAllTails T N O.toSubgroup)
def OfA : Prop := (FreeClassesOnHighLevels → CompleteLayerLemma) ∧ (CompleteNormSupportLemma → CompleteLayerLemma → TwoTowersOverClassLemma → TM → E2 → CircleAuxiliaryStatement₂ → CompleteCurveBoundary → OneCircleForRamifiedLayers) ∧ (OneCircleForRamifiedLayers → CircleConnectingLemma → CompleteOrbitLemma) ∧ (EnoughLayersLemma → CompleteConclusion → CompleteOrbitLemma → M.LC → CompleteCurveLogFormOneZero)
end ProPGrothendieck.CurveTowers.X
