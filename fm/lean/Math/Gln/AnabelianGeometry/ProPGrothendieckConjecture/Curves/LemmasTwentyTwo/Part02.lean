import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (DistinguishedElements IsModelSubfield CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.W (Lw SubgroupPairCondition₂ HasPowerOrderAt LiesOverCircle HoldsNearBoundary)
open AbsoluteGrothendieck.L0 (Qb)
def ForAllGroupEndomorphisms (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p), (Y.Q →* Y.Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (a b : Fin Y.g → Y.Q) t, IsProPSurfaceGroup p a b → IsRetractionOfRank Y.g t → R p Y t
def ForAllCompleteOrdinaryTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → IntermediateField (Qb p) T.KK → Prop) : Prop :=
  A.P.ForAllCoversWithDerivation fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) (a b : Fin Y.g → Y.Q) t, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsProPSurfaceGroup p a b → T.IsFreeOnPlacesWithGenus Y.g → Gd v D (fx _ T.af ⊤) x → G.HasNoExactRegularForm v D (fx _ T.af ⊤) → IsRetractionOfRank Y.g t → (t.ker : Set Y.Q) = A.P.DistinguishedElements T v →
    R p Y T v D x ζ t (fx _ T.af ⊤)
def HyperellipticLayerLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (a b : Fin Y.g → Y.Q), IsProPSurfaceGroup p a b → T.IsFreeOnPlacesWithGenus Y.g → CentralizerFixesRootsOfUnity T
def HasRamifiedLayersOver {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} (l : Lw Y) (H : Subgroup Y.Q) (I : Set Y.Q) : Prop := (∀ b, SubgroupPairCondition₂ I (H ⊓ B.CharacterLevelSubgroup₂ l.τ b) ⊤) ∧
  ∀ J, J = I ∩ l.τ.ker.map l.U.toSubgroup.subtype → ∀ γ ∈ J, γ ∉ H → ∃ k E, ∃ a ∈ J, B.IsClassKillingSubgroup ⊥ (H ⊓ B.CharacterLevelSubgroup₂ l.τ k) E ∧ a ∈ H.normalCore ∧ E (γ * a * γ⁻¹) ≠ E a
def RamifiedLayersLemma : Prop := ForAllGroupEndomorphisms fun _ _ Y t => ∀ (l : Lw Y) (H : OpenSubgroup Y.Q), l.U = ⊤ → l.τ ≠ 1 → ClassKillsSubgroup t.range l.τ → t.range ≤ H → ∃ H' : OpenSubgroup Y.Q, t.range ≤ H' ∧ ∀ I ≤ t.ker, IsClosed (I : Set Y.Q) → SubgroupPairCondition₂ (I : Set Y.Q) H'.toSubgroup ⊤ → ∀ k, HasRamifiedLayersOver l (H ⊓ B.CharacterLevelSubgroup₂ l.τ k) I
def D0 : Prop := ForAllCompleteOrdinaryTowers fun p _ _ T v D x _ _ L => ∀ W₀ s, IsSpecialFibrePoint₂ p v W₀ → s ∈ ModelLocalRing L x W₀ → IsParameterAt L W₀ s → ∃ W : CurveTowers.T.L.ResidueDisc₂ T.KK, W.W = W₀ ∧ CurveTowers.T.L.IsDiscParameter₂ v D L W s ∧ B.IsUnbranchedOverDisc T ⊥ ⊤ W ∧ HoldsNearBoundary T W s (DistinguishedElements T · ⊆ DistinguishedElements T v) ∧
  ∀ N, IsModelSubfield T N → IsUnramifiedSubfield p v N → x ∈ N → ∀ σ ∈ B.InertialCentralizer T N ∅, σ '' W.A = W.A
def TM : Prop := ForAllCompleteOrdinaryTowers fun p _ _ T v _ x ζ _ _ => ∀ N, IsModelSubfield T N → IsUnramifiedSubfield p v N → x ∈ N → ∀ (n A k : ℕ) (b : Qb p), ¬ p ∣ n → ‖b‖ ^ (n * p ^ A) = ‖ζ (k + 1) - 1‖ →
  ∃ Φ ∈ B.InertialCentralizerPResidual T N ∅, ∃ b' ω, Φ (algebraMap _ _ b) = algebraMap _ _ b' ∧ IsPrimitiveRoot ω n ∧ ‖b' / b - ω‖ < 1
section
variable {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (W : CurveTowers.T.L.ResidueDisc₂ T.KK) (s : T.KK) (l : Lw Y) (m : T.KK)
def ClassHasNonvanishingForm : Prop := l.U = ⊤ ∧ l.K = ⊥ ∧ m ∈ fx (Qb p) T.af ⊤ ∧ IsLeadApproximation T v D ζ l.τ m 1 ∧ W.valuation (m / D s) = 1
def ClassWithTowersDerivativeOrder (V : OpenSubgroup Y.Q) (i : ℕ) : Prop := DistinguishedElements T v ⊆ V ∧ ∃ (e₀ : V.toSubgroup →* Multiplicative ℤ_[p]) (m' : _), m' ∈ fx (Qb p) T.af V ∧ IsLeadApproximation T v D ζ e₀ m' 1 ∧ m' / m ∈ W.W ∧ W.valuation (D (m' / m) / (s ^ i * D s)) = 1 ∧
  ∀ d : l.U.toSubgroup, l.τ d = ofAdd 1 → d.1 ∈ V → ∃ e w, l.IsNormCompatibleCuspidalFamily V d e w ∧ ∀ c, (e₀ c).toAdd = e 0 c
end
def ForAllHyperellipticDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : A.P.Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → IntermediateField (Qb p) T.KK → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  ForAllCompleteOrdinaryTowers fun p _ Y T v D _ ζ t L => ∀ W s, CurveTowers.T.L.IsDiscParameter₂ v D L W s → B.IsUnbranchedOverDisc T ⊥ ⊤ W → R p Y T v D ζ t L W s
def TwoTowersLemma : Prop := ForAllHyperellipticDiscData fun _ _ _ T v D ζ t L W s => IsCanonicalMapRamifiedAt v D L W.W s → ∃ l m, ClassHasNonvanishingForm T v D ζ W s l m ∧ ClassKillsSubgroup t.range l.τ ∧ ClassWithTowersDerivativeOrder T v D ζ W s l m ⊤ 1 ∧ ∃ V, ClassWithTowersDerivativeOrder T v D ζ W s l m V 0
def E2 : Prop := ForAllHyperellipticDiscData fun p _ _ T v D ζ _ L W s => ∀ l m V, ClassHasNonvanishingForm T v D ζ W s l m → ClassWithTowersDerivativeOrder T v D ζ W s l m V 0 → ∀ k ≥ 2, ∃ (e : B.CharacterLevelSubgroup₂ l.τ k →* Multiplicative ℤ_[p]) (ξ : _), IsLeadApproximation T v D ζ e ξ (v ξ) ∧ v ξ = ‖ζ k - 1‖ ∧ HasPowerOrderAt T v D L W s ξ k 0
def NonvanishingLeadingTermConstant : Prop := ForAllHyperellipticDiscData fun p _ _ T v D ζ _ L W s => ∀ l m k (e : B.CharacterLevelSubgroup₂ l.τ k →* Multiplicative ℤ_[p]) ξ C, ClassHasNonvanishingForm T v D ζ W s l m → IsLeadApproximation T v D ζ e ξ (v ξ) → HasPowerOrderAt T v D L W s ξ C 0 →
  ∃ κ : Qb p, ‖κ‖ = v ξ ∧ ∀ (ϖ : Qb p) w, ϖ ≠ 0 → ‖ϖ‖ < 1 → LiesOverCircle T W s ‖ϖ‖ w → IsLeadApproximation T w D ζ e (κ • D s) (‖κ‖ * w (D s))
section
variable {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (l : Lw Y) (N : Subfield T.KK) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ ϱ : ℕ → Qb p) (X : T.KK) (n : ℕ) (H : OpenSubgroup Y.Q)
def HyperellipticCircleCondition : Prop := D X = 1 ∧ v X = 1 ∧ ‖ϱ 0‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ p ^ 3 ∧ (∀ k, ϱ (k + 1) ^ p = ϱ k ∧ ∃ y, Km T ζ l.τ k y ∧ v (y ^ p ^ k - 1 - ϱ 0 • X) < ‖ϱ 0‖) ∧
  ∃ (t : l.U.toSubgroup) (e w : _) (e' : (⊤ : OpenSubgroup Y.Q).toSubgroup →* Multiplicative ℤ_[p]), t.1 ∈ A.P.DistinguishedElements T v ∧ l.τ t = ofAdd 1 ∧ l.IsNormCompatibleCuspidalFamily ⊤ t e w ∧ (∀ d, (e' d).toAdd = e 0 d) ∧ ∃ m₀ ∈ fx (Qb p) T.af ⊤, ∃ m₁ ∈ fx (Qb p) T.af ⊤,
    ∃ (c₀ c : Qb p) (r : ℝ), ‖c₀‖ ≤ 1 ∧ ‖c‖ = 1 ∧ r < ‖ϱ 0‖ ^ 4 ∧ IsLeadApproximation T v D ζ l.τ (ϱ 0 • m₀) r ∧ IsLeadApproximation T v D ζ e' m₁ r ∧ v (m₁ / m₀ - algebraMap _ _ c₀ - (c * ϱ 0 ^ 3) • X ^ 2) < ‖ϱ 0‖ ^ 3
def HyperellipticDiscCondition : Prop := ∃ (W : CurveTowers.T.L.ResidueDisc₂ T.KK) (c : Qb p), CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af l.U) W (X - 1) ∧ B.IsUnbranchedOverDisc T l.K l.U W ∧ c ≠ 0 ∧ (∃ Φ ∈ B.InertialCentralizerPResidual T N ∅, ∃ b' ω, Φ (algebraMap _ _ c) = algebraMap _ _ b' ∧ IsPrimitiveRoot ω n ∧ ‖b' / c - ω‖ < 1) ∧
  ∀ σ ∈ B.InertialCentralizer T N ∅, σ (c • X) = c • X ∧ (∀ a ∈ fx (Qb p) T.af l.U, v (σ a) = v a) ∧ (σ X = X → σ '' W.A = W.A)
def HyperellipticLeadCondition : Prop := ∃ (e : H.toSubgroup →* Multiplicative ℤ_[p]) (c : Qb p) (ξ : T.KK) (A : ℕ), ‖c‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖c‖ ^ 8 ∧ IsLeadApproximation T v D ζ e (c • ξ) ‖c‖ ∧ v (ξ - (X ^ n - 1) ^ p ^ A) < 1 ∧ n * p ^ A = 2 * Y.g - 2
def HyperellipticModelCondition : Prop := ∃ (l : Lw Y) (v : AbsoluteValue T.KK ℝ) (D : _) (ζ ϱ : ℕ → Qb p) (X : _) (n : ℕ), l.U = ⊤ ∧ l.K = ⊥ ∧ IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) ∧
  IsSmoothWithCoordinate v D (fx _ T.af ⊤) X ∧ ¬ p ∣ n ∧ HasRamifiedLayersOver l H (A.P.DistinguishedElements T v) ∧ HyperellipticCircleCondition T l v D ζ ϱ X ∧ HyperellipticDiscCondition T l N v D X n ∧ HyperellipticLeadCondition T v D ζ X n H
end
def TwoTowerLeadingTermExists : Prop := ForAllCompleteOrdinaryTowers fun p _ Y T v D x ζ t L => ∀ N W s (H : OpenSubgroup Y.Q) (e : H.toSubgroup →* Multiplicative ℤ_[p]), ∀ θ ∈ L, IsModelSubfield T N → IsUnramifiedSubfield p v N → x ∈ N → s ∈ N → IsSpecialFibrePoint₂ p v W → s ∈ ModelLocalRing L x W → IsParameterAt L W s → IsCanonicalMapRamifiedAt v D L W s →
  W.valuation (θ / D s) = W.valuation s ^ (2 * Y.g - 2) → t.range ≤ H → IsLeadApproximation T v D ζ e θ 1 → ∃ H' ≤ H, HyperellipticModelCondition T N H'
def TwoTowerConnectingLemma : Prop := B.ForAllTowersWithSubfield fun p _ Y T N => CentralizerFixesRootsOfUnity T → 2 ≤ Y.g → (∀ O : OpenSubgroup Y.Q, Y.nn O.toSubgroup = O.toSubgroup.index * (2 * Y.g - 2)) → ∀ H, HyperellipticModelCondition T N H → ∃ O ≤ H, ContainsCharacterBall p (A.P.CoverCharacterCondition T N O.toSubgroup)
def OfA : Prop := (B.InertialCentralizerLemma → W.C1 → W.PassageToBoundary → W.RootsOnDisc → D0 ∧ NonvanishingLeadingTermConstant ∧ (RamifiedLayersLemma → D0 → TM → TwoTowersLemma → E2 → NonvanishingLeadingTermConstant → TwoTowerLeadingTermExists)) ∧ (TowerFrameLemma → S.ConstantFormsAreLeadingTerms → F.LeadingTermsFormGroup₂ → HyperellipticLayerLemma → TwoTowerLeadingTermExists → TwoTowerConnectingLemma → HyperellipticOrbitLemma)
end ProPGrothendieck.CurveTowers.V
