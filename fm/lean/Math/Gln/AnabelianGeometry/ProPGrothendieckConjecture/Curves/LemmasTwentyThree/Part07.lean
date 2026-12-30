import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
def ForAllSizedLeadData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → (_ _ : Subgroup Y.Q) → (ℝ → Set T.KK) → Prop) : Prop :=
  A.P.ForAllCoversWithEndomorphism fun p _ Y T v D ζ t => ∀ (B : OpenSubgroup Y.Q) (K : Subgroup Y.Q) (U : OpenNormalSubgroup Y.Q), K ⊔ t.range ≤ B → (K.subgroupOf B.toSubgroup).Normal → K ≤ t.ker → EveryKillingClassIsNorm p K B → t.ker ≤ U.toSubgroup → R p Y T v D ζ t K U.toSubgroup (LeadsOfSize T v D ζ (K ⊔ t.range ⊓ U.toSubgroup))
def LeadsFormGroups : Prop := ForAllSizedLeadData fun p _ _ T v D ζ t K U X => ∀ ρ > 0, 0 ∈ X ρ ∧ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K (K ⊔ t.range ⊓ U) ⊤ 1 ⊆ X ρ ∧ ∀ ξ, (ξ ∈ X ρ ↔ p * ξ ∈ X (ρ / p)) ∧ (ξ ∈ X ρ →
  (∀ μ, v (μ - ξ) < ρ → μ ∈ X ρ) ∧ (∀ ξ' ∈ X ρ, ξ - ξ' ∈ X ρ) ∧ ∑ᶠ q : t.range ⧸ U.subgroupOf t.range, T.af q.out ξ ∈ LeadsOfSize T v D ζ (K ⊔ t.range) ρ)
def MeansOfNearSizes : Prop := ∀ q : ℕ, ∃ c > (1 : ℝ), ForAllSizedLeadData fun p _ _ T v _ _ _ _ _ X => p = q → ∀ (a : ℕ) (ξ : Fin (p ^ a) → T.KK) (ρ : _ → ℝ) (ρ' : ℝ), 0 < ρ' → ρ' ^ p ^ a = ∏ i, ρ i → (∀ i, c⁻¹ ≤ ρ i ∧ ρ i ≤ c ∧ ξ i ∈ X (ρ i)) →
  ∃ μ ∈ X ρ', v (μ ^ p ^ a - ∏ i, ξ i) < ∏ i, ρ i
def SizedCircleLeadLemma : Prop := ∀ q : ℕ, ∃ c₀ > (1 : ℝ), ForAllCuspidalDiscData fun p _ Y T v D ζ U L W s => p = q → ∀ K (O : OpenSubgroup Y.Q) (ξ : Fin 3 → T.KK) (C M g : ℕ) (ρ : ℝ), v (D s) = 1 → O.toSubgroup ≤ U → K ≤ O.toSubgroup → (∀ H ≤ O, K ≤ H.toSubgroup → SubgroupPairCondition₂ (DistinguishedElements T v) H.toSubgroup U ∧ Fr K H U) →
  (∀ i, ξ i ∈ LeadsOfSize T v D ζ K (v (ξ i)) ∧ HasPowerOrderAt T v D L W s (ξ i) C (if i = 2 then -g else M - g)) → v (ξ 2) = v (ξ 0) → v (ξ 1) = ρ * v (ξ 0) → 1 < ρ → ρ ≤ c₀ → M ≠ 0 → ∀ᶠ i in atTop, ∃ ϖ c : Qb p, ‖ϖ‖ ^ (M * p ^ i) * ρ ^ p ^ C = 1 ∧
    ‖c‖ ^ p ^ C * ‖ϖ‖ ^ g = (v (ξ 0) * ‖ϖ‖) ^ p ^ C ∧ ∀ w X, LiesOverCircle T W s ‖ϖ‖ w → ϖ • X = s → ∃ H ≤ O, ∃ (e : H.toSubgroup →* _) (μ : _), ClassKillsSubgroup K e ∧ (∀ U' ≥ O, ∀ τ : U'.toSubgroup →* _, ClassKillsSubgroup K τ → ∀ b, SubgroupPairCondition₂ (DistinguishedElements T w) (H ⊓ B.CharacterLevelSubgroup₂ τ b) U) ∧
      IsLeadApproximation T w ((D X)⁻¹ • D) ζ e (c • μ) ‖c‖ ∧ w (μ ^ p ^ (C + i) * X ^ (g * p ^ i) - (X ^ (M * p ^ i) - 1)) < 1
def OfZ : Prop := (K.SmoothLayersFormModPower → A.P.OrdinaryKummerFormExists → LeadsFormGroups ∧ (K.MeanOfTwoForms → K.FormDivisionLemma → LeadsFormGroups → MeansOfNearSizes)) ∧ (LeadsFormGroups → LeadingTermsFormGroups) ∧ (MeansOfNearSizes → MeansOfUnequalSizes) ∧ (SizedCircleLeadLemma → CuspidalCircleLeadLemma)
end ProPGrothendieck.CurveTowers.W
