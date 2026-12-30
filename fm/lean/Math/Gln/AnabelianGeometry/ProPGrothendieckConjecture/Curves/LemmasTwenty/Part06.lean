import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
def AN' (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type), (J → AbsoluteValue T.KK ℝ) → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (J → ℝ) → (_ _ : Subgroup Y.Q) → (J → T.KK) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type) [Finite J] (v : J → AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) (r : J → ℝ) (N : Subgroup Y.Q) (U : OpenSubgroup Y.Q) (s : J → _), (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
    N ≤ U.toSubgroup → (N.subgroupOf U.toSubgroup).Normal → EveryKillingClassIsNorm p N U.toSubgroup → (∀ j, IsNonarchimedean (v j) ∧ (∀ c : Qb p, v j (algebraMap _ _ c) = ‖c‖) ∧ 0 < r j ∧ IsSmoothWithCoordinate (v j) D (fx _ T.af U) (s j) ∧ ∀ u ∈ U, ∃ d ∈ DistinguishedElements T (v j), d⁻¹ * u ∈ N) →
    R p Y T J v D ζ r N U.toSubgroup s
def XA' : Prop := AN' fun _ _ _ T _ v D ζ r N U _ => ∀ K ≤ N, ∀ c > 0, ∀ X, X = KillingClassForms T v D ζ r K N U c → 0 ∈ X ∧ ∀ ξ ∈ X, (∀ μ, (∀ j, v j μ ≤ r j ∧ v j (μ - ξ) < c * r j) → μ ∈ X) ∧ ∀ ξ' ∈ X, ξ - ξ' ∈ X
def G2' : Prop := ∀ (q : ℕ), ∀ c₀ < (1 : ℝ), ∃ c < (1 : ℝ), AN' fun p _ _ T _ v D ζ r N U _ => p = q → ∀ ξ ∈ KillingClassForms T v D ζ r N N U c₀, ∀ ξ' ∈ KillingClassForms T v D ζ r N N U c₀,
  ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p - ξ ^ (p - 1) * ξ') ≤ (c * r j) ^ p
def GM' : Prop := ∀ (q a : ℕ), ∀ c₀ < (1 : ℝ), ∃ c < (1 : ℝ), AN' fun p _ _ T _ v D ζ r N U _ => p = q → (∀ j, v j p ≤ c) ∧ ∀ n (ξ : Fin n → Fin (p ^ a) → T.KK), (∀ i k, ξ i k ∈ KillingClassForms T v D ζ r N N U c₀) →
  ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p ^ a - ∑ i, ∏ k, ξ i k) ≤ (c * r j) ^ p ^ a
def M2' : Prop := ∀ (q a : ℕ), ∀ c₀ < (1 : ℝ), ∃ c < (1 : ℝ), AN' fun p _ _ T _ v D ζ r N U s => p = q → ∀ (e : U →* Multiplicative ℤ_[p]) ξ ξ', ∀ y ∈ fx (Qb p) T.af N, y ^ p ^ a ∈ fx (Qb p) T.af U → ξ = p ^ a * D y / y → ClassKillsSubgroup N e →
  (∀ j, v j (D (s j)) ≤ r j ∧ IsLeadApproximation T (v j) D ζ e ξ' (c₀ * r j)) → ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p ^ a - ξ ^ (p ^ a - 1) * ξ') ≤ (c * r j) ^ p ^ a
def OfK' : Prop := (SmoothLayersFormModPower → XA' ∧ (MeanOfTwoForms → M2' ∧ (FormDivisionLemma → G2'))) ∧ (XA' → G2' → GM')
end ProPGrothendieck.CurveTowers.T.K
namespace ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.T.L (IsDiscParameter₂)
def H0' : Prop := ForAllExpansionData fun _ _ _ _ _ v D L s => (∀ W, IsDiscParameter₂ v D L W s → HasIsometricExpansion v L W.A s) ∧ ∀ A, HasIsometricExpansion v L A s → ∃ W, IsDiscParameter₂ v D L W s ∧ ∀ a ∈ A, v a ≤ 1 → a ∈ W.A
def OfH' : Prop := (H0' → OtherParametersLemma) ∧ (K.SmoothLayersFormModPower → H0' → (H1 → DiscOverInertiaField) ∧ UniqueUpToLayer)
end ProPGrothendieck.CurveTowers.T.B
