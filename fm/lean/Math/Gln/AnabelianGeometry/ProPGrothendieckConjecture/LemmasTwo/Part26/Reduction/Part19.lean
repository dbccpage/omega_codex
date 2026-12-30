import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
def HasSingleZeroOn {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (u : F) (L : IntermediateField (Qb p) F) : Prop := ∀ V V', IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) V' → V.valuation u < 1 → V'.valuation u < 1 → ∀ a ∈ L, a ∈ V ↔ a ∈ V'
def G6 : Prop := ForallFunctionFieldWithSubfield fun p _ F _ _ u L => ∀ (S : Finset (AbsoluteValue F ℝ)) (N : ℕ), HasSingleZeroOn u L → (∀ w ∈ S, DiscValueCondition p w u) → ∃ r : ℝ, ∀ c : Fin N → Qb p, ∃ y ∈ (Qb p)⟮u⟯, Transcendental (Qb p) y ∧ (∀ w ∈ S, DiscValueCondition p w y) ∧ DiscFieldCondition y L ∧ (∀ w, w ∈ S ∨ LiesOverDiscBoundary p w y → LiesOverDiscRadiusGe p w u r) ∧
  ∀ V (a : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖a‖ ≤ 1 → V.valuation (y - algebraMap _ F a) < 1 → ∃ a' : Qb p, ‖a'‖ ≤ 1 ∧ V.valuation (u - algebraMap _ F a') < 1 ∧ ∀ j, a' ≠ c j
def G7 : Prop := ForallFunctionFieldWithSubfield fun p _ _ _ _ u L => ∃ y ∈ L, Transcendental (Qb p) y ∧ HasSingleZeroOn y L ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → y ∈ V → u ∈ V
def RadiiStatement : Prop := ForallFunctionFieldWithSubfield fun p _ _ _ _ u L => ∀ y ∈ Bd u L, Transcendental (Qb p) y → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → u ∈ V → y ∈ V) → ∃ (N : ℕ), ∃ μ > (0 : ℝ), ∀ w r, LiesOverDiscRadiusGe p w u r → LiesOverDiscRadiusGe p w y (μ * r ^ N)
def G5 : Prop := ForallSurfaceTower fun p _ X => ∀ (O O₁ O' : OpenSubgroup X.P) w u, O' ≤ O → IsOpenNormalOfPrimePowerIndex p (O'.toSubgroup.subgroupOf O) → DiscFieldCondition u (fx (Qb p) X.T.af O₁) → (∀ d ∈ O, DiscValueCondition p w (X.T.af d u)) →
  (∀ l : O.toSubgroup →* Multiplicative (ZMod p), Continuous l → O₁.toSubgroup ≤ l.ker.map O.toSubgroup.subtype) → ∀ g ∈ O, ∀ ε > 0, ∃ δ > 0, ∀ a, (∀ d ∈ O, X.T.af d a ∈ Bd u (fx (Qb p) X.T.af O')) → w a ≤ δ → w (X.T.af g a) ≤ ε
def ZeroFreeDiscWithParameter : Prop := ForallTowerCharacterData fun p _ X ζ O τ => ∀ w₁ w₂ y₁ y₂ ξ, ∀ O₁ ≤ O, LiesOverDiscBoundary p w₁ y₁ → LiesOverDiscBoundary p w₂ y₂ → F.IsLeadApproximation X.T w₂ X.D ζ τ ξ (w₂ ξ) → ∃ u ∈ fx (Qb p) X.T.af O₁, (∀ d ∈ O, DiscValueCondition p w₁ (X.T.af d u) ∧ DiscValueCondition p w₂ (X.T.af d u)) ∧ DiscFieldCondition u (fx (Qb p) X.T.af O₁) ∧
  ∀ S, S = {w | w = w₁ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u} → ∀ γ > 0, ∃ ω ∈ fx (Qb p) X.T.af O, (∀ a, HasNoPoleOverDisc p u a → HasNoPoleOverDisc p u (X.D a / ω)) ∧ (∀ w ∈ S, F.IsLeadApproximation X.T w X.D ζ τ ω (γ * w ω)) ∧
    ∀ O' ≤ O, ∀ e : O'.toSubgroup →* Multiplicative ℤ_[p], (O'.toSubgroup.subgroupOf O).Normal → Continuous e → ∀ ε > 0, ∃ φ ∈ fx (Qb p) X.T.af O', HasNoPoleOverDisc p u φ ∧ ∀ w ∈ S, F.IsLeadApproximation X.T w X.D ζ e (φ * ω) ε
def OfU : Prop := G5 ∧ G7 ∧ (H1 → RadiiStatement ∧ (H2 → H3 → G6)) ∧ (H1 → H2 → H3 → H4 → G6 → G7 → RadiiStatement → RemovingPoles → InertiaFieldSmooth → DiscPointValues → ZeroCountStableAndBoundedBelow → ZeroFreeDiscWithParameter) ∧ (H4 → ZeroFreeDiscWithParameter → InertiaFieldSmooth → F1 → G5 → LastStepIsDerivationSeries → UnramifiedTowersVanish)
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
