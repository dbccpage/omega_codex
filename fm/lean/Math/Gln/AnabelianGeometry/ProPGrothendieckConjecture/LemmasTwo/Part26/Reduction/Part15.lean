import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (w : AbsoluteValue F ℝ) (u : F)
def NormalizedValueCondition : Prop := IsNonarchimedean w ∧ ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖
def LiesOverDiscBoundary : Prop := NormalizedValueCondition p w ∧ ∀ c : Qb p, w (u - algebraMap _ F c) = max 1 ‖c‖
def LiesOverDiscRadiusGe (r : ℝ) : Prop := NormalizedValueCondition p w ∧ w u ≤ 1 ∧ 0 < r ∧ ∀ c : Qb p, r ≤ w (u - algebraMap _ F c)
def DiscValueCondition : Prop := w u < 1 ∧ ∃ r, LiesOverDiscRadiusGe p w u r
def HasNoPoleOverDisc (a : F) : Prop := ∀ V (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖c‖ ≤ 1 → V.valuation (u - algebraMap _ F c) < 1 → a ∈ V
variable {p}
variable (L : IntermediateField (Qb p) F)
def Bd : Set F := {a ∈ L | HasNoPoleOverDisc p u a ∧ ∀ w, LiesOverDiscBoundary p w u → w a ≤ 1}
def SmallnessTransfers (w' : AbsoluteValue F ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ a ∈ Bd u L, w' a ≤ δ → w a ≤ ε
def DiscFieldCondition : Prop := ∀ w w', DiscValueCondition p w u → DiscValueCondition p w' u → SmallnessTransfers w u L w'
def SubfieldValuesCondition (K : IntermediateField (Qb p) F) (S : Finset (AbsoluteValue F ℝ)) : Prop := ∀ w', NormalizedValueCondition p w' → ((∀ a ∈ K, w' a = w a) ↔ ∃ w'' ∈ S, ∀ a ∈ L, w' a = w'' a)
end
def ForallFunctionFieldWithSubfield (R : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], F → IntermediateField (Qb p) F → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (u : F) (L : IntermediateField (Qb p) F),
  Transcendental (Qb p) u → Algebra.IsAlgebraic (Qb p)⟮u⟯ F → u ∈ L → L.FG → R p F u L
def H1 : Prop := ForallFunctionFieldWithSubfield fun p _ _ _ _ u L => (∀ w, NormalizedValueCondition p w → w u ≤ 1 → ∀ a ∈ Bd u L, w a ≤ 1) ∧ DiscFieldCondition u (Qb p)⟮u⟯
def H2 : Prop := ForallFunctionFieldWithSubfield fun p _ _ _ _ u L => ∀ K ≤ L, ∀ w S, u ∈ K → DiscValueCondition p w u → SubfieldValuesCondition w L K S → (∀ w' ∈ S, NormalizedValueCondition p w' ∧ ∀ w'' ∈ S, SmallnessTransfers w' u L w'') → DiscFieldCondition u K → DiscFieldCondition u L
def H3 : Prop := ForallFunctionFieldWithSubfield fun p _ _ _ _ u L => (∀ V V', IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) V' → V.valuation u < 1 → V'.valuation u < 1 → ∀ a ∈ L, a ∈ V ↔ a ∈ V') → ∃ w, DiscValueCondition p w u ∧ SubfieldValuesCondition w L (Qb p)⟮u⟯ {w}
def H4 : Prop := ForallFunctionFieldWithSubfield fun p _ F _ _ u L => (∃ y ∈ L, Transcendental (Qb p) y ∧ ∀ V V', IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) V' → V.valuation y < 1 → V'.valuation y < 1 → ∀ a ∈ L, a ∈ V ↔ a ∈ V') ∧
  (∀ w y, LiesOverDiscBoundary p w y → ∃ (a b : Qb p), LiesOverDiscBoundary p w (a • u - algebraMap _ F b)) ∧ ∀ w, NormalizedValueCondition p w → ∃ S, SubfieldValuesCondition w L (Qb p)⟮u⟯ S ∧ ∀ w' ∈ S, NormalizedValueCondition p w'
def H6 : Prop := ForallFunctionFieldWithSubfield fun p _ F _ _ u L => ∀ w₁ w₂, DiscValueCondition p w₁ u → DiscValueCondition p w₂ u → ∃ b : Qb p, b ≠ 0 ∧ ∀ N : ℕ, ∃ r : ℝ, ∀ c : Fin N → Qb p, ∃ y ∈ (Qb p)⟮u⟯, DiscValueCondition p w₁ y ∧ DiscValueCondition p w₂ y ∧ DiscFieldCondition y L ∧ (∀ w, w = w₁ ∨ w = w₂ ∨ LiesOverDiscBoundary p w y → LiesOverDiscRadiusGe p w (b • u) r) ∧
  ∀ V (a : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖a‖ ≤ 1 → V.valuation (y - algebraMap _ F a) < 1 → ∃ a' : Qb p, ‖a'‖ ≤ 1 ∧ V.valuation (b • u - algebraMap _ F a') < 1 ∧ ∀ j, r ≤ ‖a' - c j‖
def H5 : Prop := ForallSurfaceTower fun p _ X => ∀ (O O' : OpenSubgroup X.P), ∀ u ∈ fx (Qb p) X.T.af O, O' ≤ O → IsOpenNormalOfPrimePowerIndex p (O'.toSubgroup.subgroupOf O) → DiscFieldCondition u (fx (Qb p) X.T.af O) →
  (∀ l : O.toSubgroup →* Multiplicative (ZMod p), Continuous l → DiscFieldCondition u (fx (Qb p) X.T.af (l.ker.map O.toSubgroup.subtype))) → DiscFieldCondition u (fx (Qb p) X.T.af O')
def RemovingPoles : Prop := ForallSurfaceTower fun p _ X => ∀ (O : OpenSubgroup X.P), ∀ u ∈ fx (Qb p) X.T.af O, Transcendental (Qb p) u → ∃ δ : Polynomial (Qb p), δ ≠ 0 ∧ (∀ V, IsPlaceTrivialOnConstants (Qb p) V → u ∈ V → ∀ a ∈ V, δ.aeval u * X.D a / X.D u ∈ V) ∧ ∀ O' ≤ O, (O'.toSubgroup.subgroupOf O).Normal → ∃ (C : ℝ) (n : ℕ), ∀ (m : ℕ) y,
  y ^ p ^ m ∈ fx (Qb p) X.T.af O' → ∃ φ ∈ fx (Qb p) X.T.af O', HasNoPoleOverDisc p u (δ.aeval u * φ) ∧ ∀ w r, LiesOverDiscRadiusGe p w u r → w (p ^ m * X.D y / y / X.D u - φ) * r ^ n ≤ C / p ^ m
def ForallTowerCharacterData (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), (ℕ → Qb p) → ∀ O : OpenSubgroup X.P, (O.toSubgroup →* Multiplicative ℤ_[p]) → Prop) : Prop := ForallSurfaceTower fun p _ X => ∀ (ζ : ℕ → Qb p) (O : OpenSubgroup X.P) (τ : O.toSubgroup →* Multiplicative ℤ_[p]),
  (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → Continuous τ → R p X ζ O τ
def ZeroFreeDiscExists : Prop := ForallTowerCharacterData fun p _ X ζ O τ => ∀ w₁ w₂ y₁ y₂ ξ, ∀ O₁ ≤ O, LiesOverDiscBoundary p w₁ y₁ → LiesOverDiscBoundary p w₂ y₂ → F.IsLeadApproximation X.T w₂ X.D ζ τ ξ (w₂ ξ) → ∃ u ∈ fx (Qb p) X.T.af O, DiscValueCondition p w₁ u ∧ DiscValueCondition p w₂ u ∧ DiscFieldCondition u (fx (Qb p) X.T.af O₁) ∧ ∀ S, S = {w | w = w₁ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u} →
  ∀ γ > 0, ∃ ω ∈ fx (Qb p) X.T.af O, (∀ a, HasNoPoleOverDisc p u a → HasNoPoleOverDisc p u (X.D a / ω)) ∧ (∀ w ∈ S, F.IsLeadApproximation X.T w X.D ζ τ ω (γ * w ω)) ∧
    ∀ O' ≤ O, ∀ e : O'.toSubgroup →* Multiplicative ℤ_[p], (O'.toSubgroup.subgroupOf O).Normal → Continuous e → ∀ ε > 0, ∃ φ ∈ fx (Qb p) X.T.af O', HasNoPoleOverDisc p u φ ∧ ∀ w ∈ S, F.IsLeadApproximation X.T w X.D ζ e (φ * ω) ε
def InertiaFieldSmooth : Prop := ForallSurfaceTower fun p _ X => ∀ w y, LiesOverDiscBoundary p w y → ∃ I : Subgroup X.P, I = X.TowerInertiaSet w ∧ IsClosed (I : Set X.P) ∧ (∀ U : OpenSubgroup I, ∃ e, U.toSubgroup.index = p ^ e) ∧ X.TowerInertiaSet w ⊆ X.DecompositionSet₂ w ∧
  (∀ w', (∀ a ∈ fx (Qb p) X.T.af ⊤, w' a = w a) → NormalizedValueCondition p w' → ∃ d, ∀ a, w' a = w (X.T.af d a)) ∧ ∃ s ∈ fx (Qb p) X.T.af ⊤, F.IsSmoothWithCoordinate w X.D (fx _ X.T.af I) s
open T.L in
def F1 : Prop := T.L.AW fun p _ Y T v D ζ _ => ∀ (τ : Y.Q →* Multiplicative ℤ_[p]) ξ, Function.Surjective τ → CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ξ (v ξ) → ∃ C : ℝ, ∀ k s, F.IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ k)) s →
  v (p ^ k * D s / ξ) ^ p ^ k ≤ C
open T.L in
def F2 : Prop := ∀ q : ℕ, ∃ γ < (1 : ℝ), T.L.AW fun p _ Y T v D ζ _ => p = q → ∀ (τ : Y.Q →* Multiplicative ℤ_[p]) T₀ e ξ, CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ξ (γ * v ξ) → τ T₀ = ofAdd 1 → IsNormCompatibleFamily τ T₀ e →
  (∃ k d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d) → ∃ φ : ℕ → T.KK, ∀ᶠ k in atTop, φ k ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ CurveTowers.T.L.IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (φ k * ξ / p ^ k) (γ * v (φ k * ξ / p ^ k)) ∧ v (φ (k + 1) ^ p - φ k) ≤ γ * v (φ k)
def IsNormCompatibleClasses {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {O : Subgroup P} (τ : O →* Multiplicative ℤ_[p]) (t : O) (e : ℕ → O → ℤ_[p]) : Prop := τ t = ofAdd 1 ∧ ∀ k, ContinuousOn (e k) (X.E.LevelSubgroupAt τ k) ∧
  (∀ a ∈ X.E.LevelSubgroupAt τ k, ∀ b ∈ X.E.LevelSubgroupAt τ k, e k (a * b) = e k a + e k b) ∧ ∀ d ∈ X.E.LevelSubgroupAt τ (k + 1), e k d = ∑ i ∈ Finset.range p, e (k + 1) ((t ^ (i * p ^ k))⁻¹ * d * t ^ (i * p ^ k))
def RamificationSpreads : Prop := ForallTowerCharacterData fun p _ X ζ O τ => ∀ w₁ w₂ y₁ y₂ (t : O.toSubgroup) e ξ, LiesOverDiscBoundary p w₁ y₁ → LiesOverDiscBoundary p w₂ y₂ → F.IsLeadApproximation X.T w₂ X.D ζ τ ξ (w₂ ξ) → t.1 ∈ X.TowerInertiaSet w₂ → IsNormCompatibleClasses τ t e → (∃ k, ∃ d : O.toSubgroup, d.1 ∈ X.TowerInertiaSet w₁ ∧ τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d) →
  ∀ᶠ k in atTop, ∃ d : O.toSubgroup, d.1 ∈ X.TowerInertiaSet w₂ ∧ τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d
open T.L in
def LastStepIsDerivationSeries : Prop := T.L.AW fun p _ Y T v D ζ _ => ∀ (τ : Y.Q →* Multiplicative ℤ_[p]) T₀, Continuous τ → τ T₀ = ofAdd 1 → ∀ᶠ k in atTop, ∀ ε > 0, ∀ᶠ N in atTop, ∃ γ > 0, ∀ ω ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)), ∀ θ : Module.End (Qb p) T.KK,
  CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ω (γ * v ω) → (∀ a, θ a = p ^ (k + 1) * D a / ω) → ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)),
    v (∑ n ∈ Finset.range N, ((ζ 1 - 1) ^ n / n.factorial) • (descPochhammer ℤ n).aeval θ a - T.af (T₀ ^ p ^ k) a) ≤ ε * v a
def UnramifiedTowersVanish : Prop := ForallTowerCharacterData fun p _ X ζ O τ => ∀ w₂ y₂ (t : O.toSubgroup) e ξ, LiesOverDiscBoundary p w₂ y₂ → F.IsLeadApproximation X.T w₂ X.D ζ τ ξ (w₂ ξ) → t.1 ∈ X.TowerInertiaSet w₂ → IsNormCompatibleClasses τ t e → (∀ w y k (d : O.toSubgroup), LiesOverDiscBoundary p w y → d.1 ∈ X.TowerInertiaSet w → τ d = 1 → (p : ℤ_[p]) ∣ e k d) → ∀ k d, τ d = 1 → (p : ℤ_[p]) ∣ e k d
def TowersLiveOnInertia : Prop := ForallTowerCharacterData fun p _ X ζ O τ => ∀ w y (t : O.toSubgroup) e ξ, LiesOverDiscBoundary p w y → F.IsLeadApproximation X.T w X.D ζ τ ξ (w ξ) → t.1 ∈ X.TowerInertiaSet w → IsNormCompatibleClasses τ t e → (∃ k d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d) → ∀ᶠ k in atTop, ∃ d : O.toSubgroup, d.1 ∈ X.TowerInertiaSet w ∧ τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d
def OfH : Prop := (H1 → H2 ∧ (H4 → H5) ∧ (H2 → H3 → H4 → H6)) ∧ (H1 → H4 → H6 → RemovingPoles → InertiaFieldSmooth → ZeroFreeDiscExists) ∧ (H4 → InertiaFieldSmooth) ∧ (F1 → F2 ∧ LastStepIsDerivationSeries) ∧ (H4 → ZeroFreeDiscExists → InertiaFieldSmooth → F1 → (F2 → RamificationSpreads) ∧ (H5 → LastStepIsDerivationSeries → UnramifiedTowersVanish)) ∧ (RamificationSpreads → UnramifiedTowersVanish → TowersLiveOnInertia)
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
