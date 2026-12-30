import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
def ZeroOfOrderPrimeToP : Prop := A1 fun p g _ _ _ _ d _ K => 2 < p → 2 ≤ g → ∀ M, FormGroupEmbedsCurve d K M → ∃ m ∈ M, m ≠ 0 ∧ ∃ V, ¬ (p : ℤ) ∣ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V m + K V
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
def EF' : Prop := ForallTowerResidueData fun p _ X _ _ ρ ζ V => ∀ Λ M L, FormsEmbedSpecialFibre X ρ ζ V.toSubgroup Λ → M = LatticeFormSet X ζ V.toSubgroup Λ → L = fx (Qb p) X.T.af V.toSubgroup → (∀ m ∈ M, IsSectionOfDegree X V.toSubgroup 1 m) ∧ ∃ (W s : _) (n : ℕ), IsSpecialFibrePoint₂ p X.v W ∧ IsParameterAt L W s ∧ ¬ p ∣ n ∧
  (∃ m ∈ M, W.valuation (m / X.D s) = W.valuation s ^ n) ∧ ∀ W' s', IsSpecialFibrePoint₂ p X.v W' → IsParameterAt L W' s' → ∃ m ∈ M, ∃ m' ∈ M, W.valuation (m / X.D s) = 1 ∧ W'.valuation (m / X.D s') = 1 ∧ W'.valuation (X.D (m' / m) / X.D s') = 1
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ LocalGaloisTower)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt NormsSupportedOn)
open ProPGrothendieck.CurveTowers.R (PadicElementCondition)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (ζ : ℕ → Qb p) (N : Subfield X.T.KK) (Φ : RingAut X.T.KK) (c : MulAut X.P) (H : OpenSubgroup X.P) (M : ℕ)
def AuxiliaryReductionStatement₂ : Prop := ∃ (H₀ U V : OpenSubgroup X.P) (W : _) (s : _) (τ : X.P →* Multiplicative ℤ_[p]) (t : _) (m : Fin 3 → _) (𝓃 : ℕ), ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ H ∧ H₀ ≤ V ∧ (∀ d ∈ H₀, c d ∈ H₀) ∧ DiscLayerCondition X X.v X.D N U H₀ W s ∧ s ∈ N ∧ (∃ W₀, IsDiscParameter₂ X.v X.D (fx _ X.T.af ⊤) W₀ s ∧ W₀.A ≤ W.A ∧ Φ '' W₀.A = W₀.A) ∧ ¬ p ∣ V.toSubgroup.index * M * 𝓃 ∧
  V.toSubgroup.Normal ∧ (∀ d ∈ V, c d ∈ V) ∧ (∀ k, SetSubgroupPairCondition (X.TowerInertiaSet X.v) (H ⊓ LevelSubgroupAt τ k) V) ∧ (∀ i, m i ∈ fx (Qb p) X.T.af ⊤ ∧ m i / X.D s ∈ W.W ∧ ClassWithFormAndTowers₂ X X.v X.D ζ τ t (m i) 1) ∧ ClassHasFormWithBound X X.v X.D ζ ⊤ (toAdd ∘ τ) (m 0) 1 ∧ W.valuation (m 0 / X.D s) = 1 ∧
  W.valuation (m 1 / X.D s) = W.valuation s ^ 𝓃 ∧ W.valuation (X.D (m 2 / m 0) / X.D s) = 1 ∧ ∃ (E : _) (ξ : _) (C : ℕ) (κ : Qb p), ∃ h ∈ fx (Qb p) X.T.af U, IsFixedClass c H E ∧ ClassHasFormWithBound X X.v X.D ζ H E ξ (X.v ξ) ∧ X.v ξ ≤ 1 ∧ (p : ℝ)⁻¹ < X.v ξ ^ (8 * p) ∧
    W.valuation (h - 1) < 1 ∧ X.v (ξ ^ p ^ C - κ • (h * (s ^ (2 * X.g - 2) * X.D s) ^ p ^ C)) < ‖κ‖ ∧ ∀ ρ < X.v ξ, ∃ k ≥ 2, ∃ J, J ≡ 1 [MOD p - 1] ∧ ρ < ‖ζ k - 1‖ ^ J ∧ ‖ζ k - 1‖ ^ J < X.v ξ ∧
      ∀ b : Qb p, ‖b‖ ^ (2 * X.g - 2) * X.v ξ = ‖ζ k - 1‖ ^ J → RotatesByRootOfOrder X Φ b (V.toSubgroup.index * M)
def Mb' : Prop := ∃ (w : _) (D : _) (ϱ : ℕ → Qb p) (S : _) (τ : X.P →* Multiplicative ℤ_[p]) (I : Subgroup X.P) (b c₀ c₁ : Qb p) (ν 𝓃 C : ℕ) (E : _) (ξ : _) (H₀ : OpenSubgroup X.P), I = X.TowerInertiaSet w ∧ ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ H ∧ (∀ d ∈ H₀, c d ∈ H₀) ∧ IsCircleWithCoordinate X w D N Φ H₀ S b (ν * M) ∧ Continuous τ ∧ ¬ p ∣ 𝓃 ∧
  ‖ϱ 0‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ (p ^ 3 * (𝓃 + 1)) ∧ (∀ k, ϱ (k + 1) ^ p = ϱ k ∧ (∃ y, Km X.T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ w (y ^ p ^ k - 1 - ϱ 0 • S) < ‖ϱ 0‖) ∧
    (H.toSubgroup ⊓ LevelSubgroupAt τ k).index = ν * (H.toSubgroup ⊓ LevelSubgroupAt τ k).relIndex I) ∧ (∃ t ∈ I, ClassWithFormAndTowers₂ X w D ζ τ t ((c₁ * ϱ 0 ^ (𝓃 + 1)) • S ^ 𝓃) (‖ϱ 0‖ ^ (𝓃 + 1))) ∧ ‖c₁‖ = 1 ∧ FixedClassesDetectConjugation c τ I H ∧
  IsFixedClass c H E ∧ ‖c₀‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖c₀‖ ^ 8 ∧ RotatesByRootOfOrder X Φ (c₀ / b) 1 ∧ ClassHasFormWithBound X w D ζ H E (c₀ • ξ) ‖c₀‖ ∧ w (ξ ^ p ^ C - (S ^ (2 * X.g - 2) - 1) ^ p ^ C) < 1
end
def CR' : Prop := ForallTowerAutomorphismLayerData fun _ _ X ζ N Φ c H => ∀ M, AuxiliaryReductionStatement₂ X ζ N Φ c H M → ∃ H' ≤ H, Mb' X ζ N Φ c H' M
def BR' : Prop := ForallTowerAutomorphismLayerData fun p _ X ζ N Φ c H => ∀ M u, 2 * X.g - 2 = M * p ^ u → (∀ n ≠ 0, ¬ p ∣ n → ∃ b, RotatesByRootOfOrder X Φ b n) → Mb' X ζ N Φ c H M → ∃ O ≤ H, IsBallOfFixedClasses X c O.toSubgroup (ClassWithTowersOverLayerForm X N · (O.toSubgroup.index * (2 * X.g - 2)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open AbsoluteGrothendieck.L0 (Qb)
def E1' : Prop := ForallTowerWithRoots fun p _ X ζ => ∀ (k : Type) [Field k] (ρ : Qb p → k) K N₁ N Λ L, L = fx (Qb p) X.T.af ⊤ → CurvesPositiveChar.IsConstantResidueMap ρ → GoodReductionTowerFrames.ResidueConstantsCondition X K → X.IsModelOverPadicField N → N₁ ≤ N → GoodReductionTowerFrames.IsLogarithmicClassLattice X (ζ 1) K N₁ ⊤ Λ → GoodReductionTowerFrames.FormsEmbedSpecialFibre X ρ (ζ 1) ⊤ Λ →
  ∃ (N₀ : Subgroup X.P) (W : T.L.ResidueDisc₂ X.T.KK) (s : _) (n 𝓃 : ℕ) (τ : Fin (n + 1) → X.P →* Multiplicative ℤ_[p]) (m : _ → _) (g : _ → ℕ → _) (t m₁ : _), ∃ γ < (1 : ℝ), GoodReductionTowerFrames.QuotientIsFreeProP p (N₀.subgroupOf ⊤) ∧ GoodReductionTowerFrames.IsClassesKilling (N₀.subgroupOf ⊤) Λ ∧ SetSubgroupPairCondition (X.TowerInertiaSet X.v ∩ K) N₀ ⊤ ∧
    s ∈ W.A ∧ IsSpecialFibrePoint₂ p X.v W.W ∧ IsParameterAt L W.W s ∧ W.A = ModelLocalRing L X.x W.W ∧ X.v (X.D s) = 1 ∧ SomeSystemIsCoordinate X m (g · 0) ∧ (∀ i, IsTowerOfRatios X ζ N₀ (τ i) (m i) γ (g i) ∧ ClassHasFormWithBound X X.v X.D ζ ⊤ (toAdd ∘ τ i) (m i) 1 ∧ W.valuation (m i / X.D s) = 1) ∧ W.valuation (X.D (g 0 0) / X.D s) = 1 ∧
    ¬ p ∣ 𝓃 ∧ m₁ ∈ L ∧ W.valuation (m₁ / X.D s) = W.valuation s ^ 𝓃 ∧ (∀ a ∈ ({m 0, m₁, m 0 * g 0 0} : Set _), B.ClassWithFormAndTowers₂ X X.v X.D ζ (τ 0) t a 1) ∧ ∃ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index ∧ derivedSeries X.P 1 ≤ V.toSubgroup ∧
      ∀ᶠ a in atTop, ∃ (χ : X.P →* Qb p) (y : _), χ.ker = V.toSubgroup ∧ (∀ d, X.T.af d y = χ d • y) ∧ GoodReductionTowerFrames.IsSectionOfDegree X V.toSubgroup (p ^ a) y ∧ W.valuation (y / (s ^ (2 * X.g - 2) * X.D s) ^ p ^ a) = 1
def ME' : Prop := ForallTowerWithRoots fun p _ X ζ => ∀ (k : Type) [Field k] (ρ : Qb p → k) K N₁ N Λ (M u : ℕ), CurvesPositiveChar.IsConstantResidueMap ρ → 2 * X.g - 2 = M * p ^ u → ¬ p ∣ M → GoodReductionTowerFrames.ResidueConstantsCondition X K → X.IsModelOverPadicField N → N₁ ≤ N → GoodReductionTowerFrames.IsLogarithmicClassLattice X (ζ 1) K N₁ ⊤ Λ → GoodReductionTowerFrames.FormsEmbedSpecialFibre X ρ (ζ 1) ⊤ Λ →
  ∃ N' ≥ N, ∃ Φ c, IsTameInertialTrivialOnProP X N' Φ c ∧ (∀ n ≠ 0, ¬ p ∣ n → ∃ b, RotatesByRootOfOrder X Φ b n) ∧ ∀ S : OpenSubgroup X.P, K ≤ S → SetSubgroupPairCondition (X.TowerInertiaSet X.v) S.toSubgroup ⊤ → ∃ H ≤ S, (∀ d ∈ H, c d ∈ H) ∧ B.AuxiliaryReductionStatement₂ X ζ N' Φ c H M
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
