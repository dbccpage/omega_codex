import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ LocalGaloisTower)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt NormsSupportedOn)
open ProPGrothendieck.CurveTowers.R (PadicElementCondition)
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
def ProPQuotientKernel (U : Subgroup P) : Subgroup P := (sInf {O : Subgroup U | IsOpenNormalOfPrimePowerIndex p O}).map U.subtype
def SetSubgroupPairCondition (I : Set P) (H V : Subgroup P) : Prop := H ≤ V ∧ ∀ u ∈ V, ∃ d ∈ I, u * d⁻¹ ∈ H
variable {p}
def IsFixedClass (c : MulAut P) (H : Subgroup P) (E : P → ℤ_[p]) : Prop := ContinuousOn E H ∧ ∀ a ∈ H, c a ∈ H ∧ E (c a) = E a ∧ ∀ b ∈ H, E (a * b) = E a + E b
def FixedClassesDetectConjugation (c : MulAut P) (τ : P →* Multiplicative ℤ_[p]) (I : Set P) (H : Subgroup P) : Prop := ∀ γ ∈ I, τ γ = 1 → γ ∉ H → ∃ (k : ℕ) (E : P → ℤ_[p]), ∃ a ∈ I, IsFixedClass c (H ⊓ LevelSubgroupAt τ k) E ∧ τ a = 1 ∧ a ∈ H.normalCore ∧ E (γ * a * γ⁻¹) ≠ E a
end
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (w : AbsoluteValue X.T.KK ℝ) (D : Derivation (Qb p) X.T.KK X.T.KK) (ζ : ℕ → Qb p) (N : Subfield X.T.KK) (Φ : RingAut X.T.KK) (c : MulAut X.P)
structure LayerProPTower (U : Subgroup X.P) where
  Y : A.P.Su p
  T : BranchedGaloisCover (Qb p) Y.Q
  r : U →* Y.Q
  ι : T.KK →ₐ[Qb p] X.T.KK
  ok : Continuous r ∧ Function.Surjective r ∧ r.ker.map U.subtype = ProPQuotientKernel p U ∧ ι.fieldRange = fx (Qb p) X.T.af (ProPQuotientKernel p U) ∧ (∀ d a, ι (T.af (r d) a) = X.T.af d (ι a)) ∧ T.IsFreeOnPlacesWithGenus Y.g ∧ A.P.CentralizerFixesRootsOfUnity T ∧ ∃ a b : Fin Y.g → Y.Q, IsProPSurfaceGroup p a b
def ClassHasFormWithBound (H : Subgroup X.P) (E : X.P → ℤ_[p]) (ξ : X.T.KK) (ρ : ℝ) : Prop := ∃ e : H →* Multiplicative ℤ_[p], (∀ d, (e d).toAdd = E d) ∧ IsLeadApproximation X.T w D ζ e ξ ρ
def IsTameInertialTrivialOnProP : Prop := X.IsModelOverPadicField N ∧ X.ActsWithOrderPrimeToP N Φ c ∧ (∀ a : Qb p, PadicElementCondition a → Φ (algebraMap _ _ a) = algebraMap _ _ a) ∧ ∀ d, c d * d⁻¹ ∈ ProPQuotientKernel p ⊤
def RotatesByRootOfOrder (b : Qb p) (n : ℕ) : Prop := ∃ b' ω : Qb p, Φ (algebraMap _ _ b) = algebraMap _ _ b' ∧ IsPrimitiveRoot ω n ∧ ‖b' / b - ω‖ < 1
def DiscLayerCondition (U : OpenSubgroup X.P) (H : Subgroup X.P) (W : ResidueDisc₂ X.T.KK) (s : X.T.KK) : Prop := X.TowerInertiaSet w ⊆ U ∧ H.normalCore ≤ U ∧ IsOpenNormalOfPrimePowerIndex p (H.normalCore.subgroupOf U) ∧ IsSmoothWithCoordinate w D (fx _ X.T.af U) s ∧ IsDiscParameter₂ w D (fx _ X.T.af U) W s ∧
  ∃ B : Finset X.T.KK, ∀ σ : X.T.KK ≃ₐ[N] X.T.KK, (∀ a ∈ B, σ a = a) → σ '' W.A = W.A ∧ ∀ a ∈ fx (Qb p) X.T.af U, w (σ a) = w a
variable (τ : X.P →* Multiplicative ℤ_[p])
def ClassWithFormAndTowers₂ (t : X.P) (m : X.T.KK) (ρ : ℝ) : Prop := ∃ e, T1.H.IsNormCompatibleClasses (τ.comp (⊤ : Subgroup _).subtype) ⟨t, trivial⟩ e ∧ ClassHasFormWithBound X w D ζ ⊤ (fun d => e 0 ⟨d, trivial⟩) m ρ
variable (H : OpenSubgroup X.P)
def E0 : Prop := ∃ (H₀ U V : OpenSubgroup X.P) (W : _) (s : _) (τ : X.P →* Multiplicative ℤ_[p]) (t : _) (m : Fin 3 → _) (𝓃 : ℕ), ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ H ∧ H₀ ≤ V ∧ (∀ d ∈ H₀, c d ∈ H₀) ∧ DiscLayerCondition X X.v X.D N U H₀ W s ∧ s ∈ N ∧ (∃ W₀, IsDiscParameter₂ X.v X.D (fx _ X.T.af ⊤) W₀ s ∧ W₀.A ≤ W.A ∧ Φ '' W₀.A = W₀.A) ∧ ¬ p ∣ V.toSubgroup.index * (2 * X.g - 2) * 𝓃 ∧
  V.toSubgroup.Normal ∧ (∀ d ∈ V, c d ∈ V) ∧ (∀ k, SetSubgroupPairCondition (X.TowerInertiaSet X.v) (H ⊓ LevelSubgroupAt τ k) V) ∧ (∀ i, m i ∈ fx (Qb p) X.T.af ⊤ ∧ m i / X.D s ∈ W.W ∧ ClassWithFormAndTowers₂ X X.v X.D ζ τ t (m i) 1) ∧ ClassHasFormWithBound X X.v X.D ζ ⊤ (toAdd ∘ τ) (m 0) 1 ∧ W.valuation (m 0 / X.D s) = 1 ∧
  W.valuation (m 1 / X.D s) = W.valuation s ^ 𝓃 ∧ W.valuation (X.D (m 2 / m 0) / X.D s) = 1 ∧ ∃ (E : _) (ξ : _) (C : ℕ) (κ : Qb p), ∃ h ∈ fx (Qb p) X.T.af U, IsFixedClass c H E ∧ ClassHasFormWithBound X X.v X.D ζ H E ξ (X.v ξ) ∧ X.v ξ ≤ 1 ∧ (p : ℝ)⁻¹ < X.v ξ ^ (8 * p) ∧
    W.valuation (h - 1) < 1 ∧ X.v (ξ ^ p ^ C - κ • (h * (s ^ (2 * X.g - 2) * X.D s) ^ p ^ C)) < ‖κ‖ ∧ ∀ ρ < X.v ξ, ∃ k ≥ 2, ∃ J, J ≡ 1 [MOD p - 1] ∧ ρ < ‖ζ k - 1‖ ^ J ∧ ‖ζ k - 1‖ ^ J < X.v ξ ∧
      ∀ b : Qb p, ‖b‖ ^ (2 * X.g - 2) * X.v ξ = ‖ζ k - 1‖ ^ J → RotatesByRootOfOrder X Φ b (V.toSubgroup.index * (2 * X.g - 2))
def IsCircleWithCoordinate (S : X.T.KK) (b : Qb p) (n : ℕ) : Prop := T1.H.LiesOverDiscBoundary p w S ∧ D S = 1 ∧ ¬ p ∣ n ∧ b • S ∈ N ∧ RotatesByRootOfOrder X Φ b n ∧ (∀ a ∈ fx (Qb p) X.T.af ⊤, w (Φ a) = w a) ∧ ∃ U W, DiscLayerCondition X w D N U H W (S - 1)
def TowerCircleCondition : Prop := ∃ (w : _) (D : _) (ϱ : ℕ → Qb p) (S : _) (τ : X.P →* Multiplicative ℤ_[p]) (I : Subgroup X.P) (b c₀ c₁ : Qb p) (ν 𝓃 C : ℕ) (E : _) (ξ : _) (H₀ : OpenSubgroup X.P), I = X.TowerInertiaSet w ∧ ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ H ∧ (∀ d ∈ H₀, c d ∈ H₀) ∧ IsCircleWithCoordinate X w D N Φ H₀ S b (ν * (2 * X.g - 2)) ∧ Continuous τ ∧ ¬ p ∣ 𝓃 ∧
  ‖ϱ 0‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ (p ^ 3 * (𝓃 + 1)) ∧ (∀ k, ϱ (k + 1) ^ p = ϱ k ∧ (∃ y, Km X.T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ w (y ^ p ^ k - 1 - ϱ 0 • S) < ‖ϱ 0‖) ∧
    (H.toSubgroup ⊓ LevelSubgroupAt τ k).index = ν * (H.toSubgroup ⊓ LevelSubgroupAt τ k).relIndex I) ∧ (∃ t ∈ I, ClassWithFormAndTowers₂ X w D ζ τ t ((c₁ * ϱ 0 ^ (𝓃 + 1)) • S ^ 𝓃) (‖ϱ 0‖ ^ (𝓃 + 1))) ∧ ‖c₁‖ = 1 ∧ FixedClassesDetectConjugation c τ I H ∧
  IsFixedClass c H E ∧ ‖c₀‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖c₀‖ ^ 8 ∧ RotatesByRootOfOrder X Φ (c₀ / b) 1 ∧ ClassHasFormWithBound X w D ζ H E (c₀ • ξ) ‖c₀‖ ∧ w (ξ ^ p ^ C - (S ^ (2 * X.g - 2) - 1) ^ p ^ C) < 1
def InertialCentralizingMaps (K : Subgroup X.P) (B : Set (Qb p)) : Set (RingAut X.T.KK) := {σ | (∀ a ∈ N, σ a = a) ∧ (∀ a, a ∈ B ∨ PadicElementCondition a → σ (algebraMap _ _ a) = algebraMap _ _ a) ∧ ∀ d, ∃ k ∈ K, σ * X.T.af d = X.T.af (d * k) * σ}
structure Lc (K I : Subgroup X.P) (Z : Set (RingAut X.T.KK)) where
  Y : T.L.Su p
  T : LocalGaloisTower (Qb p) Y.Q
  π : I →* Y.Q
  ι : T.KK →ₐ[Qb p] X.T.KK
  v : AbsoluteValue T.KK ℝ
  D' : Derivation (Qb p) T.KK T.KK
  Γ : Subgroup (RingAut T.KK)
  ok : Continuous π ∧ Function.Surjective π ∧ ι.fieldRange = fx (Qb p) X.T.af K ∧ (∀ a, (∀ d, ι (T.af (π d) a) = X.T.af d (ι a)) ∧ v a = w (ι a) ∧ ι (D' a) = D (ι a)) ∧ ∀ γ, γ ∈ Γ ↔ ∃ σ ∈ Z, ∀ a, ι (γ a) = σ (ι a)
variable {O : Subgroup X.P} (ψ : O →* ℂ_[p]) (n : ℕ)
def HasTailsUnderMaps (Z : Set (RingAut X.T.KK)) : Prop := ∃ (d : O) (m : ℕ), IsPrimitiveRoot (ψ d) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧ M.HasConjugateTails {γ | ∃ σ ∈ Z, ∃ j : ℕ, γ = σ * Φ ^ j} (fx (Qb p) X.T.af (ψ.ker.map O.subtype)) (X.T.af d) m n
def ClassWithTowersOverLayerForm : Prop := ∃ (L : Subfield X.T.KK) (B : Finset X.T.KK) (y : X.T.KK) (z : L) (d : O) (m : ℕ), N ≤ L ∧ L = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c)) ∧ (∀ u, u ∈ O ↔ ∀ a ∈ L, X.T.af u a = a) ∧
  y ≠ 0 ∧ y ^ p ^ (m + 1) ∈ L ∧ IsPrimitiveRoot z (p ^ (m + 1)) ∧ X.T.af d y = z * y ∧ IsPrimitiveRoot (ψ d) (p ^ (m + 1)) ∧ (∀ u : O, ψ u = 1 ↔ X.T.af u y = y) ∧ M.HasConjugateTails {γ | ∀ a ∈ L, γ a = a} (adjoin (Qb p) (insert y L)) (X.T.af d) m n
def IsBallOfFixedClasses (O : Subgroup X.P) (A : (O →* ℂ_[p]) → Prop) : Prop := ∃ (E : X.P → ℤ_[p]) (k : ℕ), IsFixedClass c O E ∧ ∀ G, IsFixedClass c O G → ∀ᶠ m in atTop, ∃ θ ψ, IsPrimitiveRoot θ (p ^ m) ∧ (∀ y, ψ y = θ ^ (E y + (p : ℤ_[p]) ^ k * G y).appr m) ∧ A ψ
end
def ST : Prop := ForallSurfaceTower fun p _ X => ∀ U : OpenSubgroup X.P, Nonempty (LayerProPTower X U.toSubgroup) ∧ (∀ O ≤ U, IsOpenNormalOfPrimePowerIndex p (O.toSubgroup.subgroupOf U) → ProPQuotientKernel p O.toSubgroup = ProPQuotientKernel p U.toSubgroup) ∧ ∀ d, U.toSubgroup.Normal → (∀ u ∈ U, d * u * d⁻¹ * u⁻¹ ∈ ProPQuotientKernel p U.toSubgroup) → d ∈ ProPQuotientKernel p U.toSubgroup
def TowerGroupStatement₂ : Prop := ForallSurfaceTower fun p _ X => ∀ N Φ c (τ : X.P →* Multiplicative ℤ_[p]) (I : Subgroup X.P) (H V : OpenSubgroup X.P), IsTameInertialTrivialOnProP X N Φ c → IsClosed (I : Set X.P) → (∀ U : OpenSubgroup I, ∃ e, U.toSubgroup.index = p ^ e) → I ≤ V → NormsSupportedOn I τ →
  (∀ d, (d ∈ H → c d ∈ H) ∧ (d ∈ V → c d ∈ V)) → (∀ k, SetSubgroupPairCondition I (H ⊓ LevelSubgroupAt τ k) V) → FixedClassesDetectConjugation c τ I H
def RimOfRamifiedLayer : Prop := X.ForAllCompleteCurveDiscs fun p _ Y T v D ζ _ W s => ∀ O : OpenSubgroup Y.Q, CurveTowers.W.SubgroupPairCondition₂ (A.P.DistinguishedElements T v) O ⊤ → CurveTowers.W.HoldsNearBoundary T W s (fun w => CurveTowers.W.SubgroupPairCondition₂ (A.P.DistinguishedElements T w) O ⊤) ∧ (∀ a ∈ fx (Qb p) T.af O, ∀ ρ > v a, CurveTowers.W.HoldsNearBoundary T W s (· a < ρ)) ∧
  ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]), ∀ ξ ∈ fx (Qb p) T.af O, ∀ ρ, IsLeadApproximation T v D ζ e ξ ρ → ∃ ρ' < ρ, CurveTowers.W.HoldsNearBoundary T W s (IsLeadApproximation T · D ζ e ξ ρ')
def E2 : Prop := X.ForAllCompleteCurveDiscs fun p _ _ T v D ζ L W s => ∀ l m m', V.ClassHasNonvanishingForm T v D ζ W s l m → X.ClassWithFormAndTowers T v D ζ l ⊤ m' → W.valuation (D (m' / m)) = 1 → ∀ k ≥ 2, ∀ J (d : l.U.toSubgroup) e w, J ≡ 1 [MOD p - 1] → (p : ℝ)⁻¹ < ‖ζ k - 1‖ ^ (J * (8 * p)) → l.τ d = ofAdd 1 → l.IsNormCompatibleCuspidalFamily ⊤ d e w →
  (∃ e₀ : (⊤ : Subgroup _) →* Multiplicative ℤ_[p], (∀ a, (e₀ a).toAdd = e 0 a) ∧ IsLeadApproximation T v D ζ e₀ m' 1) → ∃ (f : CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k →* Multiplicative ℤ_[p]) (ξ : _),
    (∀ a, (f a).toAdd = p ^ k * (fun (G : _ → ℤ_[p]) y => G (d.1⁻¹ * y * d) - G y)^[J] (e k) a) ∧ IsLeadApproximation T v D ζ f ξ (v ξ) ∧ v ξ = ‖ζ k - 1‖ ^ J ∧ CurveTowers.W.HasPowerOrderAt T v D L W s ξ k 0
def ForallTowerAutomorphismLayerData (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), (ℕ → Qb p) → Subfield X.T.KK → RingAut X.T.KK → MulAut X.P → OpenSubgroup X.P → Prop) : Prop := ForallSurfaceTower fun p _ X => ∀ (ζ : ℕ → Qb p) N Φ c (H : OpenSubgroup X.P),
  (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsTameInertialTrivialOnProP X N Φ c → (∀ d ∈ H, c d ∈ H) → R p X ζ N Φ c H
def CircleStatement : Prop := ForallTowerAutomorphismLayerData fun _ _ X ζ N Φ c H => E0 X ζ N Φ c H → ∃ H' ≤ H, TowerCircleCondition X ζ N Φ c H'
def ForallLocalTowerData (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), (ℕ → Qb p) → RingAut X.T.KK → MulAut X.P → AbsoluteValue X.T.KK ℝ → Derivation (Qb p) X.T.KK X.T.KK → X.T.KK → ℕ → (_ _ : Subgroup X.P) → Set (RingAut X.T.KK) → Prop) : Prop :=
  ForallTowerAutomorphismLayerData fun p _ X _ζ N Φ c H => ∀ w D S b n (I : Subgroup X.P) (B : IntermediateField ℚ_[p] (Qb p)), IsCircleWithCoordinate X w D N Φ H S b n → I = X.TowerInertiaSet w → FiniteDimensional ℚ_[p] B → Normal ℚ_[p] B →
    R p X _ζ Φ c w D S n (ProPQuotientKernel p H.toSubgroup.normalCore) I (InertialCentralizingMaps X N (ProPQuotientKernel p H.toSubgroup.normalCore) B)
def LocalTowerFormsPass : Prop := ForallLocalTowerData fun p _ X ζ _ _ w D _ _ K I Z => Nonempty (Lc X w D K I Z) ∧ ∀ l : Lc X w D K I Z, (∀ d, d ∈ T.L.LocalGroupSubset l.T l.v) ∧ (fx (Qb p) l.T.af ⊤).map l.ι = fx _ X.T.af (I ⊔ K) ∧
  ∀ (O : OpenSubgroup X.P) (e : O.toSubgroup →* Multiplicative ℤ_[p]) (O' : Subgroup l.Y.Q), K ≤ O → Continuous e → O' = (O.toSubgroup.subgroupOf I).map l.π → IsOpen (O' : Set l.Y.Q) ∧ O'.index = O.toSubgroup.relIndex I ∧ (∀ m, ∃ y, Km X.T ζ e m y) ∧
    ∃ e' : O' →* Multiplicative ℤ_[p], Continuous e' ∧ (∀ (d : I) (d' : O') (h : O.toSubgroup), d' = l.π d → h.1 = d → e' d' = e h) ∧ (∀ m y, Km X.T ζ e m y → ∃ y', l.ι y' = y ∧ T.L.Km l.T ζ e' m y') ∧
      ∀ ξ ρ, IsLeadApproximation X.T w D ζ e ξ ρ → ∃ ξ', w (l.ι ξ' - ξ) < ρ ∧ T.L.IsLocalLeadApproximation l.T l.v l.D' ζ e' ξ' ρ
def B1 : Prop := ForallLocalTowerData fun p _ X _ Φ c w D S n K I Z => ∀ (l : Lc X w D K I Z) S' g, l.ι S' = S → (∀ a, w (X.T.af g (Φ a)) = w a) → IsSmoothWithCoordinate l.v l.D' (fx _ l.T.af ⊤) S' ∧ ∃ (φ : RingAut l.T.KK) (c' : MulAut l.Y.Q) (ω : Qb p) (W : ℕ → ResidueDisc₂ l.T.KK),
  (∀ a, l.ι (φ a) = X.T.af g (Φ (l.ι a))) ∧ (∀ d d' : I, d'.1 = g * c d * g⁻¹ → l.π d' = c' (l.π d)) ∧ IsPrimitiveRoot ω n ∧ T.L.CircleFieldAndGroup l.T l.v l.Γ (W '' Set.Iio n) ∧ ∀ j, L.ActsOnGroupBy l.T l.v l.Γ (φ ^ j) (c' ^ j) ∧
    T.L.IsUnbranchedDiscParameter₂ l.T l.v l.D' (W j) (S' - algebraMap _ _ (ω ^ j)) ∧ (φ ^ j : RingAut _) '' T.L.LocalDiscRegularFunctions l.T (W j) = T.L.LocalDiscRegularFunctions l.T (W 0) ∧ l.v ((φ ^ j) S' - ω ^ j • S') < 1
def B3 : Prop := ForallLocalTowerData fun p _ X ζ Φ c w D S _ K I Z => ∀ (l : Lc X w D K I Z) S' (O : OpenSubgroup X.P) (O' : Subgroup l.Y.Q) (𝓛 : Set (O' →* Multiplicative ℤ_[p])) n (φ : Fin n → RingAut l.T.KK), l.ι S' = S → IsSmoothWithCoordinate l.v l.D' (fx _ l.T.af ⊤) S' → K ≤ O → 2 ≤ n →
  O' = (O.toSubgroup.subgroupOf I).map l.π → (∀ i, ∃ (g : _) (j : ℕ), ∀ a, l.ι (φ i a) = X.T.af g ((Φ ^ j) (l.ι a))) → (∀ e, e ∈ 𝓛 ↔ ∃ E, IsFixedClass c O E ∧ ∀ (d : I) (d' : O'), d' = l.π d → (e d').toAdd = E d) →
  ∀ e ∈ 𝓛, (L.OneOrbitOfSimpleZeros l.T l.v l.D' ζ e l.Γ (Qb p)⟮S'⟯ (L.MapConjugates l.Γ φ) fun a b => ∃ e ∈ 𝓛, e a ≠ e b) → IsBallOfFixedClasses X c O.toSubgroup (HasTailsUnderMaps X Φ · n Z)
def LF : Prop := ForallTowerAutomorphismLayerData fun p _ X _ N Φ c H => ∀ K, K = ProPQuotientKernel p H.toSubgroup.normalCore → (∀ n ≠ 0, ¬ p ∣ n → ∃ b, RotatesByRootOfOrder X Φ b n) → ∃ B : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] B ∧ Normal ℚ_[p] B ∧
  ∀ (O : OpenSubgroup X.P) (ψ : O.toSubgroup →* ℂ_[p]) n, K ≤ O → IsLocallyConstant ψ → (∀ y : O.toSubgroup, ∃ y' : O.toSubgroup, y'.1 = c y ∧ ψ y' = ψ y) → HasTailsUnderMaps X Φ ψ n (InertialCentralizingMaps X N K B) → ClassWithTowersOverLayerForm X N ψ n
def FixedClassLinkStatement : Prop := ForallTowerAutomorphismLayerData fun p _ X ζ N Φ c H => (∀ n ≠ 0, ¬ p ∣ n → ∃ b, RotatesByRootOfOrder X Φ b n) → TowerCircleCondition X ζ N Φ c H → ∃ O ≤ H, IsBallOfFixedClasses X c O.toSubgroup (ClassWithTowersOverLayerForm X N · (O.toSubgroup.index * (2 * X.g - 2)))
def OfB : Prop := (ProPQuotientCocyclesPass → ST) ∧ (ST → H.InertiaFieldSmooth → TowerGroupStatement₂ ∧ LocalTowerFormsPass ∧ LF ∧ (RimOfRamifiedLayer → E2 → TowerGroupStatement₂ → CircleStatement) ∧ (LocalTowerFormsPass → B1 ∧ (L.CircleAuxiliaryStatement → L.TM → B3) ∧ (B1 → B3 → LF → L.D1 → L.CircleCoreStatement → FixedClassLinkStatement)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
