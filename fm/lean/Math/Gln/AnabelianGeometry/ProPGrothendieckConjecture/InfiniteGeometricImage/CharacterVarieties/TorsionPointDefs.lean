import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Defs

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open Module AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MultivariableSenOperator.Stmt
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (ι : ℂ_[p] →+* ℂ) (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) (B : Submodule ℤ_[p] (Fin h → ℤ_[p]))
def IsPointOfLevel (n : ℕ) : Prop := Continuous ev ∧ ∀ a, ev (th p a) ^ p ^ n = 1
def Tq : Prop := ∃ n, IsPointOfLevel ev n
def IsTorsionPointOnFlat (ev' : padicIntMvPowerSeries p h →+* ℂ_[p]) : Prop := Tq ev' ∧ ∀ b ∈ B, ev' (th p b) = ev (th p b)
def IsPSaturated : Prop := ∀ a, (p : ℤ_[p]) • a ∈ B → a ∈ B
variable (p h) in
abbrev DerivationFamily : Type := Dual ℤ_[p] (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Derivation ℤ_[p] (padicIntMvPowerSeries p h) (padicIntMvPowerSeries p h)
variable (D : DerivationFamily p h)
def IsInvariantDerivation : Prop := ∀ x, Continuous (D x) ∧ ∀ a, D x (th p a) = x a • th p a
def jt (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) (F : padicIntMvPowerSeries p h →₀ ℂ_[p]) : ℂ_[p] := F.sum fun f c => c * ev (l.foldr (D ·) f)
variable (e : (padicIntMvPowerSeries p h →+* ℂ_[p]) → ℂ_[p])
def IsOrderOne₂ : Prop := ∃ c : ℝ, ∀ n : ℕ, ∃ a : (Fin h → ℤ_[p]) →₀ ℂ_[p], (∀ y, ‖a y‖ ≤ c * p ^ n) ∧ ∀ ev, IsPointOfLevel ev n → e ev = a.sum fun y z => z * ev (th p y)
def IsScaledInterpolable : Prop := ∃ c : ℕ, ∀ n : ℕ, ∃ f, ∀ ev, IsPointOfLevel ev n → ev f = p ^ (n + c) * e ev
def IsWeightFunctionSpace {S : Type} (τ : S → S) (a : ℝ) (V : Submodule ℂ_[p] (S → ℂ_[p])) : Prop := FiniteDimensional ℂ_[p] V ∧ (∀ f ∈ V, f ∘ τ ∈ V) ∧ ∀ f ∈ V, ∀ α, f ≠ 0 → f ∘ τ = α • f → ‖ι α‖ ^ 2 = a
variable (g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h) (Q : ℚ)
def IsPureInducedAutomorphism : Prop := Continuous σ ∧ (∀ a, σ (th p a) = th p (g a)) ∧ (∀ a i, (p : ℤ_[p]) ∣ g a i - a i) ∧ 1 < Q ∧ ∀ α, (g.toLinearMap.charpoly.map (zC p)).IsRoot α → ‖ι α‖ ^ 2 = Q
def cb (c : padicIntMvPowerSeries p h) (n : ℕ) : ℂ_[p] := ev (∏ i ∈ Finset.range (p ^ n), σ^[i] c)
end
def ForallPrimesAndRanks (T : ∀ (p : ℕ) [Fact p.Prime], ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] h, T p h
def IwasawaAlgebraBasics : Prop := ForallPrimesAndRanks fun p _ h => Continuous (th p (h := h)) ∧ (∀ P : Submodule ℤ_[p] (padicIntMvPowerSeries p h), IsClosed (P : Set (padicIntMvPowerSeries p h)) → (∀ a, th p a ∈ P) → P = ⊤) ∧ (∀ f : padicIntMvPowerSeries p h, (∀ ev, Tq ev → ev f = 0) → f = 0) ∧
  (∀ h' (L : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Fin h' → ℤ_[p]), ∃ π : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h', Continuous π ∧ ∀ a, π (th p a) = th p (L a)) ∧ (∀ (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) (c : ℤ_[p]) f, Continuous ev → ev (c • f) = zC p c * ev f ∧ ‖ev f‖ ≤ 1) ∧ ∀ n : ℕ,
  (∀ ψ : Multiplicative (Fin h → ℤ_[p]) →* ℂ_[p], ψ ^ p ^ n = 1 → ∃! ev, IsPointOfLevel ev n ∧ ∀ a, ev (th p a) = ψ (.ofAdd a)) ∧ (∀ f, ∃! a : (Fin h → ZMod (p ^ n)) → ℤ_[p], ∀ ev, IsPointOfLevel ev n → ev f = ∑ᶠ y, zC p (a y) * ev (th p fun i => (y i).val)) ∧
  ∀ a : (Fin h → ZMod (p ^ n)) → ℂ_[p], (∀ ev, IsPointOfLevel ev n → ∑ᶠ y, a y * ev (th p fun i => (y i).val) = 0) → a = 0
def JetsDetectFlat : Prop := ForallPrimesAndRanks fun p _ h => (∃ D : DerivationFamily p h, IsInvariantDerivation D) ∧ ∀ (D : DerivationFamily p h) B ev, IsInvariantDerivation D → IsPSaturated B → Tq ev → (∀ S : Finset _, (∀ a ∈ S, a ∉ B) → ∃ ev', IsTorsionPointOnFlat ev B ev' ∧ ∀ a ∈ S, ev' (th p a) ≠ 1) ∧ ∀ F,
  ((∀ l, (∀ x ∈ l, B ≤ LinearMap.ker x) → jt ev D l F = 0) ↔ ∀ ev', IsTorsionPointOnFlat ev B ev' → jt ev' D [] F = 0) ∧ ((∃ ev', IsTorsionPointOnFlat ev B ev' ∧ jt ev' D [] F ≠ 0) → ∃ S : Finset _, (∀ a ∈ S, a ∉ B) ∧ ∀ ev', IsTorsionPointOnFlat ev B ev' → (∀ a ∈ S, ev' (th p a) ≠ 1) → jt ev' D [] F ≠ 0)
def WallEquation : Prop := ForallPrimesAndRanks fun p _ h => ∀ (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) a, Tq ev → IsPSaturated (ℤ_[p] ∙ a) → a ≠ 0 → ∃ P, ¬ IsUnit P ∧ ∀ f, (∀ ev', IsTorsionPointOnFlat ev (ℤ_[p] ∙ a) ev' → ev' f = 0) → P ∣ f
def O2 : Prop := ForallPrimesAndRanks fun p _ h => ∀ (e : (padicIntMvPowerSeries p h →+* ℂ_[p]) → ℂ_[p]) (S : Finset (Fin 2 → Fin h → ℤ_[p])), IsOrderOne₂ e → (∀ a ∈ S, LinearIndependent ℤ_[p] a) → (∀ ev, Tq ev → e ev ≠ 0 → ∃ a ∈ S, ∀ i, ev (th p (a i)) = 1) → ∀ ev, Tq ev → e ev = 0
def O1 : Prop := ForallPrimesAndRanks fun p _ h => ∀ a : Fin h → ℤ_[p], (∀ ζ, IsOrderOne₂ fun ev => if ev (th p a) = ζ then 1 else 0) ∧ ∀ e, IsScaledInterpolable e → IsOrderOne₂ e ∧ (a ≠ 0 → (∀ ev, Tq ev → e ev ≠ 0 → ev (th p a) = 1) → ∃ (c : ℕ) (β : _), ∀ ev, Tq ev → ev (th p a) = 1 → ev β = p ^ c * e ev)
def LogarithmMeanOnOrbits : Prop := ForallPrimesAndRanks fun p _ h => ∀ ι g σ Q (c : padicIntMvPowerSeries p h) lg, IsPureInducedAutomorphism ι g σ Q → IsUnit c → MeasureValuedCocycles.IsPadicLogOnNormOne lg → ∃ κ, IsScaledInterpolable κ ∧ ∀ ev n, IsPointOfLevel ev n → p ^ n * κ ev = lg (cb ev σ c n) ∧ κ (ev.comp σ) = κ ev ∧ ‖cb ev σ c n‖ = 1 ∧ ∀ f, ev (σ^[p ^ n] f) = ev f
def WeightsMultiply : Prop := ForallPrimesAndRanks fun p _ _ => ∀ (ι : ℂ_[p] →+* ℂ) (J : Type) [Fintype J] (S : J → Type) (τ : ∀ j, S j → S j) (a : J → ℝ) (V : ∀ j, Submodule ℂ_[p] (S j → ℂ_[p])) (f : (∀ j, S j) → ℂ_[p]) α, (∀ j, IsWeightFunctionSpace ι (τ j) (a j) (V j) ∧ ∀ y, (fun s => f (Function.update y j s)) ∈ V j) → f ≠ 0 →
  (∀ y, f (fun j => τ j (y j)) = α * f y) → ‖ι α‖ ^ 2 = ∏ j, a j
def LowestForms : Prop := ForallPrimesAndRanks fun p _ h => ∀ ι g σ Q (D : DerivationFamily p h) B ev (k i n : ℕ) (S : Type) (τ : S → S) a V (δ : (Fin k → S) → _ →₀ ℂ_[p]) u v, IsPureInducedAutomorphism ι g σ Q → IsInvariantDerivation D → IsPSaturated B → IsPointOfLevel ev n → (∀ b ∈ B, g^[p ^ n] b ∈ B) → IsWeightFunctionSpace ι τ a V → ev v ≠ 0 →
  (∀ ev' y, IsTorsionPointOnFlat ev B ev' → ev' u * jt (ev'.comp (σ ^ p ^ n).toRingHom) D [] (δ y) = ev' v * jt ev' D [] (δ (τ ∘ y))) → (∀ l y, (∀ x ∈ l, B ≤ LinearMap.ker x) → (l.length < i → jt ev D l (δ y) = 0) ∧
    (l.length = i → ∀ j, (fun s => jt ev D l (δ (Function.update y j s))) ∈ V)) → ∀ l y, (∀ x ∈ l, B ≤ LinearMap.ker x) → l.length = i → jt ev D l (δ y) ≠ 0 → ‖ι (ev u / ev v)‖ ^ 2 * (Q ^ p ^ n) ^ i = a ^ k
def ConstantsOnWalls : Prop := ForallPrimesAndRanks fun p _ h => ∀ ι g (σ : padicIntMvPowerSeries p h ≃+* _) Q e (f : padicIntMvPowerSeries p h), IsPureInducedAutomorphism ι g σ Q → IsScaledInterpolable e → f ≠ 0 → (∀ ev, Tq ev → e (ev.comp σ) = e ev ∧ (ev f ≠ 0 → e ev = 0)) → ∃ k : (Fin h → ℤ_[p]) × ℂ_[p] →₀ ℂ_[p],
  (∀ w ∈ k.support, w.1 ≠ 0 ∧ IsPSaturated (ℤ_[p] ∙ w.1) ∧ ∀ w' ∈ k.support, w'.1 ∈ ℤ_[p] ∙ w.1 → w'.1 = w.1) ∧ ∀ ev, Tq ev → e ev = k.sum fun w z => if ev (th p w.1) = w.2 then z else 0
def WeightIsUniform : Prop := ForallPrimesAndRanks fun p _ h => ∀ ι g σ Q (c f : padicIntMvPowerSeries p h) (A : ℚ) (Z : Set (padicIntMvPowerSeries p h)), IsPureInducedAutomorphism ι g σ Q → 2 ≤ h → IsUnit c → f ≠ 0 → 0 < A → (∀ P, (∀ z ∈ Z, P ∣ z) → IsUnit P) → (∀ ev n, IsPointOfLevel ev n → (ev f ≠ 0 → IsOfFinOrder (cb ev σ c n ^ 2 / A ^ p ^ n)) ∧
  (¬ IsPointOfLevel ev 0 → (∃ z ∈ Z, ev z ≠ 0) → ‖ι (cb ev σ c n)‖ ^ 2 = A ^ p ^ n)) → ∀ ev n, IsPointOfLevel ev n → ‖ι (cb ev σ c n)‖ ^ 2 = A ^ p ^ n
def LinearSpaceOfDecomposableForms : Prop := ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (r : ℕ) (L : Dual k V →ₗ[k] V [⋀^Fin (r + 2)]→ₗ[k] k) (P : Dual k V → Submodule k (Dual k V)), Nontrivial V → Function.Injective L →
  (∀ x, P x = .span k {m | m = x ∨ ∃ y, ∀ v, m v = L x (Fin.cons v y)} ∧ finrank k (P x) ≤ r + 2) → finrank k V = r + 3 ∧ Even (r + 3) ∧ ∀ ρ : LinearMap.BilinForm k (Dual k V), (∀ x, ∀ m ∈ P x, ρ x m = 0) → ρ ≠ 0 →
    (∀ x, ρ x = 0 → x = 0) ∧ ∀ ρ' : LinearMap.BilinForm k (Dual k V), (∀ x, ∀ m ∈ P x, ρ' x m = 0) → ∃ c : k, ρ' = c • ρ
structure LayerWithAutomorphism (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) where
  (h r : ℕ)
  ab : G → Fin h → ℤ_[p]
  χ : U →* padicIntMvPowerSeries p h
  t : MulAut U
  ι : ℂ_[p] →+* ℂ
  g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])
  σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h
  Q : ℚ
  af : IsFullHomologyCoordinates U ab
  pg : IsPureInducedAutomorphism ι g σ Q
  ct : Continuous t
  eq : ∀ y : U, χ y = th p (ab y) ∧ ab (t y) = g (ab y)
  rk : finrank (padicIntMvPowerSeries p h) (ContinuousTwistedCocycles χ) = r + 1
  li : HasLinearBettiGrowth p G
  pu : ∀ ev n ψ (τ : χ.ker → χ.ker), IsPointOfLevel ev n → ψ = ev.toMonoidHom.comp χ → (∀ y, (τ y).1 = (t ^ p ^ n) y) → (ψ = 1 → IsWeightFunctionSpace ι ⇑(t ^ p ^ n) (Q ^ p ^ n) (ContinuousTwistedCocycles ψ)) ∧ IsWeightFunctionSpace ι τ (Q ^ p ^ n) ((ContinuousTwistedCocycles ψ).map (LinearMap.funLeft _ _ (↑))) ∧
    (ψ ≠ 1 → ∀ F : End ℂ_[p] (ContinuousTwistedCocycles ψ), (∀ c, (F c).1 = c.1 ∘ ⇑(t ^ p ^ n)) → IsOfFinOrder (LinearMap.det F ^ 2 / (Q ^ (finrank ℂ_[p] (ContinuousTwistedCocycles ψ) - 1)) ^ p ^ n))
def LayerWithAutomorphism.IsPrimitiveVectorWithMultiplier {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} (X : LayerWithAutomorphism p U) (δ : (Fin (X.r + 1) → U) → padicIntMvPowerSeries p X.h) (c : padicIntMvPowerSeries p X.h) : Prop := (∀ y j, (fun s => δ (Function.update y j s)) ∈ ContinuousTwistedCocycles X.χ) ∧
  (∀ P, (∀ y, P ∣ δ y) → IsUnit P) ∧ IsUnit c ∧ (∀ y, δ (X.t ∘ y) = c * X.σ (δ y)) ∧ ∃ (z : Fin (X.r + 1) → ContinuousTwistedCocycles X.χ) (a : _), a ≠ 0 ∧ (z 0).1 = ⇑X.χ - 1 ∧ ∀ y, (Matrix.of fun i j => (z i).1 (y j)).det = a * δ y
def ForallLayersWithAutomorphism (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (U : Subgroup G), LayerWithAutomorphism p U → Prop) : Prop := ForallProfiniteGroupData fun p _ G _ _ => ∀ U X, T p G U X
def CocyclesAndHomologyParts : Prop := ForallProfiniteGroupData fun p _ G _ _ => ∀ (U : Subgroup G) (ψ : U →* ℂ_[p]ˣ) ψ', IsOpenSubgroup₂ U → IsOpenSubgroup₂ ψ.ker → ψ' = (Units.coeHom _).comp ψ → (ContinuousTwistedCocycles ψ').map (LinearMap.funLeft _ _ (↑)) = KernelCharacterEigenspace ψ ∧ (∀ c ∈ ContinuousTwistedCocycles ψ', (∀ y ∈ ψ.ker, c y = 0) ↔ c ∈ IR.TwistedCoboundaries ψ') ∧
  FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ') ∧ finrank ℂ_[p] (ContinuousTwistedCocycles ψ') = finrank ℂ_[p] (KernelCharacterEigenspace ψ) + if ψ = 1 then 0 else 1
def LayerExists₂ : Prop := ForallGroupsWithAutomorphism fun p _ G _ _ => ∀ U : Subgroup G, IsOpenSubgroup₂ U → Nonempty (LayerWithAutomorphism p U)
def PrimitiveVectorExists : Prop := ForallLayersWithAutomorphism fun _ _ _ _ _ _ X => ∃ δ c, X.IsPrimitiveVectorWithMultiplier δ c
def TorsionPointFibres : Prop := ForallLayersWithAutomorphism fun p _ _ _ _ _ X => ∃ f ≠ 0, ∃ d, ∀ ev n, Tq ev → n = finrank ℂ_[p] (ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ)) → X.r + 1 ≤ n ∧ n ≤ d ∧ (ev f ≠ 0 → n = X.r + 1)
def LayerRankCount : Prop := ForallLayersWithAutomorphism fun p _ G _ _ U X => 1 ≤ X.r ∧ X.r + 1 ≤ X.h ∧ (∀ ψ : U →* ℂ_[p]ˣ, IsOpenSubgroup₂ ψ.ker → ψ ≠ 1 → (kernelOfForms p U).subgroupOf U ≤ ψ.ker → X.r ≤ finrank ℂ_[p] (KernelCharacterEigenspace ψ)) ∧
  ∀ (m : ℕ) (O : Subgroup G), IsOpenSubgroup₂ O → kernelOfForms p U ≤ O → ∃ O' ≤ O ⊓ U, IsOpenSubgroup₂ O' ∧ kernelOfForms p U ≤ O' ∧ m * b1 p O' ≤ (m * X.r + 1) * O'.relIndex U
def VanishingOrdersAndWeights : Prop := ForallLayersWithAutomorphism fun p _ _ _ _ _ X => ∀ δ c D B ev n, X.IsPrimitiveVectorWithMultiplier δ c → IsInvariantDerivation D → IsPSaturated B → IsPointOfLevel ev n → (∀ b ∈ B, X.g b ∈ B) → ∀ l y, (∀ x ∈ l, B ≤ LinearMap.ker x) → jt ev D l (.single (δ y) 1) ≠ 0 →
  (∀ l' y', (∀ x ∈ l', B ≤ LinearMap.ker x) → l'.length < l.length → jt ev D l' (.single (δ y') 1) = 0) → ‖X.ι (cb ev X.σ c n)‖ ^ 2 * (X.Q ^ p ^ n) ^ l.length = (X.Q ^ p ^ n) ^ (X.r + if IsPointOfLevel ev 0 then 1 else 0)
def L1 : Prop := ForallLayersWithAutomorphism fun _ _ _ _ _ _ X => ∀ δ c D, X.IsPrimitiveVectorWithMultiplier δ c → IsInvariantDerivation D → (∀ y, MvPowerSeries.constantCoeff (δ y) = 0) ∧ ∀ x ≠ 0, ∃ y, MvPowerSeries.constantCoeff (D x (δ y)) ≠ 0
def LayerRankStatement : Prop := ForallLayersWithAutomorphism fun p _ _ _ _ U X => X.h = X.r + 2 ∧ 4 ≤ X.h ∧ ∀ ρ : LinearMap.BilinForm ℚ_[p] (RationalHomSpan p U), VanishesOnNullPairs U ρ → ρ ≠ 0 → (∀ l, ρ l = 0 → l = 0) ∧ ∀ ρ', VanishesOnNullPairs U ρ' → ∃ c : ℚ_[p], ρ' = c • ρ
def OfS : Prop := IwasawaAlgebraBasics → JetsDetectFlat ∧ WallEquation ∧ O1 ∧ O2 ∧ LogarithmMeanOnOrbits ∧ TorsionPointFibres ∧ (JetsDetectFlat → (WeightsMultiply → LowestForms) ∧ (O1 → O2 → LowestForms → ConstantsOnWalls) ∧ (WallEquation → LogarithmMeanOnOrbits → ConstantsOnWalls → WeightIsUniform) ∧ (LowestForms → VanishingOrdersAndWeights) ∧ (WeightIsUniform → TorsionPointFibres → LayerRankCount → VanishingOrdersAndWeights → L1)) ∧ (FloorBettiBounds → CocyclesAndHomologyParts ∧ (StableDivisorWithoutTorsionPoints → PrimitiveVectorExists ∧ (CocyclesAndHomologyParts → LayerExists₂)) ∧ (RanksOnAbelianCoverings → CocyclesAndHomologyParts → JetsDetectFlat → TorsionPointFibres → LayerRankCount) ∧ (JetsDetectFlat → LinearSpaceOfDecomposableForms → PrimitiveVectorExists → LayerRankCount → L1 → LayerRankStatement) ∧ (RanksOnAbelianCoverings → LayerExists₂ → LayerRankCount → LayerRankStatement → S1))
end ProPGrothendieck.CharacterVariety
