import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X') (e : X.Au → ℤ_[p]) (R : Subgroup (X.Au × X'.Au))
structure CurveWithCusps.IsGraphWithCusps (n : ℕ) (R : Subgroup (X.Au × X'.Au)) : Prop where
  hy : A.IsHyperbolic₂ ∧ A'.IsHyperbolic₂
  nm : ∀ g ∈ R, A.NormalisesGroupAndCusps g.1 ∧ A'.NormalisesGroupAndCusps g.2 ∧ (X.res g.1 = 1 → g.1 ∈ A.J ∧ g.2 ∈ A'.J) ∧ (X'.res g.2 = 1 → g.2 ∈ A'.J)
  k : (∀ s ∈ A.K, (s, 1) ∈ R) ∧ ∀ s, (1, s) ∈ R ↔ s ∈ A'.K
  su : (∀ s ∈ A.J, ∃ s', (s, s') ∈ R) ∧ ∀ s' ∈ A'.J, ∃ s ∈ A.J, (s, s') ∈ R
  sn : Birational₂.IsSubnormalUpToFiniteIndex n (R.map (X.res.comp (MonoidHom.fst _ _))) ∧ Birational₂.IsSubnormalUpToFiniteIndex n (R.map (X'.res.comp (MonoidHom.snd _ _))) ∧ ∃ g ∈ R, X'.res g.2 ≠ 1
  nr : (HyperbolicCurves.HoldsNearIdentity₃ X fun s => (∃ g ∈ R, X.res g.1 = X.res s) → ∃ s', (s, s') ∈ R) ∧ HyperbolicCurves.HoldsNearIdentity₃ X' fun s' => (∃ g ∈ R, X'.res g.2 = X'.res s') → ∃ s, (s, s') ∈ R
  ct : ∀ y, (∀ k ∈ A'.K, k y = y) → HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → s' y = y
  cl : IsClosed (R.map (X.res.prodMap X'.res) : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p))
def IsMatchedZeroData (e' : X'.Au → ℤ_[p]) {k k' : ℕ} (d : Fin k → SheetWithZero 2 X) (μ : Fin k → ℕ) (d' : Fin k' → SheetWithZero 2 X') : Prop := A.IsPadicClass p e ∧ MatchAlongGraph A R e e' ∧ e.Surjective ∧ k' ≠ 0 ∧ HasZerosOfExactOrders A e d μ ∧ IsZeroFamilyOffCusps A' e' d' ∧ (∃ c, A.RankCuspCondition (∑ i, μ i) c) ∧ ∀ i,
  (μ i ≠ 1 → ∀ A₁ A₁' b b' d₁, IsPulledBackLevel A A' R A₁ A₁' → A₁'.IsPadicClass p b' → MatchAlongGraph A₁ R b b' → IsPointOnSheet A₁ d₁ → LiesOverPoint₃ A (d i) d₁ → FormVanishesToOrder A₁ b d₁ (μ i))
end
def AHj (T : ∀ (p : ℕ) [Fact p.Prime] (X X' : ClosedCurveField p), CurveWithCusps X → CurveWithCusps X' → ℕ → Subgroup (X.Au × X'.Au) → Prop) : Prop := ForallCurvesWithCusps fun p _ X A => ∀ X' A' n R, A.IsGraphWithCusps A' n R → T p X X' A A' n R
def AGj (T : ∀ (p : ℕ) [Fact p.Prime] (X X' : ClosedCurveField p), CurveWithCusps X → CurveWithCusps X' → ℕ → Subgroup (X.Au × X'.Au) → (X.Au → ℤ_[p]) → (X'.Au → ℤ_[p]) → ∀ k k', (Fin k → SheetWithZero 2 X) → (Fin k → ℕ) → (Fin k' → SheetWithZero 2 X') → Prop) : Prop :=
  AHj fun p _ X X' A A' n R => ∀ e e' k k' d μ d', IsMatchedZeroData A A' e R e' d μ d' → T p X X' A A' n R e e' k k' d μ d'
def UpperHalfAnyCurve : Prop := ForallOddPrimes fun p _ => ∀ B : ℕ, ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ ∀ (X : ClosedCurveField p) (A U : CurveWithCusps X) n m (χ : X.Au → ZMod (n * p)) o k (v : Fin k → SheetVertexData X) (μ : Fin k → ℕ) c, n = p ^ m → A.IsHomExtendedByZero (pure 0) χ → A.IsCoveringWithSameCusps U → (∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) → o ∈ A.J → χ o = 1 →
  (∀ i, μ i ≠ 0 ∧ ¬ p ∣ μ i + 1 ∧ μ i ≤ B ∧ IsArtinSchreierVertexOfOrder A (μ i + 1) (v i) χ ∧ ∀ j, ∀ s ∈ A.J, ∀ W ∈ (v i).P, s • W ∈ (v j).P → i = j) → A.RankCuspCondition (∑ i, μ i) c → ∀ g (u : Fin k → X.Au), IsInertiaFixingCharacter A χ g → (∀ i, u i ∈ A.J ∧ (v i).ShiftsReductionBy ((u i)⁻¹ * g) 0) → KillsFaithfulPart U q (n * p) o g u
def VertexFamilyAtZero : Prop := ForallCurvesWithCusps fun p _ X A => ∀ η e d μ w, IsCompatibleRootsOfUnity₃ 2 η → HasZerosOfExactOrders A e ![d] ![μ] → w ^ (μ + 1) = dv d.φ d.z μ → ∃ (k : ℕ) (ν : Fin k → ℕ) (U : OpenSubgroup (padicAbsGaloisGroup p)), ∑ i, ν i = μ ∧ (∀ i, ν i ≠ 0 ∧ ¬ p ∣ ν i + 1) ∧
  ∀ᶠ m in atTop, ∀ n (χ : X.Au → ZMod (n * p)), n = p ^ m → e.Surjective → (∀ s ∈ A.J, ∀ a : ℤ, χ s = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ e s - a) → ∃ v : Fin k → SheetVertexData X, ∀ i, IsArtinSchreierVertexOfOrder A (ν i + 1) (v i) χ ∧ (v i).P ⊆ d.P ∧
    (∀ j, ∀ s ∈ A.J, ∀ W ∈ (v i).P, s • W ∈ (v j).P → i = j) ∧ ∀ g x, IsInertiaFixingClasses A e (l := 2) 0 g → X.res g ∈ U → X.res g • w = w → HasValuesAtZero A η e 0 d g x 0 → ∀ u ∈ A.J, (p : ℤ_[p]) ^ (m + 1) ∣ e u - x → (v i).ShiftsReductionBy (u⁻¹ * g) 0
def ZeroCountWithCuspPoles : Prop := ForallCurvesWithCusps fun p _ _ A => ∀ e r c, A.IsHyperbolic₂ → A.RankCuspCondition r c → A.IsPadicClass p e → ¬ IsClassWithoutForm A e → (∀ V ∈ A.C, ¬ A.Z0 V e) → ∃ (k : ℕ) (d : Fin k → _) (μ : Fin k → ℕ), HasZerosOfExactOrders A e d μ ∧ ∑ i, μ i = r
def CuspsHavePulledBackPoles {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X') (R : Subgroup (X.Au × X'.Au)) : Prop := ∀ V ∈ A.C, ∃ A₁ A₁' b b', IsPulledBackLevel A A' R A₁ A₁' ∧ A₁.IsPadicClass p b ∧ A₁'.IsPadicClass p b' ∧ MatchAlongGraph A₁ R b b' ∧ ¬ A₁.Z0 V b
def SHj : Prop := AHj fun _ _ X _ A A' n R => (∀ (M : Type) [AddCommGroup M] 𝓕 e', A'.IsHomExtendedByZero 𝓕 e' → (∀ k ∈ A'.K, e' k = 0) → ∃! e, A.IsHomExtendedByZero 𝓕 e ∧ MatchAlongGraph A R (M := M) e e') ∧
  ∀ A₁', A'.IsCoveringWithSameCusps A₁' → ∃ A₁ R₁, IsPulledBackLevel A A' R A₁ A₁' ∧ A₁.IsGraphWithCusps A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ (∀ g ∈ R, g.1 ∈ A₁.J → g ∈ R₁) ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁
def NZj : Prop := AHj fun p _ _ _ A A' _ R => ∃ A₁ A₁' e e', IsPulledBackLevel A A' R A₁ A₁' ∧ A₁.IsPadicClass p e ∧ A₁'.IsPadicClass p e' ∧ MatchAlongGraph A₁ R e e' ∧ ¬ IsClassWithoutForm A₁ e
def STj : Prop := AHj fun _ _ _ _ A A' _ R => CuspsHavePulledBackPoles A A' R → ∃ A₁ A₁' e e', ∃ (k k' : ℕ) (d : Fin k → _) (μ : _) (d' : Fin k' → _), IsPulledBackLevel A A' R A₁ A₁' ∧ IsMatchedZeroData A₁ A₁' e R e' d μ d'
def LHj : Prop := AGj fun p _ _ _ A A' _ R e e' _ _ d μ d' => ∀ A₁ A₁', IsPulledBackLevel A A' R A₁ A₁' → ∃ (j : ℕ) (e₁ : _) (e₁' : _) (k₁ k₁' : ℕ) (d₁ : Fin k₁ → _) (f : Fin k₁ → _) (d₁' : Fin k₁' → _), Set.indicator A₁.J e = p ^ j • e₁ ∧ Set.indicator A₁'.J e' = p ^ j • e₁' ∧
  IsMatchedZeroData A₁ A₁' e₁ R e₁' d₁ (μ ∘ f) d₁' ∧ (∀ i, LiesOverPoint₃ A (d (f i)) (d₁ i)) ∧ ∀ i, ∃ i', LiesOverPoint₃ A' (d' i') (d₁' i)
def PGj : Prop := AGj fun _ _ _ _ A A' _ R e e' _ _ d _ d' => ∀ η, ∀ N ≤ R, IsCompatibleRootsOfUnity₃ 2 η → (∀ g ∈ N, IsInertiaFixingClasses A e (l := 2) 0 g.1 ∧ IsInertiaFixingClasses A' e' (l := 2) 0 g.2) → ∀ j, ∃ i, ∃ N₁ ≤ N, N₁.relIndex N ≠ 0 ∧ ∀ g ∈ N₁, ∃ x, HasValuesAtZero A η e 0 (d i) g.1 x 0 ∧ HasValuesAtZero A' η e' 0 (d' j) g.2 x 0
def RHj : Prop := AGj fun p _ X X' A A' n R _ _ _ _ d μ d' => ∀ j, ∃ i, ∃ N ≤ R, ∃ B, Birational₂.IsSubnormalUpToFiniteIndex (n + 1) B ∧ B.relIndex (R.map (X'.res.comp (MonoidHom.snd _ _))) ≠ 0 ∧ ContainsCommutatorsInKernel (N.map (X'.res.comp (MonoidHom.snd _ _))) B ∧
  ∀ g ∈ N, ∀ m (b : Fin (m + 2) → _) (b' : Fin (m + 2) → _) (φ φ' : Fin (m + 2) → ℕ → ℂ_[p]), (∀ t, MatchAlongGraph A R (b t) (b' t) ∧ IsFormSeriesOnSheet A (b t) (d i) (φ t) ∧ IsFormSeriesOnSheet A' (b' t) (d' j) (φ' t)) →
    KummerExponentsMatch X.ζ X'.ζ (X.res g.1, X'.res g.2) (if μ i = 1 then rs (d i).φ (d i).z φ else 0) (rs (d' j).φ (d' j).z φ')
def T5j : Prop := AGj fun p _ _ X' A A' _ R _ _ _ _ d μ d' => (∀ j, HasWildElementsOfLargeOrder (FixesValueRatiosAtPoint A' (d' j)) (R.map (X'.res.comp (MonoidHom.snd _ _)))) →
  ∃ (i j : _) (τ : padicAbsGaloisGroup p) (c : ℂ_[p]), μ i = 1 ∧ c ≠ 0 ∧ ∀ b b' a a', MatchAlongGraph A R b b' → HasValueAtPoint₂ A b (d i) a → HasValueAtPoint₂ A' b' (d' j) a' → a' = c * τ • a
def TUj : Prop := AHj fun p _ X X' A A' _ R => CuspsHavePulledBackPoles A A' R → ∃ τ : padicAbsGaloisGroup p, HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → X'.res s' = τ * X.res s * τ⁻¹
end ProPGrothendieck.CurvesOverTowers
