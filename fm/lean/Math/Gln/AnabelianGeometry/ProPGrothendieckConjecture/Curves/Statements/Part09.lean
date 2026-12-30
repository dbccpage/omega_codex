import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.M AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (W : ValuationSubring T.KK) (s : T.KK)
def DiscRegularFunctions₂ : Set T.KK := {a | ∃ c : Qb p, c ≠ 0 ∧ IsIntegral (Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)) (c • a)}
def IsDiscPoint₂ (z : T.KK → ℂ_[p]) : Prop := (∀ c : Qb p, z (algebraMap _ _ c) = c) ∧ (∀ a ∈ DiscRegularFunctions₂ T x W, ∀ b ∈ DiscRegularFunctions₂ T x W, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) ∧ ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, W.valuation a < 1 → ‖z a‖ < 1
def DiscAuxiliaryCondition : Prop := IsSpecialFibrePoint₂ p v W ∧ s ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ IsParameterAt (fx (Qb p) T.af ⊤) W s
def ty (z : T.KK → ℂ_[p]) (a : T.KK) (n : ℕ) : ℂ_[p] := z ((fun b => D b / D s)^[n] a) / n.factorial
variable {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p])
variable (O) in
def LiesOnSameSheet₂ (z z' : T.KK → ℂ_[p]) : Prop := IsDiscPoint₂ T x W z ∧ IsDiscPoint₂ T x W z' ∧ ∀ a ∈ DiscRegularFunctions₂ T x W, a ∈ fx (Qb p) T.af O → HasSum (fun n => ty T D s z a n * (z' s - z s) ^ n) (z' a)
def IsFormApproximation (a : T.KK) (r : ℝ) : Prop := a ∈ DiscRegularFunctions₂ T x W ∧ a ∈ fx (Qb p) T.af O ∧ IsLeadApproximation T v D ζ l (a * D s) r
def IsSimpleZeroOfForm (z : T.KK → ℂ_[p]) : Prop := DiscAuxiliaryCondition T v x W s ∧ IsDiscPoint₂ T x W z ∧ (∀ a r, IsFormApproximation T v D x ζ W s l a r → ‖z a‖ ≤ r) ∧ ∃ δ > 0, ∃ r, ∀ a, 0 < r ∧ (IsFormApproximation T v D x ζ W s l a r → δ ≤ ‖z (D a / D s)‖)
def MovesPointTo₂ (σ : RingAut T.KK) (z z' : T.KK → ℂ_[p]) : Prop := ∃ g : padicAbsGaloisGroup p, (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ ∀ a ∈ DiscRegularFunctions₂ T x W, z' (σ a) = g • z a
def TowerAutomorphismsOver (N : Subfield T.KK) : Set (RingAut T.KK) := {τ | (∀ a ∈ N, τ a = a) ∧ (∀ q, Commute τ (T.af q)) ∧ ∀ a, v (τ a) = v a}
def TowerAutomorphismCondition (σ : RingAut T.KK) : Prop := ∀ c : Qb p, ‖c‖ ≤ 1 → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1
def HasSimpleZeroOrbit (N : Subfield T.KK) (R : O → O → Prop) : Prop := Continuous l ∧ ∃ (W : Fin (O.index * (2 * Y.g - 2)) → _) (s : _ → _) (z : _ → _), ∀ i, IsSimpleZeroOfForm T v D x ζ (W i) (s i) l (z i) ∧ ∀ k,
  (∃ σ ∈ TowerAutomorphismsOver T v N, ∃ κ : O, σ '' DiscRegularFunctions₂ T x (W i) = DiscRegularFunctions₂ T x (W k) ∧ MovesPointTo₂ T x (W i) σ (z i) (z k ∘ T.af κ)) ∧ (i ≠ k → ∃ σ ∈ TowerAutomorphismsOver T v N, TowerAutomorphismCondition T v σ ∧ ∃ κ : _ → O, (∀ j, σ '' DiscRegularFunctions₂ T x (W j) = DiscRegularFunctions₂ T x (W j) ∧ MovesPointTo₂ T x (W j) σ (z j) (z j ∘ T.af (κ j))) ∧ R (κ i) (κ k))
end
def ForAllDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → Subgroup Y.Q → Prop) : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) (O : OpenSubgroup Y.Q),
  Gd v D (fx _ T.af ⊤) x → (∀ d a, v (T.af d a) = v a) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → R p Y T v D x ζ O.toSubgroup
def DiscPointsLemma : Prop := ForAllDiscData fun p _ _ T v D x _ O => ∀ W s, DiscAuxiliaryCondition T v x W s → (∀ a ∈ DiscRegularFunctions₂ T x W, D a / D s ∈ DiscRegularFunctions₂ T x W) ∧ (∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsDiscPoint₂ T x W z ∧ z s = c) ∧ (∀ a, a ∈ DiscRegularFunctions₂ T x W ↔ ∀ V, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → a ∈ V) ∧
  ∀ z, IsDiscPoint₂ T x W z → (∀ a ∈ DiscRegularFunctions₂ T x W, ‖z a‖ ≤ v a) ∧ (∀ d, (∀ a ∈ DiscRegularFunctions₂ T x W, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O) ∧ ∀ z', IsDiscPoint₂ T x W z' → (z' s = z s → ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, z' a = z a) ∧
    ((∀ a ∈ DiscRegularFunctions₂ T x W, a ∈ fx (Qb p) T.af O → z' a = z a) → ∃ d ∈ O, ∀ a ∈ DiscRegularFunctions₂ T x W, z' a = z (T.af d a))
def SheetsOfOneRadius₂ : Prop := ForAllDiscData fun p _ _ T v D x _ O => ∀ W s, DiscAuxiliaryCondition T v x W s → ∃ ρ > (0 : ℝ), ∀ z, IsDiscPoint₂ T x W z → (∀ a ∈ DiscRegularFunctions₂ T x W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) ∧
  ∀ c : ℂ_[p], ‖c‖ < ρ → ∃ z', LiesOnSameSheet₂ T D x W s O z z' ∧ z' s = z s + c
def PoleRemovalLemma : Prop := ForAllDiscData fun p _ _ T v D x ζ O => ∀ W s, DiscAuxiliaryCondition T v x W s → ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ (l : O →* Multiplicative ℤ_[p]) m y, Continuous l → Km T ζ l m y → ∃ a, IsFormApproximation T v D x ζ W s l a (C / p ^ m) ∧ v a ≤ C ∧ ∀ z, IsDiscPoint₂ T x W z →
  ∃ g ∈ fx (Qb p) T.af O, ∀ f, f = (g * y) ^ p ^ m → f ∈ DiscRegularFunctions₂ T x W ∧ z f ≠ 0 ∧ ∀ n, ‖coeff n (PowerSeries.mk (ty T D s z (D f / D s)) * (PowerSeries.mk (ty T D s z f))⁻¹) - ty T D s z a n‖ * ρ ^ n ≤ C / p ^ m
def KummerRootsExist₂ : Prop := ForAllDiscData fun p _ _ T v _ _ ζ O => ∀ m, (∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∃ y, Km T ζ l m y) ∧ ∀ N, ∀ σ ∈ TowerAutomorphismsOver T v N, σ (algebraMap _ _ (ζ m)) = algebraMap _ _ (ζ m)
def DiscEquivariance : Prop := ForAllDiscData fun p _ _ T v D x ζ O => ∀ N W s (g : padicAbsGaloisGroup p), ∀ σ ∈ TowerAutomorphismsOver T v N, DiscAuxiliaryCondition T v x W s → (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∃ W', DiscAuxiliaryCondition T v x W' (σ s) ∧ σ '' DiscRegularFunctions₂ T x W = DiscRegularFunctions₂ T x W' ∧ ∀ a, σ a ∈ W' ↔ a ∈ W) ∧
  ∀ W' s' z, DiscAuxiliaryCondition T v x W' s' → σ '' DiscRegularFunctions₂ T x W = DiscRegularFunctions₂ T x W' → IsDiscPoint₂ T x W z → (∃ z', IsDiscPoint₂ T x W' z' ∧ MovesPointTo₂ T x W σ z z') ∧ ∀ z', MovesPointTo₂ T x W σ z z' → (∀ c : Qb p, z' (algebraMap _ _ c) = c) → IsDiscPoint₂ T x W' z' ∧
    (∀ l : O →* Multiplicative ℤ_[p], Continuous l → IsSimpleZeroOfForm T v D x ζ W s l z → IsSimpleZeroOfForm T v D x ζ W' s' l z') ∧ ∀ u u', IsDiscPoint₂ T x W u → MovesPointTo₂ T x W σ u u' → ‖u' s' - z' s'‖ = ‖u s - z s‖ ∧ ∀ ρ : ℝ,
      (∀ a ∈ DiscRegularFunctions₂ T x W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) → ‖u s - z s‖ < ρ → LiesOnSameSheet₂ T D x W s O z u → LiesOnSameSheet₂ T D x W' s' O z' u'
def ZerosMoveWithClass : Prop := ForAllDiscData fun p _ _ T v D x ζ O => ∀ W s (l : O →* Multiplicative ℤ_[p]) z, Continuous l → IsSimpleZeroOfForm T v D x ζ W s l z → ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k in atTop, ∀ e : O →* Multiplicative ℤ_[p], Continuous e →
  ∃ z', LiesOnSameSheet₂ T D x W s O z z' ∧ ‖z' s - z s‖ ≤ C / p ^ k ∧ IsSimpleZeroOfForm T v D x ζ W s (l * e ^ p ^ k) z' ∧ ∀ z'', LiesOnSameSheet₂ T D x W s O z z'' → ‖z'' s - z s‖ < ρ → IsSimpleZeroOfForm T v D x ζ W s (l * e ^ p ^ k) z'' → z'' s = z' s
def N7 : Prop := ForAllDiscData fun p _ _ T v D x ζ O => ∀ W s, DiscAuxiliaryCondition T v x W s → ∃ C : ℕ, ∀ N (l : O →* Multiplicative ℤ_[p]) z z' (k : ℕ) (κ κ' : O), ∀ σ ∈ TowerAutomorphismsOver T v N, Continuous l → LiesOnSameSheet₂ T D x W s O z z' → ‖z' s - z s‖ * p ^ (k + C) ≤ 1 → σ '' DiscRegularFunctions₂ T x W = DiscRegularFunctions₂ T x W →
  MovesPointTo₂ T x W σ z (z ∘ T.af κ) → MovesPointTo₂ T x W σ z' (z' ∘ T.af κ') → (p : ℤ_[p]) ^ k ∣ (l κ').toAdd - (l κ).toAdd ∧ (IsSimpleZeroOfForm T v D x ζ W s l z → (p : ℤ_[p]) ^ (2 * k) ∣ (l κ').toAdd - (l κ).toAdd)
def DiscAuxiliaryLemma : Prop := ForAllDiscData fun p _ _ T v D x ζ O => ∀ N (l : O →* Multiplicative ℤ_[p]), (HasSimpleZeroOrbit T v D x ζ l N fun a b => ∃ e : O →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ e b) → ∃ (l₀ : O →* Multiplicative ℤ_[p]) (k : ℕ), Continuous l₀ ∧
  ∀ e : O →* Multiplicative ℤ_[p], Continuous e → (∀ y, (p : ℤ_[p]) ^ k ∣ (e y).toAdd - (l₀ y).toAdd) → HasSimpleZeroOrbit T v D x ζ e N fun a b => e a ≠ e b
def TailsAtZeros : Prop := ForAllDiscData fun p _ _ T v D x ζ O => ∀ N (l : O →* Multiplicative ℤ_[p]), (HasSimpleZeroOrbit T v D x ζ l N fun a b => l a ≠ l b) → ∀ᶠ m in atTop, ∀ (θ : ℂ_[p]) ψ, IsPrimitiveRoot θ (p ^ m) → (∀ y, ψ y = θ ^ (l y).toAdd.appr m) → CharacterHasAllTails T N O ψ
def DiscMainLemma : Prop := ForAllDiscData fun p _ Y T v D x ζ S => ∀ N, IsNormalFormOfCurve T N → IsTowerFrame T v D x ⊤ → M.HasGenericSimpleZeros T v D N → (∀ q, ∃ s ∈ S, s⁻¹ * q ∈ AuxiliaryGroupSubset T v) → ∃ (O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]), O.toSubgroup ≤ S ∧
  HasSimpleZeroOrbit T v D x ζ l N fun a b => ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ e b
def OfO : Prop := (ResidueDiscLemma → DiscPointsLemma ∧ (DiscPointsLemma → SheetsOfOneRadius₂ ∧ (SheetsOfOneRadius₂ → PoleRemovalLemma))) ∧ (ResidueDiscLemma → DiscPointsLemma → SheetsOfOneRadius₂ → PoleRemovalLemma → KummerRootsExist₂ → DiscEquivariance) ∧ (DiscPointsLemma → SheetsOfOneRadius₂ → PoleRemovalLemma → KummerRootsExist₂ → ZerosMoveWithClass ∧ (DiscEquivariance → N7 ∧ TailsAtZeros ∧ (ZerosMoveWithClass → N7 → DiscAuxiliaryLemma))) ∧ (TowerFrameLemma → DiscMainLemma → DiscAuxiliaryLemma → TailsAtZeros → OneOrbitDistinctCharacters)
end ProPGrothendieck.CurveTowers.O
