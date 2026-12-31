import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.M (HasConjugateTails)
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
structure Su (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  nn : Subgroup Q → ℕ
  odd : p ≠ 2
  pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e
  sf : ∀ O, 2 ≤ nn O
attribute [instance] Su.q1 Su.q2 Su.q3 Su.q4 Su.q5 Su.q6
structure LocalGaloisTower (k Q : Type) [Field k] [Group Q] [TopologicalSpace Q] where
  KK : Type
  [iF : Field KK]
  [iA : Algebra k KK]
  af : Q →* RingAut KK
  lin : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin k af
  inj : Function.Injective af
  alg : ∃ x ∈ fx k af ⊤, Algebra.IsAlgebraic k⟮x⟯ KK
attribute [instance] LocalGaloisTower.iF LocalGaloisTower.iA
structure ResidueDisc₂ (F : Type) [Field F] where
  W : ValuationSubring F
  A : Subring F
abbrev ResidueDisc₂.valuation {F : Type} [Field F] (W : ResidueDisc₂ F) := W.W.valuation
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F) (W : ResidueDisc₂ F)
variable (p) in
def PlaceLiesInLocalDisc (V : ValuationSubring F) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ ∀ a ∈ W.A, ∃ c : Qb p, V.valuation (a - algebraMap _ F c) < 1 ∧ (W.valuation a < 1 → ‖c‖ < 1)
def IsDiscParameter₂ (s : F) : Prop := IsSpecialFibrePoint₂ p v W.W ∧ IsParameterAt L W.W s ∧ (∀ a, a ∈ W.A ↔ a ∈ L ∧ v a ≤ 1 ∧ ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V) ∧ (∀ a ∈ W.A, a ∈ W.W) ∧ (∀ a ∈ L, (∃ b ∈ W.A, b ≠ 0 ∧ a * b ∈ W.A) ∧ (a ∈ W.W → ∃ b ∈ W.A, v (a - b) < 1)) ∧
  ∃ (h : s ∈ W.A) (φ : W.A →+* PowerSeries (Qb p)), φ ⟨s, h⟩ = PowerSeries.X ∧
  (∀ a : W.A, (∀ c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c) ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a))) ∧
    ∃ a' : W.A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)) ∧ (∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInLocalDisc p W V ∧ V.valuation (s - algebraMap _ _ c) < 1) ∧
  ∀ V (c : Qb p), PlaceLiesInLocalDisc p W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : W.A, ∃ b, HasSum (fun n => PowerSeries.coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s - algebraMap _ _ c) ∈ W.A
end
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK)
def Km (ζ : ℕ → Qb p) {O : Subgroup Y.Q} (e : O →* Multiplicative ℤ_[p]) (m : ℕ) (y : T.KK) : Prop := y ≠ 0 ∧ ∀ d : O, T.af d y = ζ m ^ (e d).toAdd.appr m • y
def IsLocalLeadApproximation (ζ : ℕ → Qb p) {O : Subgroup Y.Q} (e : O →* Multiplicative ℤ_[p]) (ξ : T.KK) (r : ℝ) : Prop := Continuous e ∧ ∀ᶠ m in atTop, ∀ y, Km T ζ e m y → v (p ^ m * D y / y - ξ) < r
def LocalGroupSubset : Set Y.Q := {d | ∀ a, v a ≤ 1 → v (T.af d a - a) < 1}
end
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (W : ResidueDisc₂ T.KK) (s : T.KK)
def LocalDiscRegularFunctions : Set T.KK := {a | ∃ c : Qb p, c ≠ 0 ∧ IsIntegral W.A (c • a)}
def IsLocalDiscPoint (z : T.KK → ℂ_[p]) : Prop := (∀ c : Qb p, z (algebraMap _ _ c) = c) ∧ (∀ a ∈ LocalDiscRegularFunctions T W, ∀ b ∈ LocalDiscRegularFunctions T W, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) ∧ ∀ a ∈ W.A, W.valuation a < 1 → ‖z a‖ < 1
structure IsUnbranchedDiscParameter₂ : Prop where
  dk : IsDiscParameter₂ v D (fx (Qb p) T.af ⊤) W s
  ur : ∀ V d, PlaceLiesInLocalDisc p W V → (∀ a, T.af d a ∈ V ↔ a ∈ V) → d = 1
def ty (z : T.KK → ℂ_[p]) (a : T.KK) (n : ℕ) : ℂ_[p] := z ((fun b => D b / D s)^[n] a) / n.factorial
variable {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p])
variable (O) in
def LiesOnSameLocalSheet (z z' : T.KK → ℂ_[p]) : Prop := IsLocalDiscPoint T W z ∧ IsLocalDiscPoint T W z' ∧ ∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → HasSum (fun n => ty T D s z a n * (z' s - z s) ^ n) (z' a)
def IsLocalFormApproximation (a : T.KK) (r : ℝ) : Prop := a ∈ LocalDiscRegularFunctions T W ∧ a ∈ fx (Qb p) T.af O ∧ IsLocalLeadApproximation T v D ζ l (a * D s) r
def IsLocalSimpleZero (z : T.KK → ℂ_[p]) : Prop := IsUnbranchedDiscParameter₂ T v D W s ∧ IsLocalDiscPoint T W z ∧ (∀ a r, IsLocalFormApproximation T v D ζ W s l a r → ‖z a‖ ≤ r) ∧ ∃ δ > 0, ∃ r, ∀ a, 0 < r ∧ (IsLocalFormApproximation T v D ζ W s l a r → δ ≤ ‖z (D a / D s)‖)
def MovesLocalPointTo (σ : RingAut T.KK) (z z' : T.KK → ℂ_[p]) : Prop := ∃ g : padicAbsGaloisGroup p, (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ ∀ a ∈ LocalDiscRegularFunctions T W, z' (σ a) = g • z a
def LocalTowerAutomorphisms (N : Subgroup (RingAut T.KK)) : Set (RingAut T.KK) := {τ | (τ ∈ N ∧ ∀ (c : T.KK) k, c ^ p ^ k = 1 → τ c = c) ∧ (∀ q, Commute τ (T.af q)) ∧ ∀ a, v (τ a) = v a}
def LocalAutomorphismCondition (σ : RingAut T.KK) : Prop := ∀ c : Qb p, ‖c‖ ≤ 1 → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1
def HasLocalZeroOrbit (N : Subgroup (RingAut T.KK)) (B : Set T.KK) (R : O → O → Prop) : Prop := Continuous l ∧ ∃ (W : Fin (Y.nn O) → _) (s : _ → _) (z : _ → _), ∀ i, (s i ∈ B ∧ IsLocalSimpleZero T v D ζ (W i) (s i) l (z i)) ∧ ∀ k,
  (∃ σ ∈ LocalTowerAutomorphisms T v N, ∃ κ : O, σ '' LocalDiscRegularFunctions T (W i) = LocalDiscRegularFunctions T (W k) ∧ MovesLocalPointTo T (W i) σ (z i) (z k ∘ T.af κ)) ∧ (i ≠ k → ∃ σ ∈ LocalTowerAutomorphisms T v N, LocalAutomorphismCondition T v σ ∧ ∃ κ : _ → O, (∀ j, σ '' LocalDiscRegularFunctions T (W j) = LocalDiscRegularFunctions T (W j) ∧ MovesLocalPointTo T (W j) σ (z j) (z j ∘ T.af (κ j))) ∧ R (κ i) (κ k))
end
def AW (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → Subgroup Y.Q → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D x (ζ : ℕ → Qb p) (O : OpenSubgroup Y.Q), IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → IsSmoothWithCoordinate v D (fx _ T.af ⊤) x → D x = 1 →
    (∀ d a, v (T.af d a) = v a) → (∀ d, d ∈ LocalGroupSubset T v) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → R p Y T v D ζ O.toSubgroup
def AllLocalLayersSmooth : Prop := AW fun _ _ _ T v D _ O => (∀ d a, D (T.af d a) = T.af d (D a)) ∧ ∃ s, IsSmoothWithCoordinate v D (fx _ T.af O) s
def LocalKummerFormExists : Prop := AW fun p _ _ T v D ζ O => ∀ (e : O →* Multiplicative ℤ_[p]) s m, Continuous e → IsSmoothWithCoordinate v D (fx _ T.af O) s → (∃ y, Km T ζ e m y) ∧ ∀ r y, Km T ζ e m y → v (p ^ m * D s) < r → IsLocalLeadApproximation T v D ζ e (p ^ m * D y / y) r
def LocalDiscPointsLemma : Prop := AW fun p _ _ T v D _ O => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → (∀ a ∈ LocalDiscRegularFunctions T W, D a / D s ∈ LocalDiscRegularFunctions T W) ∧ (∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsLocalDiscPoint T W z ∧ z s = c) ∧ (∀ a, a ∈ LocalDiscRegularFunctions T W ↔ ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V) ∧
  ∀ z, IsLocalDiscPoint T W z → (∀ a ∈ LocalDiscRegularFunctions T W, ‖z a‖ ≤ v a) ∧ (∀ d, (∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O) ∧ ∀ z', IsLocalDiscPoint T W z' → (z' s = z s → ∀ a ∈ W.A, z' a = z a) ∧
    ((∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → z' a = z a) → ∃ d ∈ O, ∀ a ∈ LocalDiscRegularFunctions T W, z' a = z (T.af d a))
def LocalSheetsOfOneRadius : Prop := AW fun p _ _ T v D _ O => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → ∃ ρ > (0 : ℝ), ∀ z, IsLocalDiscPoint T W z → (∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) ∧
  ∀ c : ℂ_[p], ‖c‖ < ρ → ∃ z', LiesOnSameLocalSheet T D W s O z z' ∧ z' s = z s + c
def LocalPoleRemovalLemma : Prop := AW fun p _ _ T v D ζ O => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ (l : O →* Multiplicative ℤ_[p]) m y, Continuous l → Km T ζ l m y → ∃ a, IsLocalFormApproximation T v D ζ W s l a (C / p ^ m) ∧ v a ≤ C ∧ ∀ z, IsLocalDiscPoint T W z →
  ∃ g ∈ fx (Qb p) T.af O, ∀ f, f = (g * y) ^ p ^ m → f ∈ LocalDiscRegularFunctions T W ∧ z f ≠ 0 ∧ ∀ n, ‖PowerSeries.coeff n (PowerSeries.mk (ty T D s z (D f / D s)) * (PowerSeries.mk (ty T D s z f))⁻¹) - ty T D s z a n‖ * ρ ^ n ≤ C / p ^ m
def LocalKummerRootsExist : Prop := AW fun p _ _ T v _ ζ O => ∀ m, (∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∃ y, Km T ζ l m y) ∧ ∀ N, ∀ σ ∈ LocalTowerAutomorphisms T v N, σ (algebraMap _ _ (ζ m)) = algebraMap _ _ (ζ m)
def LocalDiscEquivariance : Prop := AW fun p _ _ T v D ζ O => ∀ N W s (g : padicAbsGaloisGroup p), ∀ σ ∈ LocalTowerAutomorphisms T v N, IsUnbranchedDiscParameter₂ T v D W s → (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∃ W', IsUnbranchedDiscParameter₂ T v D W' (σ s) ∧ σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W' ∧ ∀ a, σ a ∈ W'.W ↔ a ∈ W.W) ∧
  ∀ W' s' z, IsUnbranchedDiscParameter₂ T v D W' s' → σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W' → IsLocalDiscPoint T W z → (∃ z', IsLocalDiscPoint T W' z' ∧ MovesLocalPointTo T W σ z z') ∧ ∀ z', MovesLocalPointTo T W σ z z' → (∀ c : Qb p, z' (algebraMap _ _ c) = c) → IsLocalDiscPoint T W' z' ∧
    (∀ l : O →* Multiplicative ℤ_[p], Continuous l → IsLocalSimpleZero T v D ζ W s l z → IsLocalSimpleZero T v D ζ W' s' l z') ∧ ∀ u u', IsLocalDiscPoint T W u → MovesLocalPointTo T W σ u u' → ‖u' s' - z' s'‖ = ‖u s - z s‖ ∧ ∀ ρ : ℝ,
      (∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) → ‖u s - z s‖ < ρ → LiesOnSameLocalSheet T D W s O z u → LiesOnSameLocalSheet T D W' s' O z' u'
def LocalZerosMoveWithClass : Prop := AW fun p _ _ T v D ζ O => ∀ W s (l : O →* Multiplicative ℤ_[p]) z, Continuous l → IsLocalSimpleZero T v D ζ W s l z → ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k in atTop, ∀ e : O →* Multiplicative ℤ_[p], Continuous e →
  ∃ z', LiesOnSameLocalSheet T D W s O z z' ∧ ‖z' s - z s‖ ≤ C / p ^ k ∧ IsLocalSimpleZero T v D ζ W s (l * e ^ p ^ k) z' ∧ ∀ z'', LiesOnSameLocalSheet T D W s O z z'' → ‖z'' s - z s‖ < ρ → IsLocalSimpleZero T v D ζ W s (l * e ^ p ^ k) z'' → z'' s = z' s
def N7 : Prop := AW fun p _ _ T v D ζ O => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → ∃ C : ℕ, ∀ N (l : O →* Multiplicative ℤ_[p]) z z' (k : ℕ) (κ κ' : O), ∀ σ ∈ LocalTowerAutomorphisms T v N, Continuous l → LiesOnSameLocalSheet T D W s O z z' → ‖z' s - z s‖ * p ^ (k + C) ≤ 1 → σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W →
  MovesLocalPointTo T W σ z (z ∘ T.af κ) → MovesLocalPointTo T W σ z' (z' ∘ T.af κ') → (p : ℤ_[p]) ^ k ∣ (l κ').toAdd - (l κ).toAdd ∧ (IsLocalSimpleZero T v D ζ W s l z → (p : ℤ_[p]) ^ (2 * k) ∣ (l κ').toAdd - (l κ).toAdd)
def LocalDiscAuxiliaryLemma : Prop := AW fun p _ _ T v D ζ O => ∀ N B (𝓛 : Subgroup (O →* Multiplicative ℤ_[p])), ∀ l ∈ 𝓛, (HasLocalZeroOrbit T v D ζ l N B fun a b => ∃ e ∈ 𝓛, Continuous e ∧ e a ≠ e b) → ∃ l₀ ∈ 𝓛, ∃ k : ℕ, Continuous l₀ ∧
  ∀ e : O →* Multiplicative ℤ_[p], Continuous e → (∀ y, (p : ℤ_[p]) ^ k ∣ (e y).toAdd - (l₀ y).toAdd) → HasLocalZeroOrbit T v D ζ e N B fun a b => e a ≠ e b
def LocalTailsAtZeros : Prop := AW fun p _ Y T v D ζ O => ∀ N (B : IntermediateField (Qb p) T.KK) (l : O →* Multiplicative ℤ_[p]), B ≤ fx _ T.af O → (HasLocalZeroOrbit T v D ζ l N B fun a b => l a ≠ l b) → ∀ᶠ m in atTop, ∀ y, Km T ζ l m y →
  ∃ (d : O) (k : ℕ), IsPrimitiveRoot (ζ m ^ (l d).toAdd.appr m) (p ^ (k + 1)) ∧ HasConjugateTails N (B⟮y⟯.restrictScalars (Qb p)) (T.af d) k (Y.nn O)
open Polynomial
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ ϱ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (W : ResidueDisc₂ T.KK)
def CyclicTowerLevel₂ (k : ℕ) : Subgroup Y.Q := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ
def LocalLevelSet (k : ℕ) : Set Y.Q := LocalGroupSubset T v ∩ CyclicTowerLevel₂ τ k
def IsPointOverUnramifiedTower (z : T.KK → ℂ_[p]) : Prop := IsLocalDiscPoint T W z ∧ ∀ a ∈ LocalDiscRegularFunctions T W, (∀ d ∈ LocalGroupSubset T v, T.af d a = a) → W.valuation a < 1 → ‖z a‖ < 1
def IsLocalLevelParameter (k : ℕ) (u : T.KK) : Prop := k ≠ 0 ∧ Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (1 + ϱ k • (u - 1)) ∧ u ∈ LocalDiscRegularFunctions T W ∧ u⁻¹ ∈ LocalDiscRegularFunctions T W ∧ W.valuation (u - 1) < 1
def th (u a : T.KK) : T.KK := u * D a / D u
def dh (c : Qb p) (u a : T.KK) : T.KK := (1 + c • (u - 1)) * D a / D u
def LocalPointRelation (z z' : T.KK → ℂ_[p]) : Prop := ∀ a ∈ LocalDiscRegularFunctions T W, z a = z' a
def KeepsLocalDiscAndPoints (σ : RingAut T.KK) : Prop := σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W ∧ ∀ z, IsPointOverUnramifiedTower T v W z → ∃ z', IsPointOverUnramifiedTower T v W z' ∧ MovesLocalPointTo T W σ z z'
def HasLocalSheetsOfRadius (N : Subgroup (RingAut T.KK)) (P : Subgroup Y.Q) (b : ℕ) (u : T.KK) (η : ℝ) (r : (T.KK → ℂ_[p]) → (T.KK → ℂ_[p]) → Prop) : Prop := ∀ z, IsPointOverUnramifiedTower T v W z → (∀ z', IsPointOverUnramifiedTower T v W z' → LocalPointRelation T W z z' → r z z') ∧
  (∀ c, ‖c - z u‖ ≤ (p : ℝ) ^ (-η) → ∃ z', r z z' ∧ z' u = c) ∧ (∀ d ∈ LocalLevelSet T v τ b, r z (z ∘ T.af d) ↔ d ∈ P) ∧ (∀ a ∈ LocalDiscRegularFunctions T W, (∀ d ∈ LocalLevelSet T v τ b, d ∈ P → T.af d a = a) →
    ∃ c : ℕ → ℂ_[p], c 1 * z u = z (th T D u a) ∧ (∀ n, ‖c n‖ * (p : ℝ) ^ (-(η - 1 / p ^ b) * n) ≤ v a) ∧ ∀ z', r z z' → HasSum (fun n => c n * (z' u - z u) ^ n) (z' a)) ∧
  ∀ z', r z z' → IsPointOverUnramifiedTower T v W z' ∧ r z' z ∧ (∀ z'', r z' z'' → r z z'') ∧ ‖z' u - z u‖ ≤ (p : ℝ) ^ (-η) ∧ (∀ d ∈ LocalGroupSubset T v, r (z ∘ T.af d) (z' ∘ T.af d)) ∧
    ∀ σ ∈ LocalTowerAutomorphisms T v N, KeepsLocalDiscAndPoints T v W σ → ∀ y y', IsPointOverUnramifiedTower T v W y → IsPointOverUnramifiedTower T v W y' → MovesLocalPointTo T W σ z y → MovesLocalPointTo T W σ z' y' → r y y'
def IsLocalCoordinateRoot (n : ℕ) (u : T.KK) (z : T.KK → ℂ_[p]) (ρ : Qb p) : Prop := ‖(ρ : ℂ_[p]) ^ p ^ n - (z u - 1)‖ ≤ (p : ℝ)⁻¹
def PointNearnessCondition (n : ℕ) (u : T.KK) (η : ℝ) (z : T.KK → ℂ_[p]) (w : Qb p) : Prop := IsPointOverUnramifiedTower T v W z ∧ ∀ ρ, IsLocalCoordinateRoot T n u z ρ → ValuationAtLeast₂ (ρ - w) η
def IsLocalArtinSchreierCovering (j : ℕ) (u : T.KK) (ε : Y.Q → ℕ) (y : T.KK) (g a : ℕ → Qb p) (c : Qb p) : Prop := y ∈ LocalDiscRegularFunctions T W ∧ (∀ d ∈ LocalLevelSet T v τ j, T.af d y = ζ 1 ^ ε d • y) ∧ 1 < ‖c‖ ∧ (∀ n, ‖a n‖ ≤ ‖c‖ ∧ ‖g n‖ ≤ 1) ∧ ‖g 0‖ = 1 ∧
  FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range g ∪ Set.range a)) ∧ ∀ z (A : ℂ_[p]), IsPointOverUnramifiedTower T v W z → z y = (∑' n, g n * (z u - 1) ^ n) * (1 + (ζ 1 - 1) * A) → ‖A ^ p - A - ∑' n, a n * (z u - 1) ^ n‖ < 1
def PointRelationCondition (r : (T.KK → ℂ_[p]) → (T.KK → ℂ_[p]) → Prop) (b : ℕ) (σ : RingAut T.KK) (z : T.KK → ℂ_[p]) (κ : Y.Q) : Prop := κ ∈ LocalLevelSet T v τ b ∧ ∃ z', IsPointOverUnramifiedTower T v W z' ∧ MovesLocalPointTo T W σ z z' ∧ r z' (z ∘ T.af κ)
def LocalSubgroupMapCondition (H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b
end
def ForAllCyclicTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (_ _ : ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → Prop) : Prop :=
  AW fun p _ Y T v D ζ _ => ∀ (ϱ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) T₀ m, ‖ϱ 0‖ ≤ 1 → (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ p ^ 2 → (∀ k, ϱ (k + 1) ^ p = ϱ k ∧ ∃ y, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ v (y - 1) ≤ ‖ϱ k‖) →
    m ∈ fx (Qb p) T.af ⊤ → v m = 1 → IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (ϱ 0 • m) ‖ϱ 0‖ → τ T₀ = ofAdd 1 → R p Y T v D ζ ϱ τ T₀ m
def ForAllLocalCyclicData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (_ _ : ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  ForAllCyclicTowers fun p _ Y T v D ζ ϱ τ T₀ m => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → W.valuation (m / D s) = 1 → R p Y T v D ζ ϱ τ T₀ m W s
def C2 : Prop := ForAllCyclicTowers fun p _ _ T v D ζ ϱ τ T₀ _ => ∀ u b, b ≠ 0 → Km T ζ (τ.comp (⊤ : Subgroup _).subtype) b (1 + ϱ b • (u - 1)) → v u ≤ 1 → v (1 + ϱ b • (u - 1)) = 1 → IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ b)) u ∧
  ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ b), ∀ i < b, v (T.af (T₀ ^ p ^ i) a - a - ((ζ (b - i) - 1) / ϱ b) • dh T D (ϱ b) u a) ≤ ‖(ζ (b - i) - 1) / ϱ b‖ ^ 2 * v a
def C3 : Prop := ForAllLocalCyclicData fun p _ _ T v D ζ ϱ τ _ _ W s => (∀ z, IsLocalDiscPoint T W z → (∃ d, IsPointOverUnramifiedTower T v W (z ∘ T.af d)) ∧ (IsPointOverUnramifiedTower T v W z → ∀ d, IsPointOverUnramifiedTower T v W (z ∘ T.af d) ↔ d ∈ LocalGroupSubset T v)) ∧ ∀ k ≠ 0, (∃ u, IsLocalLevelParameter T ζ ϱ τ W k u) ∧ ∀ u, IsLocalLevelParameter T ζ ϱ τ W k u →
  v u = 1 ∧ D s / D u ∈ LocalDiscRegularFunctions T W ∧ v (p ^ k * D u) * ‖ϱ k‖ = ‖ϱ 0‖ ∧ (∀ c : ℂ_[p], ‖c - 1‖ < 1 ↔ ∃ z, IsPointOverUnramifiedTower T v W z ∧ z u = c) ∧ (∀ z z', IsPointOverUnramifiedTower T v W z → IsPointOverUnramifiedTower T v W z' → ‖z s - z' s‖ * ‖ϱ 0‖ = ‖(1 + ϱ k * (z u - 1)) ^ p ^ k - (1 + ϱ k * (z' u - 1)) ^ p ^ k‖ ∧
    (z u = z' u → ∃ d ∈ LocalLevelSet T v τ k, LocalPointRelation T W z' (z ∘ T.af d))) ∧ ∀ a ∈ LocalDiscRegularFunctions T W, (∀ d ∈ LocalLevelSet T v τ k, T.af d a = a) → ∃ c : ℕ → Qb p, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range c)) ∧ IsGreatest (Set.range fun n => ‖c n‖) (v a) ∧
      (v a ≤ 1 → W.valuation (a - algebraMap _ _ (c 0)) < 1) ∧ ∀ z, IsPointOverUnramifiedTower T v W z → HasSum (fun n => c n * (z u - 1) ^ n) (z a) ∧ HasSum (fun n => (n + 1 : ℕ) * c (n + 1) * (z u - 1) ^ n) (z (D a / D u))
def LocalDiscAuxiliaryStatement : Prop := ForAllLocalCyclicData fun p _ Y T v D ζ ϱ τ _ _ W _ => ∀ P : OpenNormalSubgroup Y.Q, ∀ᶠ n : ℕ in atTop, ∀ᶠ b : ℕ in atTop, ∀ u N, IsLocalLevelParameter T ζ ϱ τ W b u → ∃ r, HasLocalSheetsOfRadius T v D τ W N P.toSubgroup b u (n / p ^ b) r
def C7 : Prop := ForAllLocalCyclicData fun p _ Y T v _ ζ ϱ τ _ _ W _ => ∀ (P : OpenNormalSubgroup Y.Q) k j u (ε : Y.Q → ℕ), k + 3 ≤ j → IsLocalLevelParameter T ζ ϱ τ W j u → (∀ a ∈ LocalLevelSet T v τ k, (a ∈ P → p ∣ ε a) ∧ ∀ b ∈ LocalLevelSet T v τ k, ε (a * b) ≡ ε a + ε b [MOD p]) →
  (∃ a ∈ LocalGroupSubset T v, τ a = 1 ∧ ¬ p ∣ ε a) → ∃ y g a n, IsLocalArtinSchreierCovering T v ζ τ W j u ε y g a (a n) ∧ ¬ p ∣ n ∧ ‖a n‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j)
def CharacterReadAtRoot₂ : Prop := ForAllLocalCyclicData fun p _ _ T v D ζ ϱ τ _ _ W _ => ∀ N P (j b n e M : ℕ) u U r K₁ K ϖ ε y g a c (μ : ℝ), j ≤ b → IsLocalLevelParameter T ζ ϱ τ W j u → IsLocalLevelParameter T ζ ϱ τ W b U → HasLocalSheetsOfRadius T v D τ W N P b U (n / p ^ b) r → LocalFieldPairCondition K₁ K e (b - j) ϖ → IsLocalArtinSchreierCovering T v ζ τ W j u ε y g a c →
  (∀ d ∈ LocalLevelSet T v τ b, d ∈ P → p ∣ ε d) → (∀ i, g i ∈ K₁ ∧ a i ∈ K₁) → HasValuationEq c (-(M / e)) → M * p ^ j < n * e → (n + 3) * p ^ 2 < p ^ j → 0 < μ → ∃ (A : (Qb p)[X]) (t : ℕ → Qb p), (∀ i, A.coeff i ∈ K ∧ PadicElementCondition (t i) ∧
    ValuationAtLeast₂ (ϖ ^ M * A.coeff i - t i) (1 / (e * p ^ (b - j))) ∧ (i * μ ≤ 1 → ‖t i ^ p ^ (b - j) - ϖ ^ (M * p ^ (b - j)) * a i‖ < 1)) ∧ ∀ σ ∈ LocalTowerAutomorphisms T v N, ∀ (h : Qb p ≃ₐ[K] Qb p) z w κ Y', (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (h c)) →
      σ u = u → σ y = y → ValuationAtLeast₂ w μ → PointNearnessCondition T v W (b - j) u ((n + 1) / p ^ b) z w → h w = w → PointRelationCondition T v τ W r b σ z κ → Y' ^ p - Y' = A.eval w → ‖h Y' - Y' - ε κ‖ < 1
def LocalSheetsToOrbit : Prop := ForAllCyclicTowers fun p _ Y T v D ζ ϱ τ _ m => ∀ N (H : OpenSubgroup Y.Q) (P : OpenNormalSubgroup Y.Q) (b A n : ℕ) (J : Type) [Finite J] (l : ↥(H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p]) (W : J → _) (s U : _ → T.KK) (η : ℝ)
  (r : _ → _ → _ → Prop) (Z : Subgroup (RingAut T.KK)) (ρ : Z →* Equiv.Perm (Qb p)) (R : _ → Set (Qb p)) (a : _ → _ → Qb p → Prop) (𝓔 𝓖 : Set (Y.Q → ℤ_[p])) (B : Set T.KK), 𝓔 ⊆ 𝓖 → (∀ j, s j ∈ B) → Continuous l → P.toSubgroup ≤ H →
  (∀ q, ∃ o ∈ H.toSubgroup ⊓ τ.ker, o⁻¹ * q ∈ LocalGroupSubset T v) → (∀ d ∈ LocalLevelSet T v τ b, ∃ d' ∈ LocalGroupSubset T v, τ d' = 1 ∧ d⁻¹ * d' ∈ P) → (∀ q : Y.Q, q ^ p ^ A ∈ H) → Y.nn (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) * p ^ b = Nat.card J * n * (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b).index →
  (∀ j k, ∃ Φ ∈ LocalTowerAutomorphisms T v N, Φ '' LocalDiscRegularFunctions T (W j) = LocalDiscRegularFunctions T (W k) ∧ ∃ z z', ∃ w ∈ R j, ∃ w' ∈ R k, ∃ κ ∈ H.toSubgroup ⊓ CyclicTowerLevel₂ τ b, a j z w ∧ a k z' w' ∧ IsLocalSimpleZero T v D ζ (W j) (s j) l z ∧ IsLocalSimpleZero T v D ζ (W k) (s k) l z' ∧ MovesLocalPointTo T (W j) Φ z (z' ∘ T.af κ)) →
  1 < n → (∀ E ∈ 𝓔, LocalSubgroupMapCondition (CyclicTowerLevel₂ τ b) E ∧ ∀ d ∈ P, d ∈ CyclicTowerLevel₂ τ b → (p : ℤ_[p]) ^ (A + 2) ∣ E d) → (∃ E ∈ 𝓔, ∃ d ∈ LocalLevelSet T v τ b, ¬ (p : ℤ_[p]) ∣ E d) →
  (∀ γ ∈ LocalGroupSubset T v, τ γ = 1 → γ ∉ H → ∃ E ∈ 𝓖, ∃ k : ℕ, ∃ o ∈ LocalLevelSet T v τ b, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) E ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o ∧ ∀ d ∈ P, d ∈ CyclicTowerLevel₂ τ b → (p : ℤ_[p]) ^ k ∣ E d) →
  (∀ j, IsUnbranchedDiscParameter₂ T v D (W j) (s j) ∧ (W j).valuation (m / D (s j)) = 1 ∧ IsLocalLevelParameter T ζ ϱ τ (W j) b (U j) ∧ HasLocalSheetsOfRadius T v D τ (W j) N P.toSubgroup b (U j) η (r j) ∧ (R j).ncard = n ∧
    (∀ σ : Z, σ.1 ∈ LocalTowerAutomorphisms T v N ∧ LocalAutomorphismCondition T v σ ∧ KeepsLocalDiscAndPoints T v (W j) σ ∧ ∀ k, (∀ w ∈ R j, ρ σ w = w) → ∀ w ∈ R k, ρ (σ ^ p) w = w) ∧ ∀ w ∈ R j, (∃ z, a j z w) ∧ (∀ w', w' ∈ R j ↔ ∃ σ, ρ σ w = w') ∧
      (∀ z, a j z w → IsPointOverUnramifiedTower T v (W j) z ∧ (∀ w' ∈ R j, ∀ z', a j z' w' → (w' = w ↔ ∃ κ ∈ LocalLevelSet T v τ b, r j z' (z ∘ T.af κ))) ∧ (∀ κ ∈ LocalLevelSet T v τ b, a j (z ∘ T.af κ) w) ∧
        (∀ (σ : Z) z', IsPointOverUnramifiedTower T v (W j) z' → MovesLocalPointTo T (W j) σ z z' → a j z' (ρ σ w)) ∧ ∃ z', r j z z' ∧ a j z' w ∧ IsLocalSimpleZero T v D ζ (W j) (s j) l z' ∧ ∀ z'', r j z z'' → IsLocalSimpleZero T v D ζ (W j) (s j) l z'' → z'' (U j) = z' (U j)) ∧
      (∀ ε : Y.Q → ZMod p, (∀ d ∈ LocalLevelSet T v τ b, (d ∈ P → ε d = 0) ∧ ∀ d' ∈ LocalLevelSet T v τ b, ε (d * d') = ε d + ε d') → (∃ d ∈ LocalLevelSet T v τ b, ε d ≠ 0) → ∀ w' ∈ R j, w' ≠ w → ∃ σ : Z, (∀ y ∈ R j, ρ σ y = y) ∧
        ∀ z z' κ κ', a j z w → a j z' w' → PointRelationCondition T v τ (W j) (r j) b σ z κ → PointRelationCondition T v τ (W j) (r j) b σ z' κ' → ε κ ≠ ε κ') ∧ ∀ k ≠ j, ∀ y ∈ R k, (∀ σ, ρ σ w = w ↔ ρ σ y = y) → ∃ E ∈ 𝓔, ∃ σ₀ σ : Z,
        (∀ c ∈ R j ∪ R k, ρ σ c = c) ∧ ∀ (z : Fin 4 → _) (κ : Fin 4 → _), (∀ i, a (![j, j, k, k] i) (z i) (![ρ σ₀ w, w, ρ σ₀ y, y] i) ∧ PointRelationCondition T v τ (W (![j, j, k, k] i)) (r (![j, j, k, k] i)) b σ (z i) (κ i)) →
          ¬ (p : ℤ_[p]) ∣ E (κ 0) - E (κ 1) - E (κ 2) + E (κ 3)) → HasLocalZeroOrbit T v D ζ l N B fun c d => ∃ E ∈ 𝓖, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) E ∧ E c ≠ E d
def OfL : Prop := (AllLocalLayersSmooth → LocalKummerFormExists) ∧ (LocalDiscPointsLemma → LocalSheetsOfOneRadius ∧ (LocalSheetsOfOneRadius → LocalPoleRemovalLemma)) ∧ (LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance) ∧ (LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalZerosMoveWithClass ∧ (LocalDiscEquivariance → N7 ∧ LocalTailsAtZeros ∧ (LocalZerosMoveWithClass → N7 → LocalDiscAuxiliaryLemma))) ∧
  (AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → C2 ∧ C3 ∧ (C2 → C3 → LocalDiscAuxiliaryStatement ∧ C7 ∧ CharacterReadAtRoot₂ ∧ LocalSheetsToOrbit))
end ProPGrothendieck.CurveTowers.T.L
