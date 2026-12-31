import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
structure CurveWithCusps {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) where
  J : Subgroup X.Au
  C : Set X.ValuationRings
  lv : ∃ S : Set X.Ω, S.Finite ∧ J = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ∧ ∃ t ∈ S, Transcendental (Qb p) t
  st : ∀ V ∈ C, IsPlaceTrivialOnConstants ℚ_[p] V ∧ ∀ s ∈ J, s • V ∈ C
  fin : ∃ T : Set X.ValuationRings, T.Finite ∧ ∀ V ∈ C, ∃ s ∈ J, s • V ∈ T
namespace CurveWithCusps
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X')
def IsCoveringGroup (H : Subgroup X.Au) : Prop := H ≤ A.J ∧ AutomorphismCondition X (· ∈ H) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ A.C → ∀ s ∈ A.J, s • V = V → s ∈ H
def K : Subgroup X.Au := sInf {H | A.IsCoveringGroup H}
def IsCoveringWithSameCusps (A₁ : CurveWithCusps X) : Prop := A.IsCoveringGroup A₁.J ∧ A₁.C = A.C
def IsHomExtendedByZero {M : Type} [AddCommGroup M] (𝓕 : Filter M) (l : X.Au → M) : Prop := (∀ s ∈ A.J, ∀ s' ∈ A.J, l (s * s') = l s + l s') ∧ (∀ s ∉ A.J, l s = 0) ∧ ∀ W ∈ 𝓕, ∃ H, A.IsCoveringGroup H ∧ ∀ s ∈ H, l s ∈ W
abbrev IsPadicClass (r : ℕ) [Fact r.Prime] (l : X.Au → ℤ_[r]) : Prop := A.IsHomExtendedByZero (𝓝 0) l
def NormalisesGroupAndCusps (g : X.Au) : Prop := (∀ s, g * s * g⁻¹ ∈ A.J ↔ s ∈ A.J) ∧ ∀ V, g • V ∈ A.C ↔ V ∈ A.C
def HasEulerRank (r : ℕ) : Prop := ∀ q : ℕ, q.Prime → ∀ k A₁, A.IsCoveringWithSameCusps A₁ → {l : X.Au → ZMod (q ^ k) | A₁.IsHomExtendedByZero (pure 0) l}.ncard = q ^ (k * (r * A₁.J.relIndex A.J + 1))
def IsHyperbolic₂ : Prop := ∀ q : ℕ, q.Prime → ∃ H, A.IsCoveringGroup H ∧ (H.subgroupOf A.J).Normal ∧ (∃ e, H.relIndex A.J = q ^ e) ∧ ∃ a ∈ A.J, ∃ b ∈ A.J, a * b * a⁻¹ * b⁻¹ ∉ H
def KeepsUniversalPoint (V : X.ValuationRings) (g : X.Au) : Prop := ∃ k ∈ A.K, (k * g) • V = V
def C4 : Prop := ∃ V : Fin 4 → X.ValuationRings, ∀ i, V i ∈ A.C ∧ ∀ j, ∀ s ∈ A.J, s • V i = V j → i = j
structure IsHalfIsomorphismGraph (n : ℕ) (R : Subgroup (X.Au × X'.Au)) : Prop where
  hy : A.IsHyperbolic₂
  nm : ∀ g ∈ R, A.NormalisesGroupAndCusps g.1 ∧ (X.res g.1 = 1 → g.1 ∈ A.J ∧ g.2 ∈ A'.J)
  k : ∀ s, (s, 1) ∈ R ↔ s ∈ A.K
  su : ∀ s ∈ A.J, ∃ s', (s, s') ∈ R
  sn : Birational₂.IsSubnormalUpToFiniteIndex n (R.map (X.res.comp (MonoidHom.fst _ _)))
  nr : HyperbolicCurves.HoldsNearIdentity₃ X fun s => (∃ g ∈ R, X.res g.1 = X.res s) → ∃ s', (s, s') ∈ R
  ct : ∀ y, (∀ k ∈ A'.K, k y = y) → HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → s' y = y
def IsClosedIsomorphismGraph₂ (n : ℕ) (R : Subgroup (X.Au × X'.Au)) : Prop := A.IsHalfIsomorphismGraph A' n R ∧ A'.IsHalfIsomorphismGraph A n (R.map MulEquiv.prodComm.toMonoidHom) ∧ IsClosed (R.map (X.res.prodMap X'.res) : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) ∧
  ∃ g ∈ R, ∃ (m : ℕ) (y : Qb p), ¬ p ∣ m ∧ y ^ m = p ∧ X.res g.1 y ≠ y
variable (t : X.Ω) (V : X.ValuationRings) (ρ : Qb p) (b : X.Ω)
def IsDiscSheet₂ : Prop := Transcendental (Qb p) t ∧ A.J ≤ X.PointwiseFixingSubgroup {t} ∧ X.ev V t = 0 ∧ PadicSimpsonCocycles.IsSheetOverDisc X t ∅ A.J V ρ b ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ A.C → X.ev W t = 0
def IsKummerClassOnSheet {r : ℕ} [Fact r.Prime] (ζ : ℕ → Qb p) (l : X.Au → ℤ_[r]) (c : ℤ_[r]) (R : ℕ → Qb p → Qb p → Prop) : Prop := A.IsDiscSheet₂ t V ρ b ∧ A.IsPadicClass r l ∧ ∀ m, ∃ y f : X.Ω, y ^ r ^ m = t ^ c.appr m * f ∧ X.ev V f = 1 ∧
  (∀ s ∈ A.J, s y = X.c (ζ m) ^ (l s).appr m * y) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W ∧ R m (X.ev W t) (X.ev W f)
def Lo (e : X.Au → ℤ_[p]) (c : ℤ_[p]) (φ : ℕ → ℂ_[p]) : Prop := Bd φ ‖ρ‖ ∧ A.IsKummerClassOnSheet t V ρ b X.ζ e c fun m z w => ‖(w : ℂ_[p]) - NormedSpace.exp (ser φ z)‖ * p ^ (m + 1) ≤ 1
def AllClassesExpandOnSheet : Prop := A.IsDiscSheet₂ t V ρ b ∧ ∀ e, A.IsPadicClass p e → ∃ c φ, A.Lo t V ρ b e c φ
def Z0 {M : Type} [Zero M] (e : X.Au → M) : Prop := ∀ s ∈ A.J, s • V = V → e s = 0
def HasValueAtPlace₅ (e : X.Au → ℤ_[p]) (a : ℂ_[p]) : Prop := ∃ ρ b φ, A.Lo t V ρ b e 0 φ ∧ φ 1 = a
def FixesValueRatios (σ : padicAbsGaloisGroup p) : Prop := ∀ e e' a a', A.HasValueAtPlace₅ t V e a → A.HasValueAtPlace₅ t V e' a' → σ • a * a' = a * σ • a'
end CurveWithCusps
def ForallCurvesWithCusps (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), CurveWithCusps X → Prop) : Prop := ForAllClosedCurveFields fun p _ X => ∀ A, T p X A
def ForallCurvePairsWithGraphs (T : ∀ (p : ℕ) [Fact p.Prime] (X X' : ClosedCurveField p), CurveWithCusps X → CurveWithCusps X' → ℕ → Subgroup (X.Au × X'.Au) → Prop) : Prop := ForallCurvesWithCusps fun p _ X A => ∀ X' A' n R, A.IsClosedIsomorphismGraph₂ A' n R → T p X X' A A' n R
def CuspsPreserved₂ : Prop := ForallCurvePairsWithGraphs fun _ _ _ _ A A' _ R => (∀ V ∈ A.C, ∃ V' ∈ A'.C, ∀ g ∈ R, A.KeepsUniversalPoint V g.1 ↔ A'.KeepsUniversalPoint V' g.2) ∧ (A.C4 → A'.C4)
def PointValuesInfiniteOrbits : Prop := ForallCurvesWithCusps fun p _ _ A => A.IsHyperbolic₂ → ∀ V ∈ A.C, ∃ A₀, A.IsCoveringWithSameCusps A₀ ∧ ∀ A₁ t ρ b n (B : Subgroup (padicAbsGaloisGroup p)), A₀.IsCoveringWithSameCusps A₁ → A₁.IsDiscSheet₂ t V ρ b → Birational₂.IsSubnormalUpToFiniteIndex n B → B ≠ ⊥ →
  ∃ A₂, A₁.IsCoveringWithSameCusps A₂ ∧ (∀ s ∈ A₁.J, s • V = V → s ∈ A₂.J) ∧ ∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, A₂.FixesValueRatios t V σ) → H.relIndex B = 0
def TA : Prop := ForallCurvePairsWithGraphs fun p _ X X' A _ _ R => A.C.Nonempty → ∃ τ : padicAbsGaloisGroup p, HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → X'.res s' = τ * X.res s * τ⁻¹
end ProPGrothendieck.CurvesOverTowers
