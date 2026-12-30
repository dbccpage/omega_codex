import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
section
variable {p : ℕ} [Fact p.Prime] {V σ n : Type} [Group V] [TopologicalSpace V] [Fintype n] [DecidableEq n]
def cf (T : (V → ℂ_[p]) → V → ℂ_[p]) (c : V → PS p σ) (v : V) : PS p σ := fun I => T (fun y => c y I) v
def F1 (ρ : V →* Matrix n n (PS p σ)) : Prop := ∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ (ρ q - 1) k l 0 = 0
def IsInnerOnFamilies (T : (V → ℂ_[p]) → V → ℂ_[p]) : Prop := ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] (ρ : V →* Matrix n n (PS p σ)), F1 ρ →
  ∃ (s : PS p σ) (Z : Matrix n n (PS p σ)), s ≠ 0 ∧ ∀ q k l, s * cf T (ρ · k l) q = (Z * ρ q - ρ q * Z) k l
variable {g : ℕ} (z : Fin g ⊕ Fin g → V)
def fx (p : ℕ) [Fact p.Prime] {g : ℕ} : Fin g ⊕ Fin g → PS p (Fin g ⊕ Fin g) := Sum.elim (fun i => -X (.inr i)) fun i => X (.inl i)
def IsUniversalKoszulData (ch : V →* PS p (Fin g ⊕ Fin g)) (c : Fin g ⊕ Fin g → Fin g ⊕ Fin g → V → PS p (Fin g ⊕ Fin g)) : Prop := (∀ i, ch (z i) = 1 + X i) ∧
  (∀ I, (Continuous fun v => ch v I) ∧ ∀ v, ‖ch v I‖ ≤ 1 ∧ ch v 0 = 1) ∧ ∀ i j, (∀ x y, c i j (x * y) = c i j x + ch x * c i j y) ∧
    (∀ I, (Continuous fun v => c i j v I) ∧ ∀ v, ‖c i j v I‖ ≤ 1 ∧ c i j v 0 = 0) ∧ ∀ k, c i j (z k) = (if k = i then fx p j else 0) - if k = j then fx p i else 0
def IsPolynomialOfDegreeLt (c : ℕ) (f : V → ℂ_[p]) : Prop := Continuous f ∧ ∀ l : List V, l.length = c → IteratedDifference₂ l f = 0
def IsPolynomialInHoms (f : V → ℂ_[p]) : Prop := f ∈ Algebra.adjoin ℂ_[p] {φ : V → ℂ_[p] | Continuous φ ∧ ∀ u v, φ (u * v) = φ u + φ v}
end
def ForAllGroupsWithGenerators (T : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] (g : ℕ), (Fin g ⊕ Fin g → V) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type)
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (a b : Fin g → V), ProP p V → IsProPSurfaceGroup p a b → T p V g (Sum.elim a b)
def FamiliesFromGenerators : Prop := ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (α β : Fin g → GL n (PS p σ)), rel α β = 1 →
  (∀ i k l I, ‖(Sum.elim α β i).1 k l I‖ ≤ 1 ∧ ((Sum.elim α β i).1 - 1) k l 0 = 0) → ∃ ρ : V →* Matrix n n (PS p σ), F1 ρ ∧ ∀ i, ρ (z i) = (Sum.elim α β i).1
def FinitePGroupSmallInBasis : Prop := ∀ (p : ℕ) [Fact p.Prime] (G n : Type) [Group G] [Finite G] [Fintype n] [DecidableEq n] (r : G →* Matrix n n ℂ_[p]), IsPGroup p G →
  ∃ P : GL n ℂ_[p], ∀ q k l, ‖(P⁻¹.1 * r q * P.1 - 1) k l‖ < 1
open Classical in
def OperatorInductionFromOpenSubgroup : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (T : X.F →ₗ[ℂ_[p]] X.F) (V : Subgroup X.Q), IsOpen (V : Set X.Q) →
  (∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] (ρ : X.Q →* Matrix n n (PS p σ)), IsIntegralResiduallyTrivial ρ → HasFiniteImageAtOrigin ρ → IsInnerUpToScalar ρ (cw T ρ)) →
  IsInnerOnFamilies fun (f : V → ℂ_[p]) v => T (fun q => if h : q ∈ V then f ⟨q, h⟩ else 0) v
def UniversalKoszulDataExists : Prop := ForAllGroupsWithGenerators fun p _ _ _ _ _ z => ∃ ch c, IsUniversalKoszulData (p := p) z ch c
def S1 : Prop := ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ ch c (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]), IsUniversalKoszulData z ch c → IsInnerOnFamilies T → cf T ch = 0 ∧ ∃ (s : PS p _) (w : Fin g ⊕ Fin g → PS p _),
  ∀ i j v, cf T (c i j) v = s * c i j v + (ch v - 1) * (w i * fx p j - w j * fx p i)
def S3 : Prop := ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ ch c (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]) (s : PS p (Fin g ⊕ Fin g)) (β : _ → _ → PS p _), IsUniversalKoszulData z ch c → IsInnerOnFamilies T → cf T ch = 0 →
  (∀ i j I J v, T (fun y => c i j y I * ch y J) v = T (c i j · I) v * ch v J) →
  (∀ i j v, cf T (c i j) v = s * c i j v + (ch v - 1) * β i j) → ∀ (m : ℕ) (l : V →₀ ℂ_[p]), (∀ I : Fin g ⊕ Fin g →₀ ℕ, I.degree ≤ m → (l.sum fun y x => x * ch y I) = s I) →
    ∀ I J : Fin g ⊕ Fin g →₀ ℕ, I.degree + J.degree ≤ m → (l.sum fun y x => x * (ch y I * ch y J)) = s I * (1 : PS p _) J + (1 : PS p _) I * s J
def JetsSpannedByCoefficients : Prop := ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ ch c m, IsUniversalKoszulData z ch c → (∀ s : PS p _, ∃ l : V →₀ ℂ_[p], ∀ I : Fin g ⊕ Fin g →₀ ℕ, I.degree ≤ m → (l.sum fun y x => x * ch y I) = s I) ∧
  (∀ I : Fin g ⊕ Fin g →₀ ℕ, I.degree < m → IsPolynomialOfDegreeLt m (ch · I) ∧ ∀ i j, IsPolynomialOfDegreeLt m (c i j · I)) ∧ ∀ f, IsPolynomialOfDegreeLt m f → (IsPolynomialInHoms f → f ∈ Submodule.span ℂ_[p] {φ | ∃ I : Fin g ⊕ Fin g →₀ ℕ, I.degree < m ∧ φ = fun v => ch v I}) ∧
    ((∀ y, IsPolynomialInHoms fun v => f (v * y) - f v) → (fun v => f v - f 1) ∈ Submodule.span ℂ_[p] {φ | ∃ (i j : _) (I : Fin g ⊕ Fin g →₀ ℕ), I.degree ≤ m ∧ φ = fun v => c i j v I})
def CoefficientOperatorImplications : Prop := (FinitePGroupSmallInBasis → OperatorInductionFromOpenSubgroup) ∧ (FamiliesFromGenerators → UniversalKoszulDataExists ∧ S3) ∧ (LogarithmConvergenceBounds → InducedOperatorExists → InducedOperatorSecondStatement → OperatorInductionFromOpenSubgroup → UniversalKoszulDataExists → S1 → S3 → JetsSpannedByCoefficients → InducedOperatorMultiplication)
end ProPGrothendieck.SurfaceGroupOuterActions.M
