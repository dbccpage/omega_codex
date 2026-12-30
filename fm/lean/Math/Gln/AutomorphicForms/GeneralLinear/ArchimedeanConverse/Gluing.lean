import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def cv (u : Pl k) (x : k) : u.adicCompletion k := pv u (algebraMap k (Ad k) x)
def cw (u : Pl k) (x : Fin n → k) : Fin n → u.adicCompletion k := fun a => cv u (x a)
def IsLastRowContentOff (T : Finset (Pl k)) (y : G k n) (z : (Ad k)ˣ) : Prop := ∀ u ∉ T, ‖lastRow₄ (gv u y)‖ = ‖pv u z.val‖
def IsRightFixedAtFinitePlaces (T : Finset (Pl k)) (A : G k n → ℂ) : Prop := ∀ κ g, glInfiniteComponent κ = 1 → (∀ u ∉ T, gv u κ ∈ KO u n) → A (g * κ) = A g
def LowerRankTimesMaximalCompact (T : Finset (Pl k)) : Set (G k (m + 1)) := {y | ∀ u ∉ T, ∃ h, (up m.le_succ h)⁻¹ * gv u y ∈ KO u (m + 1)}
def IsZeroModOn (T : Finset (Pl k)) (M : (Ad k)ˣ) (r : Fin n → k) : Prop := ∀ u ∈ T, ∀ a, ‖cv u (r a)‖ ≤ ‖pv u M.val‖
structure GluingInvariances (T : Finset (Pl k)) (M : (Ad k)ˣ) (A B : G k (m + 1) → ℂ) : Prop where
  fxA : IsRightFixedAtFinitePlaces T A
  fxB : IsRightFixedAtFinitePlaces T B
  cen : ∀ z, ∃ w : ℂ, ∀ g, A (blockScalarDiagonal (m + 1) z * g) = w * A g
  invP : ∀ γ : GL (Fin (m + 1)) k, IsUnipotentFromRow m γ → Cong T M (rat γ) → ∀ g, A (rat γ * g) = A g
  invU : ∀ r : Fin m → k, IsZeroModOn T M r → ∀ g, B (rat (row r) * g) = B g
  eq : ∀ (h : G k m) (x : GL (Fin (m + 1)) (EE k)), A (up m.le_succ h * jE x) = B (up m.le_succ h * jE x)
def G1 (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k n → ℂ) : Prop := ∀ (γ : GL (Fin n) k) y z, Cong T (M ^ 2) (rat γ) → IsLastRowContentOff T y z → IsLastRowContentOff T (rat γ * y) z →
  A (rat γ * y) = A y

def ExistsSmallIntegralOffPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (ε : ℝ), 0 < ε → ∃ a : k, a ≠ 0 ∧ ‖pinf (algebraMap k (Ad k) a)‖ ≤ ε ∧ ∀ v ≠ u, ‖cv v a‖ ≤ 1
def ChineseRemainderAtPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (x : ∀ u : Pl k, u.adicCompletion k) (ε : ℝ), 0 < ε →
  ∃ t : k, (∀ u ∈ S, ‖cv u t - x u‖ ≤ ε) ∧ ∀ u ∉ S, ‖cv u t‖ ≤ 1
def StrongApproximationOffPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (u : Pl k) (x : ∀ u : Pl k, u.adicCompletion k) (ε : ℝ), 0 < ε → u ∉ S →
  ∃ t : k, ‖pinf (algebraMap k (Ad k) t)‖ ≤ ε ∧ (∀ v ∈ S, ‖cv v t - x v‖ ≤ ε) ∧ ∀ v ∉ S, v ≠ u → ‖cv v t‖ ≤ 1
def PrimitiveVectorApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (S : Finset (Pl k)) (x : ∀ u : Pl k, Fin n → u.adicCompletion k) (ε : ℝ), 2 ≤ n → 0 < ε →
  (∃ u ∈ S, x u ≠ 0) → ∃ ξ : Fin n → k, (∀ u ∈ S, ‖cw u ξ - x u‖ ≤ ε) ∧ ∀ u ∉ S, ‖cw u ξ‖ = 1
def St_lin : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (g : ∀ u : Pl k, GL (Fin n) (u.adicCompletion k)) (ρ : Fin n → k) (e : k),
  (∀ᶠ u in cofinite, g u ∈ KO u n) → (∀ u, ‖cv u e‖ ≤ ‖cw u ρ ᵥ* (g u).val‖) → ∃ b : Fin n → k, (∀ u, ‖(g u)⁻¹.val *ᵥ cw u b‖ ≤ 1) ∧ ρ ⬝ᵥ b = e

def St_sr : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (h : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k)) (r : Fin m → k) (d : k),
  2 ≤ m → T.Nonempty → (∀ u ∈ T, ‖pv u M.val‖ < 1) → (∀ᶠ u in cofinite, h u ∈ KO u m) → IsZeroModOn T (M ^ 2) r → (∀ u ∈ T, ‖cv u d - 1‖ ≤ ‖pv u (M ^ 2).val‖) →
  (∀ u ∉ T, max ‖cw u r ᵥ* (h u).val‖ ‖cv u d‖ = 1) → ∃ r' b : Fin m → k, IsZeroModOn T M r' ∧ IsZeroModOn T M b ∧ IsZeroModOn T M (r + d • r') ∧
    (∀ u ∉ T, ‖cw u r' ᵥ* (h u).val‖ ≤ 1 ∧ ‖cw u (r + d • r') ᵥ* (h u).val‖ ≤ 1 ∧ ‖(h u)⁻¹.val *ᵥ cw u b‖ ≤ 1) ∧ d + (r + d • r') ⬝ᵥ b = 1
def St_fac : Prop := ∀ (R : Type) [CommRing R] (m : ℕ) (γ : GL (Fin (m + 1)) R) (r' b : Fin m → R),
  (let r'' : Fin m → R := fun a => γ.val (Fin.last m) a.castSucc + γ.val (Fin.last m) (Fin.last m) * r' a
   γ.val (Fin.last m) (Fin.last m) + r'' ⬝ᵥ b = 1 → IsUnipotentFromRow m (γ * row r' * RankinSelbergDefinitions.col m b * row (-r'')))
def St_blk : Prop := ∀ (R : Type) [CommRing R] (m : ℕ) (h : GL (Fin m) R) (r b : Fin m → R),
  row r * up m.le_succ h = up m.le_succ h * row (r ᵥ* h.val) ∧ (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R) * up m.le_succ h = up m.le_succ h * RankinSelbergDefinitions.col m (h⁻¹.val *ᵥ b) ∧
  (row r)⁻¹ = row (-r) ∧ (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R)⁻¹ = RankinSelbergDefinitions.col m (-b) ∧ IsUnipotentFromRow m (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R) ∧ (∀ x : GL (Fin (m + 1)) R, lastRow₄ (RankinSelbergDefinitions.col m b * x) = lastRow₄ x) ∧
  ∀ x y : GL (Fin (m + 1)) R, lastRow₄ (x * y) = lastRow₄ x ᵥ* y.val
def GluingEqualityOnSubset : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A B : G k (m + 1) → ℂ), GluingInvariances T M A B → ∀ y ∈ LowerRankTimesMaximalCompact T, A y = B y
def GluingCongruenceInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A B : G k (m + 1) → ℂ), 2 ≤ m → T.Nonempty → (∀ u ∈ T, ‖pv u M.val‖ < 1) → GluingInvariances T M A B →
  ∀ (γ : GL (Fin (m + 1)) k), ∀ y ∈ LowerRankTimesMaximalCompact T, Cong T (M ^ 2) (rat γ) → IsLastRowContentOff T (rat γ * y) 1 → A (rat γ * y) = A y
def PrimitiveLastRowDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (m : ℕ) (x : GL (Fin (m + 1)) (u.adicCompletion k)), ‖lastRow₄ x‖ = 1 →
  ∃ (b : Fin m → u.adicCompletion k) (h : GL (Fin m) (u.adicCompletion k)), ∃ κ ∈ KO u (m + 1), x = RankinSelbergDefinitions.col m b * up m.le_succ h * κ
def St_red : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k (m + 1)), IsLastRowContentOff T y 1 → ∃ β : Fin m → k, IsZeroModOn T M β ∧ rat (RankinSelbergDefinitions.col m β) * y ∈ LowerRankTimesMaximalCompact T
def GluingEqualContentInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A B : G k (m + 1) → ℂ), 2 ≤ m → T.Nonempty → (∀ u ∈ T, ‖pv u M.val‖ < 1) → GluingInvariances T M A B → G1 T M A

end GeneralLinearForms.ArchimedeanConverse
