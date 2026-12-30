import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
def Cen : Prop := ∀ (r : ℕ) [Fact r.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  (G₀ : Subgroup G) [G₀.Normal] (F : G) (N : ℕ) (d : Fin N → ℕ) (ρ : (i : Fin N) → G →* GL (Fin (d i)) (PadicAlgCl r)), IsClosed (G₀ : Set G) →
  (G₀ ⊔ Subgroup.zpowers F).topologicalClosure = ⊤ → (∀ i a b, Continuous fun g => (ρ i g).val a b) →
  (∃ E : IntermediateField ℚ_[r] (PadicAlgCl r), FiniteDimensional ℚ_[r] E ∧ ∀ i g a b, (ρ i g).val a b ∈ E) →
  (∀ i, Submodule.span (PadicAlgCl r) (Set.range fun g => (ρ i g).val) = ⊤) →
  ∃ n, 1 ≤ n ∧ ∃ g ∈ G₀, ∀ i, ρ i (F ^ n * g) ∈ Subgroup.center (GL (Fin (d i)) (PadicAlgCl r))
def NoFin : Prop := ∀ (G : Type) [Group G] [Fintype G] (d : ℕ) (ρ : G →* GL (Fin d) ℂ),
  ¬ ∀ k ≤ 12, ∑ g, ‖(ρ g).val.trace‖ ^ (2 * k) = (Fintype.card G : ℝ) * k.factorial
def Lan : Prop := ∀ B : Multiset ℂ, (∀ n, 1 ≤ n → ((B.map (· ^ n)).sum).re ≤ 0) → ∀ b ∈ B, b = 0
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace PadicSections.G.FunctionFieldLanglands
def Key : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  (dg : (n : ℕ+) → G →* Multiplicative (ZMod n)) (Φ : Set (G × ℕ)) (N r : ℕ) (d : Fin N → ℕ) (ρ : (i : Fin N) → G →* GL (Fin (d i)) (PadicAlgCl p)) (Z : Subring (PadicAlgCl p))
  (a : Fin N → Z) (De : MonoidAlgebra ℤ (PadicAlgCl p)ˣ) (A : G × ℕ → Multiset (PadicAlgCl p)) (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
  (∀ n, Function.Surjective (dg n) ∧ IsOpen ((dg n).ker : Set G)) → Dense (Prod.fst '' Φ) → (∀ x ∈ Φ, 1 ≤ x.2 ∧ (∀ n, dg n x.1 = Multiplicative.ofAdd (x.2 : ZMod n)) ∧
    ∀ i, 1 ≤ i → (x.1 ^ i, x.2 * i) ∈ Φ ∧ A (x.1 ^ i, x.2 * i) = (A x).map (· ^ i)) → FiniteDimensional ℚ_[p] E → (∀ i g u v, (ρ i g).val u v ∈ E) →
  (∀ i u v, Continuous fun g => (ρ i g).val u v) → (∃ φ : Z →+ ℤ, φ 1 = 1) → De ≠ 0 → (∀ x ∈ De.coeff.support, ‖(x : PadicAlgCl p)‖ = 1 ∧ IsUnit (De.coeff x) ∧
    ∀ y ∈ De.coeff.support, IsOfFinOrder (x / y) → x = y) → (∀ x ∈ Φ, (A x).card ≤ r ∧ (∀ y ∈ A x, y ∈ E ∧ ‖y‖ = 1) ∧
    (De.coeff.sum fun y c => (c : PadicAlgCl p) * (y : PadicAlgCl p) ^ x.2) * (A x).sum = ∑ i, (a i : PadicAlgCl p) * (ρ i x.1).val.trace) →
  ∃ (m m' : ℕ) (U : G →* GL (Fin m) (PadicAlgCl p)) (U' : G →* GL (Fin m') (PadicAlgCl p)) (E' : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] E' ∧
    (∀ u v, (Continuous fun g => (U g).val u v) ∧ ∀ g, (U g).val u v ∈ E') ∧ (∀ u v, (Continuous fun g => (U' g).val u v) ∧ ∀ g, (U' g).val u v ∈ E') ∧
    (∀ g, (∀ i, ρ i g = 1) → (∀ n, dg n g = 1) → U g = 1 ∧ U' g = 1) ∧ ∀ x ∈ Φ, A x + (U' x.1).val.charpoly.roots = (U x.1).val.charpoly.roots
def ev {K : Type} [Field K] (f : Kˣ →₀ K) (n : ℕ) : K := f.sum fun x c => c * (x : K) ^ n
def E1 : Prop := ∀ (K : Type) [Field K] (f : Kˣ →₀ K) (n₀ : ℕ), (∀ n, n₀ ≤ n → ev f n = 0) → f = 0
def E3 : Prop := ∀ (f : ℂˣ →₀ ℂ) (ε : ℝ) (n₀ : ℕ), (∀ n, n₀ ≤ n → ‖ev f n‖ ≤ ε) → ∀ x ∈ f.support, ‖(x : ℂ)‖ ≤ 1 ∧ (‖(x : ℂ)‖ = 1 → ‖f x‖ ≤ ε)
def E4 : Prop := ∀ (f : ℂˣ →₀ ℂ) (T : Finset ℝ), (∀ x ∈ f.support, ‖(x : ℂ)‖ = 1) → Filter.Tendsto (fun n => ∏ t ∈ T, (‖ev f n‖ - t)) Filter.atTop (nhds 0) →
  ∃ d, 1 ≤ d ∧ ∀ a, ∃ (c : ℂ) (x : ℂˣ), (c = 0 ∨ x ∈ f.support) ∧ ‖c‖ ∈ T ∧ ∀ j, ev f (a + d * j) = c * (x : ℂ) ^ (a + d * j)
def E5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (f : (PadicAlgCl p)ˣ →₀ PadicAlgCl p) (ρ : ℝ) (n₀ : ℕ), (∀ n, n₀ ≤ n → ‖ev f n‖ ≤ ρ ^ n) → ∀ x ∈ f.support, ‖(x : PadicAlgCl p)‖ ≤ ρ
def Rec : Prop := ∀ (T : Finset ℂ) (ε : ℝ) (d n₀ : ℕ), 0 < ε → 1 ≤ d → (∀ x ∈ T, ‖x‖ = 1) → ∃ n, n₀ ≤ n ∧ d ∣ n ∧ ∀ x ∈ T, ‖x ^ n - 1‖ ≤ ε
def NewtonPowerSumsBoundRoots : Prop := ∀ (k : ℕ) (C : ℝ), ∃ C' : ℝ, ∀ A : Multiset ℂ, A.card = k → (∀ i, 1 ≤ i → i ≤ k → ‖(A.map (· ^ i)).sum‖ ≤ C) → ∀ a ∈ A, ‖a‖ ≤ C'
def Gram : Prop := ∀ (N : ℕ) (X : Type) (s t : Finset X) (a : Fin N → X → ℂ) (Q ε : ℝ), 0 < Q → 0 ≤ ε → 4 * N * ε < 1 → t ⊆ s →
  (∀ i, (1 - ε) * Q ≤ ∑ x ∈ s, ‖a i x‖ ^ 2 ∧ ∑ x ∈ s \ t, ‖a i x‖ ^ 2 ≤ ε * Q) → (∀ i j, i ≠ j → ‖∑ x ∈ s, a i x * (starRingEnd ℂ) (a j x)‖ ≤ ε * Q) →
  (∃ y : Fin N → X, (∀ j, y j ∈ t) ∧ (Matrix.of fun i j => a i (y j)).det ≠ 0) ∧ ∀ μ : Fin N → ℂ, Q * ∑ i, ‖μ i‖ ^ 2 ≤ 2 * ∑ x ∈ t, ‖∑ i, μ i * a i x‖ ^ 2
def Rts : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : Multiset K), 0 ∉ A → 0 ∉ B →
  ({e : ℕ | e.Prime ∧ A.map (· ^ e) = B.map (· ^ e)}.Infinite → A = B) ∧ ∀ n₀, (∀ n, n₀ ≤ n → (A.map (· ^ n)).sum = (B.map (· ^ n)).sum) → A = B
def Cls4 : Prop := ∀ (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (io : K →+* ℂ) (N M : ℕ) (D : Fin N → ℕ) (be : (i : Fin N) → Fin (D i) → Kˣ) (B : Multiset K)
  (κ γ : Fin M → K) (o : ℕ → Fin N) (m : ℕ → Fin M) (j₀ : ℕ), (∀ i, 2 ≤ D i) → (∀ i, ‖io (κ i)‖ = 1 ∧ γ i ≠ 0) →
  (∀ u : (i : Fin N) → Fin (D i) → ℤ, (∑ i, ∑ a, |u i a|) ≤ 4 → u ≠ 0 → ¬ IsOfFinOrder (∏ i, ∏ a, be i a ^ u i a)) →
  (∀ j, j₀ ≤ j → (B.map (· ^ j)).sum = κ (m j) * γ (m j) ^ j * ∑ a, (be (o j) a : K) ^ j) →
  ∃ (i : Fin N) (t : Fin M) (j₁ : ℕ), IsOfFinOrder (κ t) ∧ ∀ j, j₁ ≤ j → o j = i ∧ κ (m j) * γ (m j) ^ j = (κ t * γ t) ^ j
end PadicSections.G.FunctionFieldLanglands
