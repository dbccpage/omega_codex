import Gln.AutomorphicForms.GeneralLinear.Background.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.SatakeSystemBackground

structure Pieri {n : ℕ} (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ) : Prop where
  card : a.card = n
  ne : a.prod ≠ 0
  zero : ∀ l, ¬ Antitone l → s l = 0
  rule : ∀ l, Antitone l → ∀ i ≤ n, ∑ I ∈ Finset.powersetCard i Finset.univ, s (l + fun j => if j ∈ I then 1 else 0) = a.esymm i * s l
def pad (n : ℕ) {m : ℕ} (μ : Fin m → ℕ) : Fin n → ℤ := fun i => if h : i.val < m then μ ⟨i, h⟩ else 0

def PieriFunctionUniqueness : Prop := ∀ (n : ℕ) (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ), Pieri a s → s 0 = 0 → s = 0
def St_cauchy : Prop := ∀ (n m : ℕ) (a b : Multiset ℂ) (s : (Fin n → ℤ) → ℂ) (t : (Fin m → ℤ) → ℂ) (X L : ℂ), m ≤ n → Pieri a s →
  Pieri b t → HasSum (fun μ : Fin m → ℕ => s (pad n μ) * t (pad m μ) * X ^ ∑ i, μ i) L → L * eulerFactorPolynomial (ten a b) X = s 0 * t 0
def St_little : Prop := ∀ (n : ℕ) (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ) (X L : ℂ), Pieri a s →
  HasSum (fun μ : Fin n → ℕ => s (pad n μ) * X ^ ∑ i, μ i) L → L * (eulerFactorPolynomial a X * eulerFactorPolynomial (exteriorSquareParameters a) (X ^ 2)) = s 0

section
variable {R : Type} [CommRing R] {n : ℕ}
def dg (t : Fin n → Rˣ) : GL (Fin n) R :=
  ⟨diagonal fun i => t i, diagonal fun i => ↑(t i)⁻¹, by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
def Uni (y : GL (Fin n) R) : Prop := ∀ a b : Fin n, b ≤ a → y.val a b = if a = b then 1 else 0
def sup (p : ℕ) (y : GL (Fin n) R) : R := ∑ a : Fin n, ∑ b : Fin n, if p ≤ a.val ∧ a.val + 1 = b.val then y.val a b else 0
end
def twoRhoPairing {n : ℕ} (l : Fin n → ℤ) : ℤ := ∑ i, ((n : ℤ) - 1 - 2 * i.val) * l i

def St_cos : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n i : ℕ) (ϖ : (v.adicCompletion k)ˣ), Unif v ϖ → i ≤ n →
  ∃ U : Finset (Fin n) → Finset (GL (Fin n) (v.adicCompletion k)),
    (∀ I, ((U I).card : ℝ) = q v ^ (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card ∧
      ∀ u ∈ U I, u ∈ KO v n ∧ Uni u) ∧
    Set.BijOn (fun x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) =>
      ((x.2 * dg fun j => if j ∈ x.1 then ϖ else 1 : GL (Fin n) _) : _ ⧸ KO v n)) {x | x.1.card = i ∧ x.2 ∈ U x.1}
      (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n))
def ShintaniFormula₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (v.adicCompletion k)ˣ)
  (ψ : AddChar (v.adicCompletion k) ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ) (a : Multiset ℂ), Unif v ϖ →
  (∀ x ∈ v.adicCompletionIntegers k, ψ x = 1) → (∃ x ∈ v.adicCompletionIntegers k, ψ (x / ϖ) ≠ 1) → a.card = n → a.prod ≠ 0 →
  (∀ y g, Uni y → W (y * g) = ψ (sup 0 y) * W g) → (∀ x ∈ KO v n, ∀ g, W (g * x) = W g) →
  (∀ i ≤ n, ∀ g, ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), W (g * h.out) =
    √(q v) ^ (i * (n - i)) * a.esymm i * W g) → Pieri a fun l => W (dg fun j => ϖ ^ l j) * (√(q v) : ℂ) ^ twoRhoPairing l
def LocalIwasawaDecomposition₃ : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (v.adicCompletion k)ˣ), Unif v ϖ →
  ∀ g : GL (Fin n) (v.adicCompletion k), ∃! l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (fun j => ϖ ^ l j) * x
def St_adj : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (v.adicCompletion k)ˣ)
  (P : GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k) → ℂ) (a b : Multiset ℂ) (c : ℂ), Unif v ϖ → a.card = n →
  b.card = n → P 1 1 ≠ 0 → (∀ x ∈ KO v n, ∀ g h, P (g * x) h = P g h ∧ P g (h * x) = P g h ∧ P (x * g) (x * h) = P g h) →
  (∀ i ≤ n, ∀ g h, P (blockScalarDiagonal i ϖ * g) (blockScalarDiagonal i ϖ * h) = c ^ i * P g h) →
  (∀ i ≤ n, ∀ g h, ∑ᶠ y ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), P (g * y.out) h =
    √(q v) ^ (i * (n - i)) * a.esymm i * P g h) →
  (∀ i ≤ n, ∀ g h, ∑ᶠ y ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), P g (h * y.out) =
    √(q v) ^ (i * (n - i)) * b.esymm i * P g h) → a = b.map fun z => c / z

end GeneralLinearForms.SymmetricFunctions
