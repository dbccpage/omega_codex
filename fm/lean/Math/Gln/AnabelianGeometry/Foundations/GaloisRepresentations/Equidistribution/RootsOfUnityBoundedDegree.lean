import Mathlib
noncomputable section
open Classical Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
variable {r : ℕ} [Fact r.Prime] {d : ℕ}
abbrev PadicSquareMatrix (r d : ℕ) [Fact r.Prime] := Matrix (Fin d) (Fin d) ℚ_[r]
def Tan (G : Set (PadicSquareMatrix r d)) : Set (PadicSquareMatrix r d) := {X | ∃ g : ℕ → PadicSquareMatrix r d, (∀ᶠ m in Filter.atTop, g m ∈ G) ∧
  Filter.Tendsto (fun m : ℕ => ((r : ℚ_[r]) ^ m)⁻¹ • (g m - 1)) Filter.atTop (nhds X)}
def IsCompactMatrixGroup (G : Submonoid (PadicSquareMatrix r d)) : Prop := IsCompact (G : Set (PadicSquareMatrix r d)) ∧ ∀ g ∈ G, ∃ h ∈ G, g * h = 1
def C1 : Prop := ∀ (r : ℕ) [Fact r.Prime] (d : ℕ) (G : Submonoid (PadicSquareMatrix r d)), IsCompactMatrixGroup G → ∃ L : LieSubalgebra ℚ_[r] (PadicSquareMatrix r d), (L : Set _) = Tan (G : Set (PadicSquareMatrix r d)) ∧
  (∀ g ∈ G, ∀ h, g * h = 1 → ∀ X ∈ L, g * X * h ∈ L) ∧ (L = ⊥ → (G : Set (PadicSquareMatrix r d)).Finite) ∧
  ∃ (U : Set (PadicSquareMatrix r d)) (lg : PadicSquareMatrix r d → PadicSquareMatrix r d), IsOpen U ∧ 1 ∈ U ∧ (∀ g ∈ U ∩ G, lg g ∈ L ∧ Algebra.adjoin ℚ_[r] {lg g} = Algebra.adjoin ℚ_[r] {g}) ∧
    ∀ X ∈ L, ∃ m : ℕ, ∃ g ∈ U ∩ G, lg g = (r : ℚ_[r]) ^ m • X
def C2 : Prop := ∀ (r : ℕ) [Fact r.Prime] (d : ℕ) (G G₀ : Submonoid (PadicSquareMatrix r d)) (F : PadicSquareMatrix r d), IsCompactMatrixGroup G → IsCompactMatrixGroup G₀ → G₀ ≤ G → F ∈ G →
  (∀ g ∈ G, ∀ h, g * h = 1 → ∀ x ∈ G₀, g * x * h ∈ G₀) → closure {y | ∃ n : ℕ, ∃ x ∈ G₀, y = F ^ n * x} = G →
  ∃ Y, ∀ X ∈ Tan (G : Set (PadicSquareMatrix r d)), ∃ c : ℚ_[r], X - c • Y ∈ Tan (G₀ : Set (PadicSquareMatrix r d))
def C3 : Prop := ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (N : ℕ) (d : Fin N → ℕ) (L : LieSubalgebra E ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E)),
  (∀ X ∈ L, ∀ i, (X i).trace = 0) → (∀ i, Algebra.adjoin E ((fun X => X i) '' (L : Set ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E))) = ⊤) →
  ∀ φ : Module.Dual E L, (∀ X Y : L, φ ⁅X, Y⁆ = 0) → φ = 0
def C4 : Prop := ∀ (E : Type) [Field E] [CharZero E] (N : ℕ) (d : Fin N → ℕ) (I : Ideal (MvPolynomial ((i : Fin N) × Fin (d i) × Fin (d i)) E)),
  (∀ F ∈ I, MvPolynomial.eval (fun x => if x.2.1 = x.2.2 then 1 else 0) F = 0) →
  (∀ F ∈ I, ∀ i (a b : Fin (d i)), a ≠ b → ∑ c, MvPolynomial.X ⟨i, c, a⟩ * MvPolynomial.pderiv ⟨i, c, b⟩ F ∈ I) →
  ∀ F ∈ I, ∀ s : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E, (∀ i, (s i).det = 1) → MvPolynomial.eval (fun x => s x.1 x.2.1 x.2.2) F = 0
def C5 : Prop := ∀ (B₁ B₂ A : Multiset ℂ) (e j : ℕ) (ρ : ℝ), 0 < e → 0 < j → (∀ b ∈ B₂, ‖b‖ ≤ ρ) → 0 ≤ ρ →
  (∀ n, 1 ≤ n → ‖(A.map (· ^ n)).sum‖ ^ (2 * j) ≤ ((B₂.map (· ^ (e * n))).sum - (B₁.map (· ^ (e * n))).sum).re) → ∀ a ∈ A, ‖a‖ ^ (2 * j) ≤ ρ ^ e
def C6 : Prop := ∀ (N : ℕ) (A : Fin N → Multiset ℝ) (w : Fin N → ℝ), (∀ i, (A i).sum = (A i).card * w i) →
  (∀ k, ∀ s ∈ (∑ i, A i).powersetCard k, ∃ t ∈ (∑ i, Multiset.replicate (A i).card (w i)).powersetCard k, s.sum ≤ t.sum) → ∀ i, ∀ a ∈ A i, a = w i
def C7 : Prop := ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (N b M : ℕ) (d : Fin N → ℕ) (g : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E), 0 < M → (∀ i, b < d i ∧ (g i).det ≠ 0) →
  ∃ F : MvPolynomial ((i : Fin N) × Fin (d i) × Fin (d i)) E, (∃ s : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E, (∀ i, (s i).det = 1) ∧ MvPolynomial.eval (fun x => s x.1 x.2.1 x.2.2) F ≠ 0) ∧
    ∀ (s : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) (be : (i : Fin N) → Fin (d i) → Eˣ) (u : (i : Fin N) → Fin (d i) → ℤ),
      (∀ i, (s i * g i).charpoly.roots = Finset.univ.val.map fun a => (be i a : E)) → (∑ i, ∑ a, |u i a|) ≤ b → u ≠ 0 → (∏ i, ∏ a, be i a ^ u i a) ^ M = 1 →
      MvPolynomial.eval (fun x => s x.1 x.2.1 x.2.2) F = 0
def C8 : Prop := ∀ (r : ℕ) [Fact r.Prime] (D : ℕ), ∃ M, 0 < M ∧ ∀ x : PadicAlgCl r, IsOfFinOrder x → (minpoly ℚ_[r] x).natDegree ≤ D → x ^ M = 1
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
