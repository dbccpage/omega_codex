import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] (si : K ≃+* K)
def IsNullSequence₃ (m : ℕ → K) : Prop := Tendsto m atTop (nhds 0)
def IsSkewTateAlgebra {R : Type} [Ring R] (co : R →+ ℕ → K) : Prop := Function.Injective co ∧ (∀ a, a ∈ Set.range co ↔ IsNullSequence₃ a) ∧ co 1 = Pi.single 0 1 ∧
  ∀ f g n, co (f * g) n = ∑ i ∈ Finset.range (n + 1), co f i * si^[i] (co g (n - i))
def HasDecayingEntries (Φ : ℕ → ℕ → K) : Prop := ∀ ε > 0, ∃ h, ∀ u, h ≤ u → ∀ w, ‖Φ u w‖ ≤ ε ∧ ‖Φ w u‖ ≤ ε
def ap (Φ : ℕ → ℕ → K) (m : ℕ → K) : ℕ → K := fun u => ∑' w, Φ u w * si (m w)
def HasNullIterates (Φ : ℕ → ℕ → K) (m : ℕ → K) : Prop := IsNullSequence₃ m ∧ ∀ ε > 0, ∃ n, ∀ i, n ≤ i → ∀ u, ‖(ap si Φ)^[i] m u‖ ≤ ε
def A (H : (K : Type) → [NontriviallyNormedField K] → (K ≃+* K) → Prop) : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (si : K ≃+* K), (∀ x, ‖si x‖ = ‖x‖) → H K si
def S1 := A fun K _ si => ∃ (R : Type) (_ : Ring R) (co : R →+ ℕ → K), IsSkewTateAlgebra si co
def S2 := A fun K _ si => ∀ (R : Type) [Ring R] (co : R →+ ℕ → K), IsSkewTateAlgebra si co → ∃ dg : R → ℕ, ∀ g, g ≠ 0 → co g (dg g) ≠ 0 ∧ ∃ C : ℝ, ∀ f, ∃ q r, f = g * q + r ∧ (∀ n, dg g ≤ n → co r n = 0) ∧
  ∀ B, (∀ n, ‖co f n‖ ≤ B) → ∀ n, ‖co q n‖ ≤ C * B ∧ ‖co r n‖ ≤ B
def S3 := A fun K _ si => ∀ (R : Type) [Ring R] (co : R →+ ℕ → K) (h : ℕ) (S : Matrix (Fin h) (Fin h) R), IsSkewTateAlgebra si co → (∀ i j, co (S i j) 0 = if i = j then 1 else 0) →
  ∃ (N : ℕ) (C : ℝ), ∀ f : Fin h → R, ∃ q r : Fin h → R, f = S.mulVec q + r ∧ (∀ i n, N ≤ n → co (r i) n = 0) ∧ ∀ B, (∀ i n, ‖co (f i) n‖ ≤ B) → ∀ i n, ‖co (q i) n‖ ≤ C * B ∧ ‖co (r i) n‖ ≤ C * B
def S4 := A fun K _ si => ∀ Φ : ℕ → ℕ → K, HasDecayingEntries Φ → ∃ (D : ℕ) (la : Fin D → ℕ → K) (G : GL (Fin D) K), LinearIndependent K la ∧ (∀ i, IsNullSequence₃ (la i)) ∧
  (∀ i w, ∑' u, la i u * Φ u w = ∑ j, G.val i j * si (la j w)) ∧ ∀ m, IsNullSequence₃ m → (HasNullIterates si Φ m ↔ ∀ i, ∑' u, la i u * m u = 0)
def S5 := A fun K _ si => ∀ Φ : ℕ → ℕ → K, HasDecayingEntries Φ → ∃ n, ∀ i, n ≤ i → ∀ m, HasNullIterates si Φ m → (∀ u, ‖m u‖ ≤ 1) → ∀ u, ‖(ap si Φ)^[i] m u‖ ≤ 1
def S6 := A fun K _ si => ∀ (π π' : K) (D : ℕ) (k : Subfield K) (G : GL (Fin D) K), π' ≠ 0 → ‖π'‖ < 1 → si π' = π' → (∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π'‖ ^ n) → π' ^ D.factorial = π →
  (∀ x, si x ∈ k ↔ x ∈ k) → (∀ x ∈ k, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n) → IsClosed (k : Set K) → (∀ i j, G.val i j ∈ k) →
  ∃ (P U : GL (Fin D) K) (s : Fin D → ℤ), (∀ i j, ‖U.val i j‖ ≤ 1 ∧ ‖U⁻¹.val i j‖ ≤ 1 ∧ (s i ≠ s j → U.val i j = 0)) ∧
    G.val * P.val.map si = P.val * (Matrix.diagonal (fun i => π' ^ s i) * U.val)
def SOf : Prop := S4 → S5 → S6 → SymmetricFunctionAlgebra.Slope
end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
