import Gln.GaussianModel.FiniteCovers.GenericPrime.Twist
import Gln.GaussianModel.FiniteCovers.IsolatedValues.LowCostMarks

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag Set Filter Real Entropy Isolation Matrix
variable {L : Lin} [World L] {Z : Flow} {C : Constants L} {G : Gauss C} (F : Coef Z) {n N : ℕ}

def wordLen (d k : ℕ) : ℕ := Nat.log 2 (d ^ k)

def markFam (M : Model G (Box F.D n)) (d k j : ℕ) (z : Z) (q : ℕ) : L.SubspaceFlag :=
  (√(wordLen d k))⁻¹ • M.flag (markVar (wordLen d (k - j)) (q ^ F.a) ((d : ℝ) ^ j • F.form z))

def testFam (M : Model G (Box F.D n × Fin N)) (d k : ℕ) (s : ℝ) (z : Z) (q : ℕ) : L.SubspaceFlag :=
  (√(wordLen d k))⁻¹ • M.neg (testVar (q ^ F.a) (s • F.dir z))

structure Families (ε x y : ℝ) (S : Set ℕ) (U A B : Set Z) (Γ : Set (Motives.Aut L)) (m m' τ : Z → ℕ → L.SubspaceFlag) : Prop where
  norm_mark : ∀ z ∈ U, ∀ q ∈ S, |‖m z q‖ ^ 2 - (x + y)| ≤ ε
  norm_next : ∀ z ∈ U, ∀ q ∈ S, |‖m' z q‖ ^ 2 - x| ≤ ε
  norm_test (z) : ∀ q ∈ S, |‖τ z q‖ ^ 2 - y| ≤ ε
  pair_next : ∀ z ∈ U, ∀ q ∈ S, x - ε ≤ pair (m z q) (m' z q)
  silent : ∀ z ∈ U, ∀ θ ∈ B, ∀ q ∈ S, ∀ q' ∈ S, ∀ t, -ε ≤ (τ (z * θ) q').meanOn (m z q t)
  silent_next : ∀ z ∈ U, ∀ θ ∈ A ∪ B, ∀ q ∈ S, ∀ q' ∈ S, ∀ t, -ε ≤ (τ (z * θ) q').meanOn (m' z q t)
  audible : ∀ z ∈ U, ∀ θ ∈ A, ∀ q ∈ S, ∀ q' ∈ S, pair (m z q) (τ (z * θ) q') ≤ ε - y
  gates : ∀ z ∈ U, ∀ θ ∈ A, ∀ z₀ ∈ U, ∀ θ₀ ∈ A, ∃ γ ∈ Γ, ∀ q ∈ S, d2 (γ • m z₀ q) (m z q) ≤ ε ∧ d2 (γ • τ (z₀ * θ₀) q) (τ (z * θ) q) ≤ ε

end FiniteCoverTheory.Generic
