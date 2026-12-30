import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergTriangular
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

section ultra
variable {K : Type} [NormedField K] (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
include hu

theorem sum_le {α : Type} (s : Finset α) (f : α → K) {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ i ∈ s, ‖f i‖ ≤ δ) :
    ‖∑ i ∈ s, f i‖ ≤ δ := by
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hu _ _).trans (max_le (hf j (Finset.mem_insert_self j s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem prod_sub_le {α : Type} (s : Finset α) (a b : α → K) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ δ := by
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hQ : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hb i
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [ha j, norm_nonneg (a j), norm_nonneg (∏ i ∈ s, a i - ∏ i ∈ s, b i)]
    · rw [norm_mul]; nlinarith [hab j, norm_nonneg (a j - b j), norm_nonneg (∏ i ∈ s, b i)]

theorem det_sub_one_le {n : Type} [Fintype n] [DecidableEq n] (Y : Matrix n n K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : ∀ a b, ‖Y a b‖ ≤ 1) (hE : ∀ a b, ‖(Y - 1) a b‖ ≤ δ) : ‖Y.det - 1‖ ≤ δ := by
  have h1 : (1 : K) = (1 : Matrix n n K).det := by simp
  rw [h1, Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine sum_le hu _ _ hδ fun σ _ => ?_
  rw [← mul_sub, norm_mul]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp := prod_sub_le hu Finset.univ (fun i => Y (σ i) i) (fun i => (1 : Matrix n n K) (σ i) i) hδ
    (fun i => hY _ _) (fun i => by by_cases h : σ i = i <;> simp [Matrix.one_apply, h])
    (fun i => by simpa [Matrix.sub_apply] using hE (σ i) i)
  nlinarith [norm_nonneg ((Equiv.Perm.sign σ : ℤ) : K), norm_nonneg (∏ i, Y (σ i) i - ∏ i, (1 : Matrix n n K) (σ i) i)]

end ultra

end GeneralLinearForms.Proofs₂.RankinSelbergTriangular
