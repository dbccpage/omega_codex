import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.Support

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffVectorConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl

theorem prod_near (Bs : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (x : ι → v.adicCompletion k) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (h : ∀ i ∈ s, ‖x i - 1‖ ≤ r) :
    ‖∏ i ∈ s, x i - 1‖ ≤ r ∧ ‖∏ i ∈ s, x i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [r0]
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self _ _)
    have xa : ‖x a‖ ≤ 1 := by
      have e : x a = (x a - 1) + 1 := by ring
      rw [e]; exact norm_add_le_of_le_adicCompletion Bs _ _ (ha'.trans r1) (by simp)
    rw [Finset.prod_insert ha]
    constructor
    · have e : x a * ∏ i ∈ s, x i - 1 = (x a - 1) * ∏ i ∈ s, x i + (∏ i ∈ s, x i - 1) := by ring
      rw [e]
      refine norm_add_le_of_le_adicCompletion Bs _ _ ?_ i1
      rw [norm_mul]
      exact (mul_le_mul ha' i2 (norm_nonneg _) r0).trans (by rw [mul_one])
    · rw [norm_mul]; exact (mul_le_mul xa i2 (norm_nonneg _) zero_le_one).trans (by rw [mul_one])

theorem det_near (Bs : AdeleComponentProperties k) (X : Matrix (Fin n) (Fin n) (v.adicCompletion k)) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (h : ∀ a b, ‖(X - 1) a b‖ ≤ r) : ‖X.det - 1‖ ≤ r := by
  have hd : ∀ a, ‖X a a - 1‖ ≤ r := fun a => by simpa using h a a
  have ho : ∀ a b, a ≠ b → ‖X a b‖ ≤ r := fun a b hab => by simpa [Matrix.one_apply_ne hab] using h a b
  have h1 : ∀ a b, ‖X a b‖ ≤ 1 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have e : X a a = (X a a - 1) + 1 := by ring
      rw [e]; exact norm_add_le_of_le_adicCompletion Bs _ _ ((hd a).trans r1) (by simp)
    · exact (ho a b hab).trans r1
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  have e : ∀ S : v.adicCompletion k, Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) • ∏ i, X ((1 : Equiv.Perm (Fin n)) i) i + S - 1 = (∏ i, X i i - 1) + S := by
    intro S; simp; ring
  rw [e]
  refine norm_add_le_of_le_adicCompletion Bs _ _ (prod_near Bs _ _ r0 r1 fun i _ => hd i).1 (norm_sum_le_ultrametric Bs _ _ r0 fun σ hσ => ?_)
  have hne : σ ≠ 1 := (Finset.mem_erase.1 hσ).1
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra hh; push Not at hh; exact hne (Equiv.ext hh)
  have hs : ‖Equiv.Perm.sign σ • ∏ i, X (σ i) i‖ = ‖∏ i, X (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;> simp [h2]
  rw [hs, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_mul (ho _ _ hi) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => h1 _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) r0).trans (by rw [mul_one])

end GeneralLinearForms.Proofs₂.CutoffVectorConstruction
