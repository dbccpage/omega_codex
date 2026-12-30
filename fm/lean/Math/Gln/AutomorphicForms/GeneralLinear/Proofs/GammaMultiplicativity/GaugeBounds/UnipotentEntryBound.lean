import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaugeBounds.TorusDecay
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.ProductBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeEstimate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet.AdelicHeight

open GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WhittakerSupportGauge GeneralLinearForms.Proofs₂.SmoothVectorGaugeEstimate

theorem prodb {m : ℕ} {a D : ℝ} (x : Fin m → ℝ) (N' : ℕ) (a0 : 0 ≤ a) (x0 : ∀ i, 0 ≤ x i) (h0 : a ≤ D)
    (h : ∀ i, a * (1 + x i) ^ (N' * m) ≤ D) : a * ∏ i, (1 + x i) ^ N' ≤ D := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  have p : ∀ i, 0 ≤ 1 + x i := fun i => by linarith [x0 i]
  refine le_of_pow_le_pow_left₀ hm.ne' (a0.trans h0) ?_
  have := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => mul_nonneg a0 (pow_nonneg (p i) _)) fun i _ => h i
  rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [mul_pow, ← Finset.prod_pow]
  simpa only [pow_mul] using this

theorem fin2 {m e r N e' : ℕ} {a B : ℝ} (x l : Fin m → ℝ) (x0 : ∀ i, 0 ≤ x i)
    (h : a * ∏ i, (1 + x i) ^ (N + e * r) ≤ B * (∏ i, ((1 + x i) ^ e * Real.exp (-e' * l i))) ^ r) :
    a ≤ B * ∏ i, ((1 + x i) ^ N)⁻¹ * Real.exp (-(e' * r : ℝ) * l i) := by
  have p : ∀ i, 0 < 1 + x i := fun i => by linarith [x0 i]
  have P : 0 < ∏ i, (1 + x i) ^ (N + e * r) := Finset.prod_pos fun i _ => pow_pos (p i) _
  refine le_of_mul_le_mul_right (h.trans_eq ?_) P
  rw [mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have : Real.exp (-e' * l i) ^ r = Real.exp (-(e' * r : ℝ) * l i) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_pow, this, pow_add, ← pow_mul]
  field_simp [(p i).ne']

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem height_le_of_entry_bound (hc : AdelicGLComponentProperties k n) {x : G k n} {b : ℝ} (b0 : 0 ≤ b) (h : IO x) (hb : ∀ i j, ‖(glInfiniteComponent x).val i j‖ ≤ b ∧ ‖(glInfiniteComponent x).inv i j‖ ≤ b) :
    hh x ≤ 1 + 2 * (n * b) := by
  rw [adelicHeight_eq_mul_finiteHeight, show FiniteHeight₃ x = 1 from (finprod_congr fun v => szv_eq_one_of_mem_KO hc v _ (localComponent_mem_KO_of_io hc h v)).trans finprod_one, mul_one]
  have a1 : ‖(glInfiniteComponent x).val‖ ≤ n * b := nrm_le b0 fun i j => (hb i j).1
  have a2 : ‖(glInfiniteComponent x).inv‖ ≤ n * b := nrm_le b0 fun i j => (hb i j).2
  show 1 + (‖(glInfiniteComponent x).val‖ + ‖(glInfiniteComponent x).inv‖) ≤ _
  linarith

theorem norm_archComponent_uh_entries_le (ME : MatApi (EE k) (m + 1)) {C : ℝ} {o : G k m} (ho : o ∈ BoundedEntriesSet₂ C) (i j) :
    ‖(glInfiniteComponent (uh o)).val i j‖ ≤ |C| + 1 ∧ ‖(glInfiniteComponent (uh o)).inv i j‖ ≤ |C| + 1 := by
  have h : ∀ w : GL (Fin m) (EE k), (∀ a b, ‖w.val a b‖ ≤ C) → ∀ a b, ‖(up m.le_succ w).val a b‖ ≤ |C| + 1 := fun w hw a b => by
    rw [(ME.up m m.le_succ _).2.2.2.2]
    have := abs_nonneg C
    split_ifs
    · exact (hw _ _).trans (by linarith [le_abs_self C])
    · exact norm_one_mixedSpace_le.trans (by linarith)
    · simp; linarith
  have P : HasBoundedEntriesAndInverse C (glInfiniteComponent o) := fun i j => ⟨(ho i j).1.1, (ho i j).2.1⟩
  rw [archComponent_adelicBlockEmbed]
  refine ⟨h _ (fun a b => (P a b).1) i j, ?_⟩
  have := h (glInfiniteComponent o)⁻¹ (fun a b => (pb_inv P a b).1) i j
  rw [map_inv] at this
  exact this

end GeneralLinearForms.Proofs₂.GaugeEstimate
