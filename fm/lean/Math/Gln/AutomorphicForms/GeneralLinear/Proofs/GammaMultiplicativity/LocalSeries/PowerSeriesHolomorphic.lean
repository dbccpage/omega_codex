import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.Convergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusSumRegrouping
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.LocalSizeInequality

theorem mem_piFinset_fiber_of_ne_zero {m : ℕ} (T : (Fin m → ℤ) → ℂ) (D : ℕ) (supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i) (j : ℤ) (ν : ℕ) (hj : j = (ν : ℤ) - (m * D : ℕ))
    (l : {l : Fin m → ℤ // ∑ i, l i = j}) (hl : T l.1 ≠ 0) :
    l ∈ ((Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν).subtype fun l : Fin m → ℤ => ∑ i, l i = j) := by
  rw [Finset.mem_subtype, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  refine ⟨supp l.1 hl i, ?_⟩
  have := upb D l.1 (supp l.1 hl) i
  rw [l.2] at this
  linarith

theorem low {m : ℕ} (T : (Fin m → ℤ) → ℂ) (D : ℕ) (supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i) (j : ℤ) (hj : j < -((m * D : ℕ) : ℤ))
    (l : {l : Fin m → ℤ // ∑ i, l i = j}) : T l.1 = 0 := by
  by_contra hl
  have := neg_mul_le_sum_of_neg_le D l.1 (supp l.1 hl)
  rw [l.2] at this
  linarith

theorem exists_nat_eq_sub_of_not_lt_neg (K : ℕ) (j : ℤ) (hj : ¬ j < -(K : ℤ)) : ∃ ν : ℕ, j = (ν : ℤ) - K :=
  ⟨(j + K).toNat, by rw [Int.toNat_of_nonneg (by linarith)]; ring⟩

theorem finite_support_on_degree_fibre {m : ℕ} (T : (Fin m → ℤ) → ℂ) (D : ℕ) (supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i) (j : ℤ) :
    (Function.support fun l : {l : Fin m → ℤ // ∑ i, l i = j} => T l.1).Finite := by
  by_cases hj : j < -((m * D : ℕ) : ℤ)
  · have : (fun l : {l : Fin m → ℤ // ∑ i, l i = j} => T l.1) = fun _ => 0 := funext (low T D supp j hj)
    rw [this]; simp
  · obtain ⟨ν, hν⟩ := exists_nat_eq_sub_of_not_lt_neg _ j hj
    exact (Finset.finite_toSet _).subset fun l hl => Finset.mem_coe.2 (mem_piFinset_fiber_of_ne_zero T D supp j ν hν l hl)

theorem cardb (m D ν : ℕ) (j : ℤ) :
    (((Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν).subtype fun l : Fin m → ℤ => ∑ i, l i = j).card : ℝ) ≤ (((ν + D + 1) ^ m : ℕ) : ℝ) := by
  rw [Finset.card_subtype, ← box_card]
  exact_mod_cast Finset.card_filter_le _ _

theorem tsum_norm_degree_fibre_le {m : ℕ} (T : (Fin m → ℤ) → ℂ) (D : ℕ) (A B : ℝ) (Mf : ℕ → ℝ) (hM0 : ∀ ν, 0 ≤ Mf ν)
    (supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i)
    (hb : ∀ ν : ℕ, ∀ l ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν, ‖T l‖ ≤ Mf ν)
    (hM : ∀ ν : ℕ, (((ν + D + 1) ^ m : ℕ) : ℝ) * Mf ν ≤ A * B ^ ν) (ν : ℕ) :
    ∑' l : {l : Fin m → ℤ // ∑ i, l i = (ν : ℤ) - (m * D : ℕ)}, ‖T l.1‖ ≤ A * B ^ ν := by
  rw [tsum_eq_sum (s := (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν).subtype fun l : Fin m → ℤ => ∑ i, l i = (ν : ℤ) - (m * D : ℕ))
    fun l hl => by
      by_contra h
      exact hl (mem_piFinset_fiber_of_ne_zero T D supp _ ν rfl l fun e => h (by rw [e, norm_zero]))]
  refine (Finset.sum_le_card_nsmul _ _ (Mf ν) fun l hl => hb ν l.1 (Finset.mem_subtype.1 hl)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (cardb m D ν _) (hM0 ν)).trans (hM ν)

theorem norm_finsum_fiber_le_geometric {m : ℕ} (T : (Fin m → ℤ) → ℂ) (D : ℕ) (A B : ℝ) (Mf : ℕ → ℝ) (hM0 : ∀ ν, 0 ≤ Mf ν)
    (supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i)
    (hb : ∀ ν : ℕ, ∀ l ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν, ‖T l‖ ≤ Mf ν)
    (hM : ∀ ν : ℕ, (((ν + D + 1) ^ m : ℕ) : ℝ) * Mf ν ≤ A * B ^ ν) (ν : ℕ) :
    ‖∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = (ν : ℤ) - (m * D : ℕ)}, T l.1‖ ≤ A * B ^ ν := by
  refine (fs_bound (fun l : {l : Fin m → ℤ // ∑ i, l i = (ν : ℤ) - (m * D : ℕ)} => T l.1) _ (mem_piFinset_fiber_of_ne_zero T D supp _ ν rfl) (Mf ν)
    fun l hl => hb ν l.1 (Finset.mem_subtype.1 hl)).trans ?_
  exact (mul_le_mul_of_nonneg_right (cardb m D ν _) (hM0 ν)).trans (hM ν)

theorem ser (a : ℕ → ℂ) (A B : ℝ) (hB : 0 < B) (bound : ∀ ν, ‖a ν‖ ≤ A * B ^ ν) :
    DifferentiableOn ℂ (fun x : ℂ => ∑' ν : ℕ, a ν * x ^ ν) (Metric.ball 0 (1 / (2 * B))) := by
  have hA : 0 ≤ A := by have := (norm_nonneg _).trans (bound 0); simpa using this
  refine Complex.differentiableOn_tsum_of_summable_norm (u := fun ν => A * (1 / 2 : ℝ) ^ ν)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A) (fun ν => by fun_prop) Metric.isOpen_ball fun ν x hx => ?_
  rw [mem_ball_zero_iff] at hx
  rw [norm_mul, norm_pow]
  have h1 : B * ‖x‖ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hx
    linarith
  calc ‖a ν‖ * ‖x‖ ^ ν ≤ A * B ^ ν * ‖x‖ ^ ν := mul_le_mul_of_nonneg_right (bound ν) (by positivity)
    _ = A * (B * ‖x‖) ^ ν := by rw [mul_pow]; ring
    _ ≤ A * (1 / 2 : ℝ) ^ ν := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 ν) hA

end GeneralLinearForms.Proofs₂.TorusSumRegrouping
