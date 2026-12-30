import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.PowerSeriesHolomorphic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusSumRegrouping
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.LocalSizeInequality

theorem regroup {m : ℕ} (T : (Fin m → ℤ) → ℂ) (D : ℕ) (A B : ℝ) (hB : 0 < B) (Mf : ℕ → ℝ) (hM0 : ∀ ν, 0 ≤ Mf ν)
    (supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i)
    (hb : ∀ ν : ℕ, ∀ l ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν, ‖T l‖ ≤ Mf ν)
    (hM : ∀ ν : ℕ, (((ν + D + 1) ^ m : ℕ) : ℝ) * Mf ν ≤ A * B ^ ν) (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1 / B) :
    ∑' l : Fin m → ℤ, T l * x ^ (∑ i, l i) = ∑' j : ℤ, (∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1) * x ^ j := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  obtain ⟨e, he⟩ : ∃ e : (Σ j : ℤ, {l : Fin m → ℤ // ∑ i, l i = j}) ≃ (Fin m → ℤ), ∀ p, e p = p.2.1 :=
    ⟨Equiv.sigmaFiberEquiv (fun l : Fin m → ℤ => ∑ i, l i), fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Σ j : ℤ, {l : Fin m → ℤ // ∑ i, l i = j}) → ℂ, g = fun p => T p.2.1 * x ^ p.1 := ⟨_, rfl⟩
  have hge : (fun p => (fun l : Fin m → ℤ => T l * x ^ (∑ i, l i)) (e p)) = g := by
    rw [hg]; funext p
    show T (e p) * x ^ (∑ i, e p i) = _
    rw [he, p.2.2]
  have hi : Function.Injective fun ν : ℕ => (ν : ℤ) - (m * D : ℕ) := fun a b h => by simpa using h
  have hfi : ∀ j : ℤ, ∑' l : {l : Fin m → ℤ // ∑ i, l i = j}, ‖g ⟨j, l⟩‖ = (∑' l : {l : Fin m → ℤ // ∑ i, l i = j}, ‖T l.1‖) * ‖x‖ ^ j := by
    intro j
    rw [← tsum_mul_right, hg]
    refine tsum_congr fun l => ?_
    show ‖T l.1 * x ^ j‖ = _
    rw [norm_mul, norm_zpow]
  have hs : Summable g := by
    refine Summable.of_norm ((summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun j => ?_, ?_⟩)
    · refine summable_of_finite_support ((finite_support_on_degree_fibre T D supp j).subset fun l hl h0 => hl ?_)
      have h0' : T l.1 = 0 := h0
      rw [hg]
      show ‖T l.1 * x ^ j‖ = 0
      rw [h0', zero_mul, norm_zero]
    · simp only [hfi]
      refine (hi.summable_iff fun j hj => ?_).1 ?_
      · have hj' : j < -((m * D : ℕ) : ℤ) := by
          by_contra h
          obtain ⟨ν, hν⟩ := exists_nat_eq_sub_of_not_lt_neg _ j h
          exact hj ⟨ν, hν.symm⟩
        have : (fun l : {l : Fin m → ℤ // ∑ i, l i = j} => ‖T l.1‖) = fun _ => 0 := funext fun l => by rw [low T D supp j hj' l, norm_zero]
        rw [this, tsum_zero, zero_mul]
      · have h1 : B * ‖x‖ < 1 := by rw [lt_div_iff₀ hB] at hx; linarith
        refine Summable.of_nonneg_of_le (fun ν => mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (zpow_nonneg (norm_nonneg _) _))
          (fun ν => mul_le_mul_of_nonneg_right (tsum_norm_degree_fibre_le T D A B Mf hM0 supp hb hM ν) (zpow_nonneg (norm_nonneg _) _))
          (((summable_geometric_of_lt_one (mul_nonneg hB.le (norm_nonneg _)) h1).mul_left (A * (‖x‖ ^ (m * D))⁻¹)).congr fun ν => ?_)
        rw [zpow_sub₀ hxn, zpow_natCast, zpow_natCast, mul_pow]
        ring
  rw [← e.tsum_eq, hge, hs.tsum_sigma]
  refine tsum_congr fun j => ?_
  rw [hg]
  show ∑' l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1 * x ^ j = _
  rw [tsum_mul_right, tsum_eq_finsum (finite_support_on_degree_fibre T D supp j)]

theorem pure_main {m : ℕ} (T : (Fin m → ℤ) → ℂ) (D : ℕ) (A B : ℝ) (hB : 0 < B) (Mf : ℕ → ℝ) (hM0 : ∀ ν, 0 ≤ Mf ν)
    (supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i)
    (hb : ∀ ν : ℕ, ∀ l ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν, ‖T l‖ ≤ Mf ν)
    (hM : ∀ ν : ℕ, (((ν + D + 1) ^ m : ℕ) : ℝ) * Mf ν ≤ A * B ^ ν) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 (1 / (2 * B))) ∧
      (∀ x, x ≠ 0 → ‖x‖ < 1 / (2 * B) → f x = x ^ (m * D) * ∑' j : ℤ, (∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1) * x ^ j) ∧
      ∀ x, x ≠ 0 → ‖x‖ < 1 / (2 * B) → ∑' l : Fin m → ℤ, T l * x ^ (∑ i, l i) = ∑' j : ℤ, (∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1) * x ^ j := by
  refine ⟨_, ser (fun ν : ℕ => ∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = (ν : ℤ) - (m * D : ℕ)}, T l.1) A B hB (norm_finsum_fiber_le_geometric T D A B Mf hM0 supp hb hM), fun x hx0 _ => ?_,
    fun x hx0 hx => regroup T D A B hB Mf hM0 supp hb hM x hx0 (hx.trans_le ?_)⟩
  · rw [shift (fun j : ℤ => ∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1) (m * D)
      (fun j hj => finsum_eq_zero_of_forall_eq_zero (low T D supp j hj)) x hx0, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  · exact one_div_le_one_div_of_le hB (by linarith)

end GeneralLinearForms.Proofs₂.TorusSumRegrouping
