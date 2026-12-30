import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.Basic

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries Filter Topology

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ : Type}

theorem unitGaussNorm_pos {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hf0 : f ≠ 0) : 0 < gn f := by
  obtain ⟨t₀, ht₀⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f).mp hf0
  exact (norm_pos_iff.mpr ht₀).trans_le (norm_coeff_le_unitGaussNorm hf t₀)

theorem finite_setOf_norm_coeff_eq_unitGaussNorm {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hf0 : f ≠ 0) :
    {t | ‖coeff t f‖ = gn f}.Finite := by
  have hpos := unitGaussNorm_pos hf hf0
  have hfin : {t | ¬ ‖coeff t f‖ < gn f}.Finite :=
    Filter.eventually_cofinite.mp (((restricted_iff_tendsto_norm_coeff_cofinite f).mp hf).eventually (gt_mem_nhds hpos))
  exact hfin.subset fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht ⊢; rw [ht]; exact lt_irrefl _

theorem exists_lex_max_norm_coeff_eq_unitGaussNorm [LinearOrder σ] {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hf0 : f ≠ 0) :
    ∃ i, ‖coeff i f‖ = gn f ∧ ∀ t, toLex i < toLex t → ‖coeff t f‖ < gn f := by
  have hfin := finite_setOf_norm_coeff_eq_unitGaussNorm hf hf0
  obtain ⟨t₀, ht₀⟩ := exists_norm_coeff_eq_unitGaussNorm hf
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun t => toLex t)
    ⟨t₀, by simpa using ht₀⟩
  refine ⟨i, by simpa using hi, fun t ht => ?_⟩
  refine lt_of_le_of_ne (norm_coeff_le_unitGaussNorm hf t) fun heq => ?_
  exact absurd (hmax t (by simpa using heq)) (not_le.mpr ht)

theorem toLex_lt_or_lt_of_add_eq_add_of_ne [LinearOrder σ] {i j p q : σ →₀ ℕ} (hpq : p + q = i + j)
    (hne : (p, q) ≠ (i, j)) : toLex i < toLex p ∨ toLex j < toLex q := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rcases h1.lt_or_eq with h1 | h1
  · have : toLex (p + q) < toLex (i + j) := by
      rw [toLex_add, toLex_add]; exact add_lt_add_of_lt_of_le h1 h2
    rw [hpq] at this; exact lt_irrefl _ this
  · have hp : p = i := toLex.injective h1
    subst hp
    exact hne (by rw [add_left_cancel hpq])

theorem unitGaussNorm_mul_of_linearOrder [LinearOrder σ] {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f * h) = gn f * gn h := by
  classical
  by_cases hf0 : f = 0
  · simp [hf0, unitGaussNorm_zero]
  by_cases hh0 : h = 0
  · simp [hh0, unitGaussNorm_zero]
  obtain ⟨i, hi, hilt⟩ := exists_lex_max_norm_coeff_eq_unitGaussNorm hf hf0
  obtain ⟨j, hj, hjlt⟩ := exists_lex_max_norm_coeff_eq_unitGaussNorm hh hh0
  have hfpos := unitGaussNorm_pos hf hf0
  have hhpos := unitGaussNorm_pos hh hh0
  have hR : IsInUnitTateAlgebra (f * h) := isRestricted.mul _ hf hh
  have hi' : AchievesGaussNorm (fun a : K => ‖a‖) (fun _ : σ => (1 : ℝ)) f i := by
    show _ = gn f
    simp only [finsupp_prod_one_pow_eq_one, mul_one]; exact hi
  have hj' : AchievesGaussNorm (fun a : K => ‖a‖) (fun _ : σ => (1 : ℝ)) h j := by
    show _ = gn h
    simp only [finsupp_prod_one_pow_eq_one, mul_one]; exact hj
  refine gaussNorm_mul_eq_mul _ _ f h (hasGaussNorm_of_isRestricted hf) (hasGaussNorm_of_isRestricted hh) (hasGaussNorm_of_isRestricted hR)
    (fun a => norm_nonneg a) norm_zero IsUltrametricDist.isNonarchimedean_norm
    (fun a b => norm_mul a b) (fun a => norm_neg a) (fun x hx => norm_eq_zero.mp hx)
    (fun _ => one_pos) ⟨i, j, hi', hj', ?_⟩
  intro p hp hne
  have hpq : p.1 + p.2 = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  show ‖coeff p.1 f * coeff p.2 h‖ < ‖coeff i f‖ * ‖coeff j h‖
  rw [norm_mul, hi, hj]
  rcases toLex_lt_or_lt_of_add_eq_add_of_ne hpq (by simpa using hne) with hl | hl
  · calc ‖coeff p.1 f‖ * ‖coeff p.2 h‖ ≤ ‖coeff p.1 f‖ * gn h :=
          mul_le_mul_of_nonneg_left (norm_coeff_le_unitGaussNorm hh _) (norm_nonneg _)
      _ < gn f * gn h := mul_lt_mul_of_pos_right (hilt _ hl) hhpos
  · calc ‖coeff p.1 f‖ * ‖coeff p.2 h‖ ≤ gn f * ‖coeff p.2 h‖ :=
          mul_le_mul_of_nonneg_right (norm_coeff_le_unitGaussNorm hf _) (norm_nonneg _)
      _ < gn f * gn h := mul_lt_mul_of_pos_left (hjlt _ hl) hfpos

theorem unitGaussNorm_mul [Fintype σ] {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f * h) = gn f * gn h := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact unitGaussNorm_mul_of_linearOrder hf hh

end

end AbsoluteGrothendieck.UltrametricPolydiscs
