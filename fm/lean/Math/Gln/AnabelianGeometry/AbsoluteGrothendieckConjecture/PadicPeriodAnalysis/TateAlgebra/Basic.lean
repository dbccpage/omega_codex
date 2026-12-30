import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem mem_tate_iff (rh : Fin g → ℝ) (f : MvPowerSeries (Fin g) C') :
    f ∈ polyradiusTateAlgebra C' g rh ↔ MvPowerSeries.IsRestricted rh f := Iff.rfl

theorem polyradius_prod_pow_pos₂ {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (t : Fin g →₀ ℕ) :
    0 < t.prod (rh · ^ ·) :=
  Finset.prod_pos fun i _ => pow_pos (hrh i) _

theorem polyradius_prod_pow_add₂ (rh : Fin g → ℝ) (s t : Fin g →₀ ℕ) :
    (s + t).prod (rh · ^ ·) = s.prod (rh · ^ ·) * t.prod (rh · ^ ·) := by
  classical
  exact Finsupp.prod_add_index' (by simp) (fun i a b => pow_add _ _ _)

theorem hasGaussNorm_of_isRestricted₂ {rh : Fin g → ℝ} {f : MvPowerSeries (Fin g) C'}
    (hf : MvPowerSeries.IsRestricted rh f) :
    MvPowerSeries.HasGaussNorm (fun a : C' => ‖a‖) rh f :=
  Filter.Tendsto.bddAbove_range_of_cofinite hf

theorem polyradiusGaussNorm_nonneg (rh : Fin g → ℝ) (f : MvPowerSeries (Fin g) C') :
    0 ≤ polyradiusGaussNorm rh f :=
  MvPowerSeries.gaussNorm_nonneg _ rh f (fun a => norm_nonneg a)

theorem norm_coeff_mul_le_polyradiusGaussNorm {rh : Fin g → ℝ} {f : MvPowerSeries (Fin g) C'}
    (hf : MvPowerSeries.IsRestricted rh f) (t : Fin g →₀ ℕ) :
    ‖coeff t f‖ * t.prod (rh · ^ ·) ≤ polyradiusGaussNorm rh f :=
  MvPowerSeries.le_gaussNorm _ rh f (hasGaussNorm_of_isRestricted₂ hf) t

theorem polyradiusGaussNorm_le_of_forall_le {rh : Fin g → ℝ} {f : MvPowerSeries (Fin g) C'} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, ‖coeff t f‖ * t.prod (rh · ^ ·) ≤ b) : polyradiusGaussNorm rh f ≤ b :=
  Real.iSup_le h hb

theorem exists_norm_coeff_mul_eq_polyradiusGaussNorm {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) {f : MvPowerSeries (Fin g) C'}
    (hf : MvPowerSeries.IsRestricted rh f) (hf0 : f ≠ 0) :
    ∃ t, ‖coeff t f‖ * t.prod (rh · ^ ·) = polyradiusGaussNorm rh f := by
  obtain ⟨t₀, ht₀⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f).mp hf0
  set w : (Fin g →₀ ℕ) → ℝ := fun t => ‖coeff t f‖ * t.prod (rh · ^ ·) with hw
  have hε : 0 < w t₀ := mul_pos (norm_pos_iff.mpr ht₀) (polyradius_prod_pow_pos₂ hrh t₀)
  have hfin : {t | ¬ w t < w t₀}.Finite :=
    Filter.eventually_cofinite.mp (hf.eventually (gt_mem_nhds hε))
  have hne : (hfin.toFinset).Nonempty := ⟨t₀, by simp⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset w hne
  have hall : ∀ t, w t ≤ w m := by
    intro t
    by_cases ht : w t < w t₀
    · exact ht.le.trans (hmax t₀ (by simp))
    · exact hmax t (by simpa using ht)
  refine ⟨m, le_antisymm (norm_coeff_mul_le_polyradiusGaussNorm hf m) ?_⟩
  exact polyradiusGaussNorm_le_of_forall_le ((mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hrh m).le)) hall

theorem polyradiusGaussNorm_pos {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) {f : MvPowerSeries (Fin g) C'}
    (hf : MvPowerSeries.IsRestricted rh f) (hf0 : f ≠ 0) : 0 < polyradiusGaussNorm rh f := by
  obtain ⟨t₀, ht₀⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f).mp hf0
  exact (mul_pos (norm_pos_iff.mpr ht₀) (polyradius_prod_pow_pos₂ hrh t₀)).trans_le (norm_coeff_mul_le_polyradiusGaussNorm hf t₀)

theorem attain_finite {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i)
    {f : MvPowerSeries (Fin g) C'} (hf : MvPowerSeries.IsRestricted rh f) (hf0 : f ≠ 0) :
    {t | ‖coeff t f‖ * t.prod (rh · ^ ·) = polyradiusGaussNorm rh f}.Finite := by
  have hpos := polyradiusGaussNorm_pos hrh hf hf0
  have hfin : {t | ¬ ‖coeff t f‖ * t.prod (rh · ^ ·) < polyradiusGaussNorm rh f}.Finite :=
    Filter.eventually_cofinite.mp (hf.eventually (gt_mem_nhds hpos))
  exact hfin.subset fun t ht => by
    simp only [Set.mem_setOf_eq] at ht ⊢; rw [ht]; exact lt_irrefl _

theorem exists_lex_largest_max_weight_index {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i)
    {f : MvPowerSeries (Fin g) C'} (hf : MvPowerSeries.IsRestricted rh f) (hf0 : f ≠ 0) :
    ∃ i, ‖coeff i f‖ * i.prod (rh · ^ ·) = polyradiusGaussNorm rh f ∧
      ∀ t, toLex i < toLex t → ‖coeff t f‖ * t.prod (rh · ^ ·) < polyradiusGaussNorm rh f := by
  have hfin := attain_finite hrh hf hf0
  obtain ⟨t₀, ht₀⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm hrh hf hf0
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun t => toLex t)
    ⟨t₀, by simpa using ht₀⟩
  refine ⟨i, by simpa using hi, fun t ht => ?_⟩
  refine lt_of_le_of_ne (norm_coeff_mul_le_polyradiusGaussNorm hf t) fun heq => ?_
  exact absurd (hmax t (by simpa using heq)) (not_le.mpr ht)

theorem antidiag_lex {i j p q : Fin g →₀ ℕ} (hpq : p + q = i + j) (hne : (p, q) ≠ (i, j)) :
    toLex i < toLex p ∨ toLex j < toLex q := by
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

theorem polyradiusGaussNorm_mul {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i)
    {f h : MvPowerSeries (Fin g) C'} (hf : MvPowerSeries.IsRestricted rh f)
    (hh : MvPowerSeries.IsRestricted rh h) :
    polyradiusGaussNorm rh (f * h) = polyradiusGaussNorm rh f * polyradiusGaussNorm rh h := by
  classical
  by_cases hf0 : f = 0
  · simp [hf0, polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero]
  by_cases hh0 : h = 0
  · simp [hh0, polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero]
  obtain ⟨i, hi, hilt⟩ := exists_lex_largest_max_weight_index hrh hf hf0
  obtain ⟨j, hj, hjlt⟩ := exists_lex_largest_max_weight_index hrh hh hh0
  have hfpos := polyradiusGaussNorm_pos hrh hf hf0
  have hhpos := polyradiusGaussNorm_pos hrh hh hh0
  refine MvPowerSeries.gaussNorm_mul_eq_mul _ rh f h (hasGaussNorm_of_isRestricted₂ hf) (hasGaussNorm_of_isRestricted₂ hh)
    (hasGaussNorm_of_isRestricted₂ (MvPowerSeries.isRestricted.mul rh hf hh)) (fun a => norm_nonneg a)
    norm_zero (IsUltrametricDist.isNonarchimedean_norm) (fun a b => norm_mul a b)
    (fun a => norm_neg a) (fun x hx => norm_eq_zero.mp hx) hrh ⟨i, j, hi, hj, ?_⟩
  intro p hp hne
  have hpq : p.1 + p.2 = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hR := polyradius_prod_pow_pos₂ hrh (i + j)
  have key : ‖coeff p.1 f * coeff p.2 h‖ * (i + j).prod (rh · ^ ·) <
      ‖coeff i f‖ * ‖coeff j h‖ * (i + j).prod (rh · ^ ·) := by
    have e1 : ‖coeff p.1 f * coeff p.2 h‖ * (i + j).prod (rh · ^ ·) =
        (‖coeff p.1 f‖ * p.1.prod (rh · ^ ·)) * (‖coeff p.2 h‖ * p.2.prod (rh · ^ ·)) := by
      rw [← hpq, polyradius_prod_pow_add₂, norm_mul]; ring
    have e2 : ‖coeff i f‖ * ‖coeff j h‖ * (i + j).prod (rh · ^ ·) =
        polyradiusGaussNorm rh f * polyradiusGaussNorm rh h := by
      rw [← hi, ← hj, polyradius_prod_pow_add₂]; ring
    rw [e1, e2]
    have n1 : 0 ≤ ‖coeff p.1 f‖ * p.1.prod (rh · ^ ·) :=
      mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hrh _).le
    have n2 : 0 ≤ ‖coeff p.2 h‖ * p.2.prod (rh · ^ ·) :=
      mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hrh _).le
    rcases antidiag_lex hpq (by simpa using hne) with hl | hl
    · calc _ ≤ (‖coeff p.1 f‖ * p.1.prod (rh · ^ ·)) * polyradiusGaussNorm rh h :=
            mul_le_mul_of_nonneg_left (norm_coeff_mul_le_polyradiusGaussNorm hh _) n1
        _ < polyradiusGaussNorm rh f * polyradiusGaussNorm rh h := mul_lt_mul_of_pos_right (hilt _ hl) hhpos
    · calc _ ≤ polyradiusGaussNorm rh f * (‖coeff p.2 h‖ * p.2.prod (rh · ^ ·)) :=
            mul_le_mul_of_nonneg_right (norm_coeff_mul_le_polyradiusGaussNorm hf _) n2
        _ < polyradiusGaussNorm rh f * polyradiusGaussNorm rh h := mul_lt_mul_of_pos_left (hjlt _ hl) hfpos
  have := lt_of_mul_lt_mul_right key hR.le
  simpa [norm_mul] using this

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
