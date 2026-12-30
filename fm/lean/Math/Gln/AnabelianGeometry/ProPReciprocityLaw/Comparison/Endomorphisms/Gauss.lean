import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
open MvPowerSeries Filter Topology

variable {K : Type} [NormedField K] [IsUltrametricDist K] {g : ℕ} {f : MvPowerSeries (Fin g) K} {M : ℝ}

theorem boundedBy_of_sq (hf : IsBounded f) (hM : 0 ≤ M) (h : BoundedBy (M ^ 2) (f ^ 2)) :
    BoundedBy M f := by
  intro d
  by_contra! hd
  obtain ⟨N, hN⟩ := hf
  obtain ⟨r, hr, hr₀, hr₁⟩ : ∃ r : ℝ, M < ‖coeff d f‖ * r ^ d.degree ∧ r ∈ Set.Ioo 0 1 := by
    have : Tendsto (fun r : ℝ => ‖coeff d f‖ * r ^ d.degree) (𝓝 1) (𝓝 ‖coeff d f‖) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (((this.eventually_const_lt hd).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  let w (e : Fin g →₀ ℕ) : ℝ := ‖coeff e f‖ * r ^ e.degree
  have finite : {e | w d ≤ w e}.Finite := by
    obtain ⟨k, hk⟩ := eventually_atTop.1 <|
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul N).eventually_lt_const
        ((mul_zero N).trans_lt (hM.trans_lt hr))
    exact (Finsupp.finite_of_degree_le k).subset fun e he => le_of_not_ge fun h =>
      (hk _ h).not_ge (le_trans he (mul_le_mul_of_nonneg_right (hN e) (by positivity)))
  obtain ⟨e, he, max⟩ := Set.exists_max_image _ (fun e => toLex (w e, toLex e)) finite ⟨d, le_refl (w d)⟩
  replace max (a) : w a < w e ∨ w a = w e ∧ toLex a ≤ toLex e :=
    (lt_or_ge (w a) (w d)).elim (fun h => .inl (h.trans_le he)) fun h => Prod.Lex.toLex_le_toLex.1 (max a h)
  have large : M < w e := hr.trans_le he
  have dominant := antidiagonal_dominant norm f f e e IsUltrametricDist.isNonarchimedean_norm norm_mul
    (fun a => (norm_neg a).symm) fun ⟨a, b⟩ hab hne => by
      replace hab : a + b = e + e := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      have : w a * w b < w e * w e := by
        have : 0 ≤ w a ∧ 0 ≤ w b := ⟨by positivity, by positivity⟩
        obtain ha | ⟨ha, ha'⟩ := max a <;> obtain hb | ⟨hb, hb'⟩ := max b
        iterate 3 nlinarith
        have := (add_eq_add_iff_eq_and_eq ha' hb').1 (congrArg toLex hab)
        exact (hne (Prod.ext this.1 this.2)).elim
      simp only [w, mul_mul_mul_comm _ (r ^ _), ← pow_add, ← map_add, hab] at this
      exact (norm_mul ..).trans_lt (lt_of_mul_lt_mul_right this (by positivity))
  have bound := h (e + e)
  rw [sq f, dominant, norm_mul] at bound
  have : w e ≤ ‖coeff e f‖ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr₀.le hr₁.le)
  nlinarith

end MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
