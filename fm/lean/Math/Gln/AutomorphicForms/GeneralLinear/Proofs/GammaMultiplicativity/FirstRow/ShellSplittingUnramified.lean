import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedFirstRow

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShellSplittingUnramified
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet GeneralLinearForms.IwahoriForms GeneralLinearForms.WhittakerRays

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : AdelicAnalysis.St_bas → FirstRowRamifiedCharacter → FirstRowIntegralShellSum := by
  intro hbas hX k _ _ v μ _ m z t R hz ht hR f hf hfe e
  have B := hbas k
  have hq1 : 1 < q v := by
    obtain ⟨ϖ, hϖ⟩ := exUnif v
    have hlt : ‖ϖ.val‖ < 1 := by
      by_contra h
      push_neg at h
      have := (((B.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
      rw [map_one, hϖ] at this
      exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
    have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
    have hn : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((B.nrm v ϖ.val).2.1 1).1 hϖ
    rw [hn, zpow_neg_one] at hlt hp
    have hq0 : 0 < q v := inv_pos.1 hp
    exact (inv_lt_one₀ hq0).1 hlt
  have hq0 : 0 < q v := by linarith
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq1).ne'
  have hmul : ∀ x y : (v.adicCompletion k)ˣ, chU v [z] 0 (x * y) = chU v [z] 0 x * chU v [z] 0 y := fun x y => by
    have h1 : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.2 x.ne_zero
    have h2 : ‖y.val‖ ≠ 0 := norm_ne_zero_iff.2 y.ne_zero
    show z ^ _ = z ^ _ * z ^ _
    rw [Units.val_mul, norm_mul, Real.log_mul h1 h2, ← Complex.cpow_add _ _ hz, ← Complex.ofReal_add]
    congr 2; ring
  have hone : ∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ‖x.val‖ = 1 → chU v [z] 0 x = 1 := fun x _ hx => by
    show z ^ _ = 1
    rw [hx]; simp
  rw [hX k v μ m (chU v [z] 0) t R ht hR hmul hone f hf hfe e]
  refine finsum_congr fun e₁ => ?_
  have hsh : MeasurableSet {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)} := by
    have : {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)} = (fun x : v.adicCompletion k => ‖x‖) ⁻¹' {q v ^ (-e₁)} := by
      ext x; exact (B.nrm v x).2.1 e₁
    rw [this]; exact continuous_norm.measurable (measurableSet_singleton _)
  have hint : ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)}, psi (ev v x) * e0 v (chU v [z] 0) x ∂μ = z ^ e₁ * ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)}, psi (ev v x) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hsh fun x hx => ?_
    have hx' : Valued.v x = WithZero.exp (-e₁) := hx
    have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx'; exact WithZero.exp_ne_zero hx'.symm
    have hn : ‖x‖ = q v ^ (-e₁) := ((B.nrm v x).2.1 e₁).1 hx'
    have he0 : e0 v (chU v [z] 0) x = z ^ e₁ := by
      unfold e0
      rw [dif_neg hx0]
      show z ^ (((-Real.log ‖x‖ / Real.log (q v) : ℝ)) : ℂ) = _
      rw [hn, Real.log_zpow]
      have : -(((-e₁ : ℤ) : ℝ) * Real.log (q v)) / Real.log (q v) = (e₁ : ℝ) := by push_cast; field_simp
      rw [this, Complex.ofReal_intCast, Complex.cpow_intCast]
    show psi (ev v x) * e0 v (chU v [z] 0) x = z ^ e₁ * psi (ev v x)
    rw [he0, mul_comm]
  rw [hint]
  split_ifs <;> ring

end GeneralLinearForms.Proofs₂.ShellSplittingUnramified
