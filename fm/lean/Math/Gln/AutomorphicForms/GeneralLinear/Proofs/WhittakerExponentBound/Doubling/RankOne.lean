import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingRankOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k]

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem main : NumberFieldPlaces.St_q1 → MirabolicExpansion.St_co1 → WhittakerExponentBound.St_r1 := by
  intro hq hco k _ _ _ v f α hn hR
  obtain ⟨hα, φ, ⟨hc, -, -⟩, hray, y, hy, hne⟩ := hR
  obtain ⟨C, hC⟩ := hc.bdd
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have htop : co 1 0 φ = φ := (hco k f.n 1).top 0 φ (by omega)
  rw [htop] at hne
  have hj : ∀ j : ℕ, ‖α‖ ^ j * ‖φ y‖ ≤ C := by
    intro j
    have hv : Valued.v (ϖ ^ j).val = WithZero.exp (-(j : ℤ)) := by
      rw [Units.val_pow_eq_pow_val, map_pow, hϖ, ← WithZero.exp_nsmul]; congr 1; simp
    have := hray y hy (ϖ ^ j) j hv
    rw [htop] at this
    have h0 : j * (f.n - 1) = 0 := by rw [hn]; simp
    rw [h0, pow_zero, mul_one] at this
    rw [← norm_pow, ← norm_mul, ← this]; exact hC _
  have hq2 := (hq k).1 v
  have hle : ‖α‖ ≤ 1 := by
    by_contra h
    have h1 : 1 < ‖α‖ := not_le.1 h
    have hp : 0 < ‖φ y‖ := norm_pos_iff.2 hne
    obtain ⟨j, hj'⟩ := pow_unbounded_of_one_lt (C / ‖φ y‖) h1
    have := hj j
    rw [div_lt_iff₀ hp] at hj'
    linarith
  unfold ht
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) hle) (Real.log_pos (by linarith)).le

end GeneralLinearForms.Proofs₂.DoublingRankOne
