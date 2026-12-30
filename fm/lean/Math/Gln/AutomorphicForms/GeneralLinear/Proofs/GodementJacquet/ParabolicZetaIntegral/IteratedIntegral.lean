import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.Fubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem ex_n (i l : ℕ) (s : ℂ) : s - (((i + l : ℕ) : ℂ) + 1) / 2 = s - (l : ℂ) / 2 - ((i : ℂ) + 1) / 2 := by
  push_cast; ring

theorem ex_d (i l : ℕ) (s : ℂ) (t : ℝ) (ht : 0 < t) :
    ((t ^ i : ℝ) : ℂ) * exp ((s - (((i + l : ℕ) : ℂ) + 1) / 2) * Real.log t) =
      exp ((s + (i : ℂ) / 2 - ((l : ℂ) + 1) / 2) * Real.log t) := by
  have : ((t ^ i : ℝ) : ℂ) = exp ((i : ℂ) * Real.log t) := by
    rw [← Real.exp_log (pow_pos ht i), Real.log_pow, Complex.ofReal_exp]; push_cast; ring_nf
  rw [this, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem conv (μ : Measure K) {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (Φ : GL (Fin (i + l)) K → ℂ) (s : ℂ)
    (A : Mx i K → ℂ) (D : Mx l K → ℂ) (d : Mx l K) :
    ∫ a, ((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d * (A a * D d) ∂muM μ i i =
      (if h : IsUnit (of d) then (fun u : GL (Fin l) K => LocalGodementJacquetZeta μ (MonoidHom.id _) A (fun a => Φ (bl a u)) (s - l / 2) 1)
        (1 * (MonoidHom.id _) h.unit) else 0) * D d * exp ((s + i / 2 - (l + 1) / 2) * Real.log ‖(of d).det‖) := by
  by_cases hd : IsUnit (of d)
  · rw [dif_pos hd]
    simp only [MonoidHom.id_apply, one_mul]
    have htd : 0 < ‖(of d).det‖ := norm_pos_iff.2 ((isUnit_iff_isUnit_det _).1 hd).ne_zero
    have e : ∀ a, ((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d * (A a * D d) =
        (D d * exp ((s + i / 2 - (l + 1) / 2) * Real.log ‖(of d).det‖)) *
        ((if h : IsUnit (of a) then Φ (bl (1 * (MonoidHom.id _) h.unit) hd.unit) else 0) * A a *
          exp ((s - l / 2 - (i + 1) / 2) * Real.log ‖(of a).det‖)) := by
      intro a
      by_cases ha : IsUnit (of a)
      · rw [dif_pos ha, hf_unit hbl Φ s a d ha hd, MonoidHom.id_apply, one_mul, ← ex_d i l s _ htd, ex_n]
        ring
      · rw [dif_neg ha, hf_zero hbl Φ s a d (fun h => ha h.1)]
        ring
    simp_rw [e]
    rw [integral_const_mul]
    unfold LocalGodementJacquetZeta
    ring
  · rw [dif_neg hd]
    have e : ∀ a, ((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d * (A a * D d) = 0 := fun a => by
      rw [hf_zero hbl Φ s a d (fun h => hd h.2)]; ring
    simp_rw [e]
    simp

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
