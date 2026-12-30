import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.EntryBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ} {r r' : ℤ}

theorem vol (hP : St_nrP) (hb : St_bas) (hm : St_mat) (hnu : St_nu) (hE : UnipotentSubgroupsCompact) (hq : 2 ≤ q v) (hlc : AdicCompletionProperMeasure) (hr : r ≤ r') :
    ∀ (n : ℕ) (J' : Subgroup (GL (Fin n) (v.adicCompletion k))) ν', IsNr v r' J' → IsHaarProbabilityOn J' ν' →
      ∫ y, (if y ∈ UpperEntryBoundSet v n r then (1 : ℂ) else 0) ∂ν' = ((q v : ℝ) : ℂ) ^ ((r - r') * dN n) := by
  intro n
  induction n with
  | zero =>
    intro J' ν' _ hν'
    have := hν'.prob
    have : ∀ y : GL (Fin 0) (v.adicCompletion k), y ∈ UpperEntryBoundSet v 0 r := fun y a => a.elim0
    simp [this, dN]
  | succ i ih =>
    intro J' ν' hJ' hν'
    have : ProperSpace (v.adicCompletion k) := (hlc k v).1
    have : SecondCountableTopology (v.adicCompletion k) := secondCountable_of_proper
    obtain ⟨μ, hμ⟩ := (hlc k v).2.1
    have hs := ((hlc k v).2.2 μ hμ).2.1
    obtain ⟨J1, hJ1, hc1⟩ := (hE k v i).1 r'
    obtain ⟨ν1, hν1⟩ := hnu _ i J1 hc1
    obtain ⟨V, hV, H⟩ := hP k v i r' μ J' ν' J1 ν1 hJ' hν' hJ1 hν1
    obtain ⟨Ja, hJa, _⟩ := (hE k v (i + 1)).1 r
    obtain ⟨Jb, hJb, _⟩ := (hE k v i).1 r
    have := hν'.prob
    have := hν1.prob
    have hq0 : (0 : ℝ) < q v := by linarith
    have hqc : ((q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have H1 := H (fun _ => 1) continuous_const
    have H2 := H _ (ind_cont (r := r) (hb k) hq)
    have i1 : ∀ y' : GL (Fin i) (v.adicCompletion k), (∫ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r' * (p.1.2.val : ℤ)) then (1 : ℂ) else 0) ∂Measure.pi fun _ => μ) =
        (((Measure.pi fun _ => μ).real (Lam v i r') : ℝ) : ℂ) := by
      intro _
      have : (fun x : Blk (i + 1) 1 → v.adicCompletion k => if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r' * (p.1.2.val : ℤ)) then (1 : ℂ) else 0) = (Lam v i r').indicator fun _ => 1 := by
        funext x; rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl
      rw [this, integral_indicator_const _ Lam_meas]; simp
    simp only [integral_const, probReal_univ, one_smul] at H1
    rw [i1 1] at H1
    push_cast at H1
    have i2 : (∫ y', (∫ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r' * (p.1.2.val : ℤ)) then
          (if uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1) ∈ UpperEntryBoundSet v (i + 1) r then (1 : ℂ) else 0) else 0) ∂Measure.pi fun _ => μ) ∂ν1) =
        (((Measure.pi fun _ => μ).real (Lam v i r) : ℝ) : ℂ) * ((q v : ℝ) : ℂ) ^ ((r - r') * dN i) := by
      rw [← ih J1 ν1 hJ1 hν1, ← integral_const_mul]
      refine integral_congr_ae (hν1.ae.mono fun y' hy => ?_)
      simp only [pt hm hq hr hJa hJb ((hJ1 y').1 hy).1]
      rw [integral_indicator_const _ Lam_meas]; simp
    rw [H2, i2]
    have e : (Measure.pi fun _ => μ).real (Lam v i r) = (q v : ℝ) ^ ((r - r') * ∑ p : Blk (i + 1) 1, (p.1.2.val : ℤ)) * (Measure.pi fun _ => μ).real (Lam v i r') := by
      rw [measureReal_def, lam_ratio (hb k) hq μ hs r r', ENNReal.toReal_mul, ENNReal.toReal_ofReal (zpow_pos hq0 _).le, measureReal_def]
    rw [e, dN_succ, mul_add, zpow_add₀ hqc]
    push_cast
    linear_combination (-(((q v : ℝ) : ℂ) ^ ((r - r') * ∑ p : Blk (i + 1) 1, (p.1.2.val : ℤ)) * ((q v : ℝ) : ℂ) ^ ((r - r') * dN i))) * H1

end GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
