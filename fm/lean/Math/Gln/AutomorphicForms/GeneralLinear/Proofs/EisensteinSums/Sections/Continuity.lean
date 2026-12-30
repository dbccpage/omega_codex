import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.ContinuityAtInfinity
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.CompactBall

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (sec_mod)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem sec_exp (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (g : G k (i + l)) : ∃ t : ℝ, ∀ z : ℂ, sec S M b Φ Φ' z g = sec S M b Φ Φ' 0 g * exp (-z * t) := by
  unfold sec
  split_ifs with h
  · refine ⟨lnd h.choose.d, fun z => ?_⟩
    unfold BigCellDecomposition₂.vl
    have : exp (((l : ℂ) * lnd h.choose.a - i * lnd h.choose.d) / 2 - z * lnd h.choose.d) = exp (((l : ℂ) * lnd h.choose.a - i * lnd h.choose.d) / 2 - 0 * lnd h.choose.d) * exp (-z * lnd h.choose.d) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  · exact ⟨0, fun z => by simp⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → BigCellFactorsUnique → BigCellSectionWellDefined → BigCellSectionLevel → ContinuousOfLevelOfArchimedean → BigCellSectionContinuous := by
  intro hb hc hl _ _ hF hL hcL k _ _ i l S M b Φ Φ' hS
  have cz : ∀ z : ℂ, Continuous (sec S M b Φ Φ' z) := by
    intro z
    refine hcL k (i + l) (M ^ 2) _ (hL k i l S M b Φ Φ' z hS) fun g => ?_
    by_cases h : ∃ (y₁ : GL (Fin (i + l)) (EE k)) (D : BigCellDecomposition₂ k i l), D.IsAdaptedToPlaces S ∧ D.el = g * jE y₁
    · obtain ⟨y₁, D, oD, e⟩ := h
      have : (fun y : GL (Fin (i + l)) (EE k) => sec S M b Φ Φ' z (g * jE y)) = fun y => sec S M b Φ Φ' z (D.el * jE (y₁⁻¹ * y)) := by
        funext y; rw [e, map_mul, map_inv]; congr 1; group
      rw [this]
      exact (cont_y hb hc hl hF S M b Φ Φ' z hS D oD).comp (continuous_const.mul continuous_id)
    · have : (fun y : GL (Fin (i + l)) (EE k) => sec S M b Φ Φ' z (g * jE y)) = fun _ => 0 := by
        funext y
        unfold sec; rw [dif_neg]
        rintro ⟨D, oD, e⟩
        exact h ⟨y, D, oD, e⟩
      rw [this]; exact continuous_const
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, g₀⟩
  by_cases h0 : sec S M b Φ Φ' 0 g₀ = 0
  · have hz : ∀ z, sec S M b Φ Φ' z g₀ = 0 := fun z => by
      obtain ⟨t, ht⟩ := sec_exp S M b Φ Φ' g₀
      rw [ht, h0, zero_mul]
    show Tendsto _ _ (𝓝 (sec S M b Φ Φ' z₀ g₀))
    rw [hz z₀]
    refine squeeze_zero_norm' (a := fun p : ℂ × G k (i + l) => ‖sec S M b Φ Φ' ((|z₀.re| + 1 : ℝ) : ℂ) p.2‖ + ‖sec S M b Φ Φ' (-((|z₀.re| + 1 : ℝ) : ℂ)) p.2‖) ?_ ?_
    · have ho : {p : ℂ × G k (i + l) | |p.1.re| < |z₀.re| + 1} ∈ 𝓝 (z₀, g₀) :=
        (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp continuous_fst)) continuous_const).mem_nhds (by simp)
      filter_upwards [ho] with p hp
      exact sec_mod S M b Φ Φ' p.2 _ p.1 (le_of_lt hp)
    · have c : Continuous fun p : ℂ × G k (i + l) => ‖sec S M b Φ Φ' ((|z₀.re| + 1 : ℝ) : ℂ) p.2‖ + ‖sec S M b Φ Φ' (-((|z₀.re| + 1 : ℝ) : ℂ)) p.2‖ :=
        ((cz _).comp continuous_snd).norm.add ((cz _).comp continuous_snd).norm
      have := c.tendsto (z₀, g₀)
      simpa [hz] using this
  · have form : ∀ (z : ℂ) (g : G k (i + l)), sec S M b Φ Φ' 0 g ≠ 0 → sec S M b Φ Φ' z g = sec S M b Φ Φ' 0 g * exp (z * (Real.log (‖sec S M b Φ Φ' 1 g‖ / ‖sec S M b Φ Φ' 0 g‖) : ℝ)) ∧ ‖sec S M b Φ Φ' 1 g‖ ≠ 0 := by
      intro z g hg
      obtain ⟨t, ht⟩ := sec_exp S M b Φ Φ' g
      have n0 : ‖sec S M b Φ Φ' 0 g‖ ≠ 0 := norm_ne_zero_iff.2 hg
      have e1 : ‖sec S M b Φ Φ' 1 g‖ = ‖sec S M b Φ Φ' 0 g‖ * Real.exp (-t) := by
        rw [ht 1, norm_mul, Complex.norm_exp]; simp
      refine ⟨?_, by rw [e1]; exact mul_ne_zero n0 (Real.exp_pos _).ne'⟩
      rw [e1, mul_div_cancel_left₀ _ n0, Real.log_exp, ht z]; congr 2; push_cast; ring
    have cc : ContinuousAt (fun p : ℂ × G k (i + l) => sec S M b Φ Φ' 0 p.2 * exp (p.1 * (Real.log (‖sec S M b Φ Φ' 1 p.2‖ / ‖sec S M b Φ Φ' 0 p.2‖) : ℝ))) (z₀, g₀) := by
      have c0 : ContinuousAt (fun p : ℂ × G k (i + l) => sec S M b Φ Φ' 0 p.2) (z₀, g₀) := ((cz 0).comp continuous_snd).continuousAt
      have c1 : ContinuousAt (fun p : ℂ × G k (i + l) => sec S M b Φ Φ' 1 p.2) (z₀, g₀) := ((cz 1).comp continuous_snd).continuousAt
      have n0 : ‖sec S M b Φ Φ' 0 g₀‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have c2 : ContinuousAt (fun p : ℂ × G k (i + l) => Real.log (‖sec S M b Φ Φ' 1 p.2‖ / ‖sec S M b Φ Φ' 0 p.2‖)) (z₀, g₀) :=
        (c1.norm.div c0.norm n0).log (div_ne_zero (form 0 g₀ h0).2 n0)
      exact c0.mul (Complex.continuous_exp.continuousAt.comp (continuous_fst.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp c2)))
    refine cc.congr ?_
    have ho : {p : ℂ × G k (i + l) | sec S M b Φ Φ' 0 p.2 ≠ 0} ∈ 𝓝 (z₀, g₀) := (isOpen_ne_fun ((cz 0).comp continuous_snd) continuous_const).mem_nhds h0
    filter_upwards [ho] with p hp
    exact ((form p.1 p.2 hp).1).symm

end GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
