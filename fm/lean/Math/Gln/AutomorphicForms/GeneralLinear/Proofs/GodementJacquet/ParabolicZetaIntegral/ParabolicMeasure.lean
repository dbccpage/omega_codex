import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.Integrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

abbrev BlockTriple (i l : ℕ) (K : Type) : Type := (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K))

def PP (μ : Measure K) (i l : ℕ) : Measure (BlockTriple i l K) :=
  ((muM μ i i).prod ((muM μ i l).prod (muM μ l l))).withDensity fun x => ENNReal.ofReal (‖(of x.2.2).det‖ ^ i)

def blockTripleMatrix {i l : ℕ} (p : BlockTriple i l K) : Mx (i + l) K := of.symm (bm p.1 p.2.1 p.2.2)

theorem meas_det {n : ℕ} : Measurable (fun x : Mx n K => ‖(of x).det‖) := by
  have h : Continuous (fun x : Mx n K => of x) := continuous_id
  exact h.matrix_det.norm.measurable

theorem measurable_zf {n : ℕ} (Φ : GL (Fin n) K → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (hex : Measurable (ex0 Φ))
    (hΨ : Measurable Ψ) : Measurable (zf Φ Ψ s) := by
  unfold zf
  exact (hex.mul hΨ).mul (Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (Real.measurable_log.comp meas_det))))

theorem int_P (μ : Measure K) (Kp : ∀ n, Subgroup (GL (Fin n) K)) (Ts : ∀ n, Set (Mx n K → ℂ)) (hL : Lc μ Kp Ts)
    (i l : ℕ) (ν : Measure (GL (Fin (i + l)) K)) (hν : IsHaarProbabilityOn (Kp (i + l)) ν) (c : ℝ)
    (hip : ((PP μ i l).prod ν).map (fun x => (of.symm (bm x.1.1 x.1.2.1 x.1.2.2 * x.2.val) : Mx (i + l) K)) =
      ENNReal.ofReal c • muM μ (i + l) (i + l))
    (hex : ∀ f : GL (Fin (i + l)) K → ℂ, Continuous f → Measurable (ex0 f)) (r : ℕ) (σ0 : ℝ)
    (hzi : ∀ σ ≥ σ0, ∀ Ψ : Mx (i + l) K → ℂ, Measurable Ψ → (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) →
      Integrable (fun x => ex0 (fun y => (sz y : ℂ) ^ r) x * Ψ x * Real.exp (σ * Real.log ‖(of x).det‖)) (muM μ (i + l) (i + l)))
    (Φ : GL (Fin (i + l)) K → ℂ) (B : ℝ) (hΦ : IsContinuousModerateGrowth r B Φ) (Ψ : Mx (i + l) K → ℂ) (hΨ : Ψ ∈ Ts (i + l)) (s : ℂ)
    (hs : σ0 ≤ s.re - (((i + l : ℕ) : ℝ) + 1) / 2) : Integrable (fun p => zf Φ Ψ s (blockTripleMatrix p)) (PP μ i l) := by
  obtain ⟨hΨc, hΨd, -⟩ := hL.dec _ Ψ hΨ
  choose Cf hCf using hΨd
  set Cf' : ℕ → ℝ := fun N => max (Cf N) 0
  have hC' : ∀ N x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ Cf' N := fun N x => (hCf N x).trans (le_max_left _ _)
  have hC0 : ∀ N, 0 ≤ Cf' N := fun N => le_max_right _ _
  set m : ℝ := ((i + l : ℕ) : ℝ) + 1 with hmdef
  have hm : 1 ≤ m := by rw [hmdef]; linarith [(Nat.cast_nonneg (i + l) : (0 : ℝ) ≤ _)]
  set Ψt : Mx (i + l) K → ℂ := RapidDecayMajorant Cf' m
  have hh := hzi _ hs Ψt pt_meas (fun N => ⟨Cf' N * m ^ N, fun x => pt_dec hC0 (by linarith) N x⟩)
  have hh2 := integrable_comp_of_map_eq_smul (meas_phi i l) hip _ hh
  haveI := hν.prob
  have hae : ∀ᵐ x ∂(PP μ i l).prod ν, x.2 ∈ Kp (i + l) := Measure.quasiMeasurePreserving_snd.ae hν.ae
  have hFm : Measurable (fun p => zf Φ Ψ s (blockTripleMatrix p)) :=
    (measurable_zf Φ Ψ s (hex Φ hΦ.1) hΨc.measurable).comp (measurable_bm i l)
  have hf : Integrable (fun x : BlockTriple i l K × GL (Fin (i + l)) K => zf Φ Ψ s (blockTripleMatrix x.1)) ((PP μ i l).prod ν) := by
    refine Integrable.mono' ((hh2.norm).const_mul (|B| * m ^ r)) (hFm.comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    have hk := (hL.cpt (i + l)).2 x.2 hx
    have hk' := (hL.cpt (i + l)).2 x.2⁻¹ (inv_mem hx)
    have hxy : 1 + ‖(of.symm (of (blockTripleMatrix x.1) * x.2.val) : Mx (i + l) K)‖ ≤ m * (1 + ‖blockTripleMatrix x.1‖) := by
      have := norm_mul_le_of_Bn_one (blockTripleMatrix x.1) x.2 hk.1
      rw [hmdef]
      nlinarith [norm_nonneg (blockTripleMatrix x.1), (Nat.cast_nonneg (i + l) : (0 : ℝ) ≤ _)]
    have := key1 Φ r B hΦ Ψ Ψt s x.2 hk'.1 hk.2.1 (blockTripleMatrix x.1) (pt_ge Ψ hC' hC0 hm _ _ hxy)
    exact this
  have h2 := ((integrable_prod_iff (hFm.comp measurable_fst).aestronglyMeasurable).1 hf).2
  have h4 : Integrable (fun p => ‖zf Φ Ψ s (blockTripleMatrix p)‖) (PP μ i l) := by
    convert h2 using 1; funext p; simp
  exact (integrable_norm_iff hFm.aestronglyMeasurable).1 h4

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
