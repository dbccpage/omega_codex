import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Convergence.PointwiseBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.MajorantMeasurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability (box_mono)
open GeneralLinearForms.Proofs₂.MeasurableMajorant (continuous_diagonal_idele diagonalGL_one₅)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem f_meas (B : AdeleComponentProperties k) (ho : OmApi k n) (P : ℕ) (σ : ℝ) :
    Measurable fun y : G k n => gzMatrixProd P y * Real.exp (σ * lnd y) := by
  refine Measurable.mul ?_ (Real.continuous_exp.comp (continuous_const.mul ho.lnd.1)).measurable
  unfold gzMatrixProd
  refine Finset.measurable_prod _ fun i _ => (measurable_decayFunction B P 1).comp ?_
  exact (Units.continuous_val.matrix_elem i.divNat i.modNat).measurable

theorem gzMatrixProd_eq_zero_of_not_integral (P : ℕ) (g : G k n) (h : ¬ ∀ p, IsIntegralAdele₂ (MatrixZetaIntegrals.vec g.val p)) : gzMatrixProd P g = 0 := by
  push Not at h
  obtain ⟨p, hp⟩ := h
  unfold gzMatrixProd
  refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
  unfold gz
  rw [if_neg]; simpa using hp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_mu → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_scal → AdelicAnalysis.St_z1 → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_iw → St_I := by
  intro hbas _ hmu hln hscal hz1 hmat hom hiw k _ _ _ n σ hσ
  have B := hbas k
  have hl := hln k
  have hm := hmat (Ad k) n
  have ho := hom k n
  have := (hmu k).1
  obtain ⟨P₁, hP₁⟩ := exists_lintegral_decayFunction_lt_top B (hmu k).2.2
  set τ : ℝ := σ - n * n with hτ
  have hτσ : τ + n * n = σ := by rw [hτ]; ring
  obtain ⟨P₂, hP₂⟩ := hz1 k τ (by rw [hτ]; linarith)
  obtain ⟨C₀, hC₀⟩ := (hiw k n).1
  set C : ℝ := max C₀ 1 with hC
  obtain ⟨K, hK, hpt⟩ := pt B hl hm ho C (le_max_right _ _) P₁ P₂ τ (by rw [hτ]; linarith)
  rw [hτσ] at hpt
  set P := P₁ * (n * n) + P₂ * n + n * (Module.finrank ℚ k * (n * n)) with hP
  refine ⟨P, (f_meas B ho P σ).aestronglyMeasurable, ?_⟩
  have hnn : ∀ y : G k n, 0 ≤ gzMatrixProd P y * Real.exp (σ * lnd y) := fun y =>
    mul_nonneg (Finset.prod_nonneg fun i _ => decayFunction_nonneg₂ _ _ _) (Real.exp_pos _).le
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  obtain ⟨V, hVsub, hVo, hV1⟩ := mem_nhds_iff.1 ((continuous_diagonal_idele (k := k) (n := n)).continuousAt.preimage_mem_nhds
    (by rw [diagonalGL_one₅]; exact ho.nhd))
  set μ : Measure (Fin n → (Ad k)ˣ) := Measure.pi fun _ => Measure.haar with hμ
  have hVpos : 0 < μ V := hVo.measure_pos μ ⟨1, hV1⟩
  set mb := muA k (box 1) with hmb
  have hmbpos : 0 < mb ^ (n * n) * μ V := ENNReal.mul_pos (pow_ne_zero _ (box_pos B).ne') hVpos.ne'
  set m : ℝ≥0∞ := min (mb ^ (n * n) * μ V) 1 with hmdef
  have hm0 : m ≠ 0 := (lt_min hmbpos one_pos).ne'
  set C' : ℝ := n * C * C1 n with hC'
  have key : ∀ g : G k n, ENNReal.ofReal (gzMatrixProd P g * Real.exp (σ * lnd g)) * m ≤ ENNReal.ofReal K * ZetaMajorant P₁ P₂ τ C' g := by
    intro g
    by_cases hI : ∀ p, IsIntegralAdele₂ (MatrixZetaIntegrals.vec g.val p)
    · obtain ⟨y, o, t₀, hy, hoo, rfl⟩ := hC₀ g
      have hoo' : o ∈ (BoundedEntriesSet₂ C : Set (G k n)) := fun a b =>
        ⟨box_mono (le_max_left _ _) (hoo a b).1, box_mono (le_max_left _ _) (hoo a b).2⟩
      obtain ⟨s, hs⟩ := hpt y o t₀ hy hoo' hI
      set f : ℝ := gzMatrixProd P (y * dg t₀ * o) * Real.exp (σ * lnd (y * dg t₀ * o)) with hf
      set E : ℝ := Real.exp (ln s) ^ (n * n) with hE
      have hE0 : 0 < E := by positivity
      have h1 := Ps_ge B hl ho (hscal k) P₁ P₂ τ C' (y * dg t₀ * o) t₀ V hVo.measurableSet s (ctr (y * dg t₀))
        (ENNReal.ofReal (f / (K * E))) fun c hc x hx => by
          obtain ⟨h2, h3⟩ := hs c x (hVsub hc) hx
          refine ⟨h2, ?_⟩
          rw [majorantWeight_eq_ofReal]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by positivity)]
          calc f ≤ _ := h3
            _ = _ := by ring
      have e1 : ENNReal.ofReal f = ENNReal.ofReal K * (ENNReal.ofReal (f / (K * E)) * ENNReal.ofReal (Real.exp (ln s)) ^ (n * n)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul' hE0.le, ← ENNReal.ofReal_mul hK.le]
        congr 1
        field_simp
      calc ENNReal.ofReal f * m ≤ ENNReal.ofReal f * (mb ^ (n * n) * μ V) := by gcongr; exact min_le_left _ _
        _ = ENNReal.ofReal K * (ENNReal.ofReal (f / (K * E)) * (ENNReal.ofReal (Real.exp (ln s)) * mb) ^ (n * n) * μ V) := by
            rw [e1, mul_pow]; ring
        _ ≤ _ := by gcongr
    · rw [gzMatrixProd_eq_zero_of_not_integral P g hI]; simp
  have hfin : ∫⁻ g : G k n, ENNReal.ofReal (gzMatrixProd P g * Real.exp (σ * lnd g)) * m ∂Measure.haar < ⊤ := by
    calc _ ≤ ∫⁻ g : G k n, ENNReal.ofReal K * ZetaMajorant P₁ P₂ τ C' g ∂Measure.haar := lintegral_mono key
      _ ≤ ENNReal.ofReal K * ∫⁻ g : G k n, ZetaMajorant P₁ P₂ τ C' g ∂Measure.haar := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal K * ((∫⁻ ξ, MajorantWeight (n := n) P₁ P₂ τ ξ ∂muX k n) * (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ (n * C' * C'))) := by
          gcongr; exact Ps_int B hl ho P₁ P₂ τ C'
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (lintegral_Aw_of_lintegral_gz_lt_top B hl P₁ P₂ τ hP₁ (hP₂ 1)) (ho.cpt _).measure_lt_top)
  rw [lintegral_mul_const _ (f_meas B ho P σ).ennreal_ofReal] at hfin
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hm0] at hfin
  exact lt_irrefl _ hfin

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
