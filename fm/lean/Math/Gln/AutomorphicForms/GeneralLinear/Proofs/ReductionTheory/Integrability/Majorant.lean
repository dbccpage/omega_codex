import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.MajorantMeasurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MeasurableMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def TorusMajorantKernel (F : (Fin n → (Ad k)ˣ) → ℝ≥0∞) (E : Set (G k n)) (g : G k n) : ℝ≥0∞ :=
  ∫⁻ t, F t * E.indicator (fun _ => (1 : ℝ≥0∞)) (dg t⁻¹ * g) ∂(Measure.pi fun _ => Measure.haar)

theorem measurable_majorant {F : (Fin n → (Ad k)ˣ) → ℝ≥0∞} (hF : Measurable F) {E : Set (G k n)} (hE : MeasurableSet E) :
    Measurable (TorusMajorantKernel F E) := (meas2 hF hE).lintegral_prod_left'

theorem lintegral_majorant (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (sf : SigmaFinite (qm k n 0)) (C : ℝ)
    (hmod : ∀ (f : G k n → ℝ≥0∞) t, Measurable f → IsInvariantUnipotentTrivialColumns 0 f → ∫⁻ g, f (dg t * g) ∂qm k n 0 =
      ENNReal.ofReal (Real.exp (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) * ∫⁻ g, f g ∂qm k n 0)
    (hE : MeasurableSet (EE' C : Set (G k n))) (hEf : qm k n 0 (EE' C : Set (G k n)) < ⊤) {F : (Fin n → (Ad k)ˣ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, TorusMajorantKernel F (EE' C) g ∂qm k n 0 = qm k n 0 (EE' C) * ∫⁻ t, F t * ENNReal.ofReal (Real.exp (-∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i)))
      ∂(Measure.pi fun _ => Measure.haar) := by
  unfold TorusMajorantKernel
  rw [lintegral_lintegral_swap (f := fun g t => F t * (EE' C : Set (G k n)).indicator (fun _ => (1 : ℝ≥0∞)) (dg t⁻¹ * g))
    ((meas2 hF hE).comp measurable_swap).aemeasurable, ← lintegral_const_mul' _ _ hEf.ne]
  refine lintegral_congr fun t => ?_
  have hi : Measurable ((EE' C : Set (G k n)).indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hE
  have hi2 : Measurable fun x : G k n => (EE' C : Set (G k n)).indicator (fun _ => (1 : ℝ≥0∞)) (dg t⁻¹ * x) :=
    hi.comp (measurable_const_mul _)
  rw [lintegral_const_mul _ hi2, hmod _ t⁻¹ hi (indicator_unipotentBounded_invariant hm C), lintegral_indicator_const hE, one_mul]
  have : ∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t⁻¹ i) = -∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i) := by
    simp [logNorm_inv_eq_neg_logNorm hl, Finset.sum_neg_distrib]
  rw [this]; ring

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → St_mat → ReductionTheoryDef4 → ReductionTheoryDef3 → St_mod → ReductionTheoryDef2 := by
  intro hln hmat hqm hom hmod k _ _ _ n p C
  have hm := hmat (Ad k) n
  have hmk := hmat k n
  have ho := hom k n
  obtain ⟨hmod1, hmod2⟩ := hmod k n
  obtain ⟨hEm, hEf⟩ := hmod2 (n * 2 * C)
  obtain ⟨-, sf, -, DD, hDm, hq0, hDu⟩ := hqm k n 0
  obtain ⟨-, -, hunf, -⟩ := hqm k n p
  obtain ⟨V, hVsub, hVo, hV1⟩ := mem_nhds_iff.1 ((continuous_diagonal_idele (k := k) (n := n)).continuousAt.preimage_mem_nhds
    (by rw [diagonalGL_one₅]; exact ho.nhd))
  set μ : Measure (Fin n → (Ad k)ˣ) := Measure.pi fun _ => Measure.haar with hμ
  have hVpos : 0 < μ V := hVo.measure_pos μ ⟨1, hV1⟩
  set m : ℝ≥0∞ := min (μ V) 1 with hmdef
  have hm0 : m ≠ 0 := (lt_min hVpos one_pos).ne'
  have hmt : m ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  refine ⟨qm k n 0 (EE' (n * 2 * C)) / m, ENNReal.div_lt_top hEf.ne hm0, fun A F hF H => ?_⟩
  set f : G k n → ℝ≥0∞ := DD.indicator (TorusMajorantKernel F (EE' (n * 2 * C))) with hf
  have hfm : Measurable f := (measurable_majorant hF hEm).indicator hDm
  have key : ∀ g, A g ≤ (∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, f (rat γ.1 * g)) / m := by
    intro g
    obtain ⟨γ, y, o, t, hγ, hy, hoo, heq, hA⟩ := H g
    obtain ⟨ν, hν, -⟩ := hDu (rat γ * g)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt)]
    have hy' : Uni (rat ν.1 * y) := by
      rw [(hm.z0 _).1]
      exact (hm.qs 0).2.1 _ _ (((hmk.map (Ad k) (algebraMap k (Ad k))).2.2.2 ν.1).2.2.1 0 ν.2) (((hm.z0 _).1).1 hy)
    have e : rat (ν.1 * γ) * g = rat ν.1 * y * dg t * o := by
      rw [map_mul, mul_assoc, heq]; simp only [mul_assoc]
    calc A g * m ≤ A g * μ V := by gcongr; exact min_le_left _ _
      _ = ∫⁻ t', ((fun h => t⁻¹ * h) ⁻¹' V).indicator (fun _ => A g) t' ∂μ := by
          rw [lintegral_indicator_const ((measurable_const_mul _) hVo.measurableSet), measure_preimage_mul]
      _ ≤ TorusMajorantKernel F (EE' (n * 2 * C)) (rat (ν.1 * γ) * g) := by
          refine lintegral_mono fun t' => ?_
          by_cases ht : t' ∈ (fun h => t⁻¹ * h) ⁻¹' V
          · have e2 : t' = t * (t⁻¹ * t') := by simp
            have hc : dg (t⁻¹ * t') ∈ (BoundedEntriesSet₂ 2 : Set (G k n)) := hVsub ht
            rw [Set.indicator_of_mem ht, e, e2, Set.indicator_of_mem (diagonal_inv_mul_mem_unipotentBounded hm ho _ o t _ hy' hoo hc), mul_one]
            exact hA _ hc
          · rw [Set.indicator_of_notMem ht]; exact zero_le
      _ = f (rat (ν.1 * γ) * g) := by
          rw [hf, Set.indicator_of_mem]; rw [map_mul, mul_assoc]; exact hν
      _ ≤ _ := ENNReal.le_tsum (f := fun γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ} => f (rat γ.1 * g))
          ⟨ν.1 * γ, (hmk.qs p).2.1 _ _ (mirabolic_of_mirabolic_zero p ν.2) hγ⟩
  calc ∫⁻ g, A g ∂qm k n p ≤ ∫⁻ g, (∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, f (rat γ.1 * g)) / m ∂qm k n p := lintegral_mono key
    _ = (∫⁻ g, f g ∂Measure.haar) / m := by
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hm0), ← hunf f hfm]
    _ = (∫⁻ g, TorusMajorantKernel F (EE' (n * 2 * C)) g ∂qm k n 0) / m := by rw [hf, lintegral_indicator hDm, hq0]
    _ = _ := by
        rw [lintegral_majorant (hln k) hm sf _ hmod1 hEm hEf hF]
        simp only [div_eq_mul_inv]; ring

end GeneralLinearForms.Proofs₂.MeasurableMajorant
