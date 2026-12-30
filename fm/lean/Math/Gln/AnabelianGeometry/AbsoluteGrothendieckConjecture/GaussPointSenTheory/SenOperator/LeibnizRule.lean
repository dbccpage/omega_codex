import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.SubstitutionDerivatives

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section FunctorialityClauseHypotheses

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

section Act1

variable {g : ℕ} (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])

theorem cocyclePadicComplexCoeff_one :
    cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))) =
      fun _ => (1 : Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin g) ℂ_[p])) := by
  funext σ
  exact Matrix.map_one _ (map_zero _) (map_one _)

structure radiusDerivativeData (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (c : ℂ_[p])
    (Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p])
    (E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]) : Prop where
  hR : 0 < R
  hY : isSubstAction Y a
  hι : ∀ x, (rankOneBaseCp p).ι x = (rankOneBaseCp p).ι x
  hc0 : 0 < ‖c‖
  hc1 : ‖c‖ < 1
  hmul : ∀ σ f f', Y σ (f * f') = Y σ f * Y σ f'
  h1 : ∀ σ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Y σ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖
  hU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) →
    ∀ i, cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖
  hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0)
  hχne : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0
  hTh : isNullColMatrix Th
  hE : isNullColMatrix E
  dTh : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) Th
  dE : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))) c) E

variable {Y} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem eq_seriesOperatorOfMatrix_of_hasSenDerivative {R' : ℕ} (hR' : 0 < R') (hY : isSubstAction Y a) (hι : ∀ x, (rankOneBaseCp p).ι x = (rankOneBaseCp p).ι x)
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p g)}
    {Θ : Fin R' × (Fin g →₀ ℕ) → Fin R' × (Fin g →₀ ℕ) → ℂ_[p]}
    (hd : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U' c) Θ) {f w : Fin R' → (MvPowerSeries (Fin g) ℂ_[p])}
    (hfw : hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff U') f w) : w = seriesOperatorOfMatrix c Θ f := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hf := hfw.1
  have hw := hfw.2.1
  have hu := scaledCoeffFamily_c0 c hc hf
  have hu' := scaledCoeffFamily_c0 c hc hw
  rw [← sequenceToTateSeries_scaledCoeffFamily c hc f, ← sequenceToTateSeries_scaledCoeffFamily c hc w] at hfw
  have hD := (hasSenDerivative_iff_coeff_derivative Y hR' hY hι H U' c hc0 hc1 _ _ hu hu').1 hfw
  have := hd.1 _ _ hu hD
  rw [← sequenceToTateSeries_scaledCoeffFamily c hc w, this]
  rfl

theorem dense_span_hasSenDerivative_vectors {R' : ℕ} (hR' : 0 < R') (hY : isSubstAction Y a) (hι : ∀ x, (rankOneBaseCp p).ι x = (rankOneBaseCp p).ι x)
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p g)}
    {Θ : Fin R' × (Fin g →₀ ℕ) → Fin R' × (Fin g →₀ ℕ) → ℂ_[p]}
    (hd : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U' c) Θ) (v : Fin R' → (MvPowerSeries (Fin g) ℂ_[p]))
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (b : Fin k → ℂ_[p]) (u : Fin k → Fin R' → (MvPowerSeries (Fin g) ℂ_[p])),
      (∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) ∧ (∀ l, ∃ w, hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff U') (u l) w) ∧
      vectorGaussNorm ‖c‖ (fun i => v i - ∑ l, C (b l) * u l i) < ε := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  obtain ⟨k, b, u, hu, hlt⟩ := hd.2 _ (scaledCoeffFamily_c0 c hc hv) ε hε
  refine ⟨k, b, fun l => sequenceToTateSeries c (u l), fun l i => sequenceToTateSeries_mem c hc (hu l).1 i,
    fun l => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (hu l).2
    exact ⟨sequenceToTateSeries c w, (hasSenDerivative_iff_coeff_derivative Y hR' hY hι H U' c hc0 hc1 _ _ (hu l).1 hw.1).2 hw⟩
  · have hc0' : tendstoZeroCofinite p (scaledCoeffFamily c v - ∑ l, b l • u l) :=
      AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_sub (scaledCoeffFamily_c0 c hc hv)
        (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_sum _ fun l _ => AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_smul _ (hu l).1)
    have e : (fun i => v i - ∑ l, C (b l) * sequenceToTateSeries c (u l) i) =
        sequenceToTateSeries c (scaledCoeffFamily c v - ∑ l, b l • u l) := by
      rw [sequenceToTateSeries_sub, sequenceToTateSeries_scaledCoeffFamily c hc, sequenceToTateSeries_sum]
      funext i
      simp only [Pi.sub_apply, Finset.sum_apply, sequenceToTateSeries_smul]
    rw [e, vectorGaussNorm_sequenceToTateSeries c hc hc0']
    exact hlt

end Act1

end FunctorialityClauseHypotheses

section Op3

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

abbrev functionDerivative (c : ℂ_[p]) (E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p])
    (f : (MvPowerSeries (Fin g) ℂ_[p])) : (MvPowerSeries (Fin g) ℂ_[p]) :=
  seriesOperatorOfMatrix c E (fun _ => f) 0

theorem functionDerivative_mem (D : radiusDerivativeData Y a H U c Th E) {f : (MvPowerSeries (Fin g) ℂ_[p])}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    functionDerivative c E f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (functionDerivative c E f) ≤
        matrixSupNorm E * polyradiusGaussNorm (fun _ : Fin g => ‖c‖) f := by
  obtain ⟨h1, h2⟩ := seriesOperatorOfMatrix_mem c D.hc0 D.hE one_pos (f := fun _ : Fin 1 => f) (fun _ => hf)
  refine ⟨h1 0, (polyradiusGaussNorm_le_vectorGaussNorm₂ _ 0).trans ?_⟩
  rwa [vectorGaussNorm_fin_one] at h2

theorem opS_mem' (D : radiusDerivativeData Y a H U c Th E) {v : Fin R → (MvPowerSeries (Fin g) ℂ_[p])}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    (∀ i, seriesOperatorOfMatrix c Th v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (seriesOperatorOfMatrix c Th v) ≤ matrixSupNorm Th * vectorGaussNorm ‖c‖ v :=
  seriesOperatorOfMatrix_mem c D.hc0 D.hTh D.hR hv

theorem leibniz_seriesOperatorOfMatrix_mul_of_hasSenDerivative (D : radiusDerivativeData Y a H U c Th E) {f f' : (MvPowerSeries (Fin g) ℂ_[p])} {v v' : Fin R → (MvPowerSeries (Fin g) ℂ_[p])}
    (hf : hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))))
      (fun _ => f) (fun _ => f'))
    (hv : hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff U) v v') :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => functionDerivative c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hf1 := hf
  rw [cocyclePadicComplexCoeff_one] at hf1
  have hL := hasSenDerivative_mul_leibniz Y D.hc0 H (cocyclePadicComplexCoeff U) D.hmul D.h1 D.hU D.hχ D.hχne hf1 hv
  have e1 := eq_seriesOperatorOfMatrix_of_hasSenDerivative D.hR D.hY D.hι D.hc0 D.hc1 D.dTh hL
  have e2 := eq_seriesOperatorOfMatrix_of_hasSenDerivative D.hR D.hY D.hι D.hc0 D.hc1 D.dTh hv
  have e3 := congrFun (eq_seriesOperatorOfMatrix_of_hasSenDerivative one_pos D.hY D.hι D.hc0 D.hc1 D.dE hf) 0
  rw [← e1, e2, e3]

theorem leibniz_seriesOperatorOfMatrix_mul_of_hasSenDerivative_left (D : radiusDerivativeData Y a H U c Th E) {f f' : (MvPowerSeries (Fin g) ℂ_[p])}
    (hf : hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))))
      (fun _ => f) (fun _ => f'))
    (v : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => functionDerivative c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hr : 0 < ‖c‖ := D.hc0
  set T := tateAlgebraEqualRadius ℂ_[p] g ‖c‖ with hTdef
  have hfT : f ∈ T := hf.1 0
  obtain ⟨hEfT, hEfb⟩ := functionDerivative_mem D hfT
  set Ψ : (Fin R → (MvPowerSeries (Fin g) ℂ_[p])) → (Fin R → (MvPowerSeries (Fin g) ℂ_[p])) := fun v => fun i =>
    seriesOperatorOfMatrix c Th (fun i => f * v i) i - (functionDerivative c E f * v i + f * seriesOperatorOfMatrix c Th v i) with hΨ
  have hfv : ∀ v : Fin R → (MvPowerSeries (Fin g) ℂ_[p]), (∀ i, v i ∈ T) → ∀ i, f * v i ∈ T := fun v hv i => T.mul_mem hfT (hv i)
  have hT : ∀ v : Fin R → (MvPowerSeries (Fin g) ℂ_[p]), (∀ i, v i ∈ T) → ∀ i, Ψ v i ∈ T := by
    intro v hv i
    exact T.sub_mem ((opS_mem' D (hfv v hv)).1 i)
      (T.add_mem (T.mul_mem hEfT (hv i)) (T.mul_mem hfT ((opS_mem' D hv).1 i)))
  have hΨ0 : Ψ v = 0 := by
    refine bounded_operator_eq_zero_of_dense hr (fun u => ∃ w, hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff U) u w) Ψ
      (max (matrixSupNorm Th * polyradiusGaussNorm (fun _ : Fin g => ‖c‖) f)
        (max (polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (functionDerivative c E f))
          (polyradiusGaussNorm (fun _ : Fin g => ‖c‖) f * matrixSupNorm Th)))
      (le_trans (polyradiusGaussNorm_nonneg _ _) ((le_max_left _ _).trans (le_max_right _ _))) hT ?_ ?_ ?_
      (fun v hv ε hε => dense_span_hasSenDerivative_vectors D.hR D.hY D.hι D.hc0 D.hc1 D.dTh v hv ε hε) v hv
    · intro v w hv hw
      have e1 : (fun i => f * (v i - w i)) = (fun i => f * v i) - fun i => f * w i := by
        funext i; simp [mul_sub]
      funext i
      simp only [hΨ, Pi.sub_apply]
      rw [e1, seriesOperatorOfMatrix_sub c D.hc0 D.hTh (hfv v hv) (hfv w hw),
        seriesOperatorOfMatrix_sub c D.hc0 D.hTh hv hw]
      simp only [Pi.sub_apply]
      ring
    · intro k b u hu hP
      funext i
      have e1 : (fun i => f * ∑ l, C (b l) * u l i) = fun i => ∑ l, C (b l) * (f * u l i) := by
        funext i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      simp only [hΨ]
      rw [e1, seriesOperatorOfMatrix_comb c D.hc0 D.hTh _ b (fun l i => f * u l i) (fun l i => hfv (u l) (hu l) i),
        seriesOperatorOfMatrix_comb c D.hc0 D.hTh _ b u hu]
      have hA : ∀ l, seriesOperatorOfMatrix c Th (fun i => f * u l i) =
          fun i => functionDerivative c E f * u l i + f * seriesOperatorOfMatrix c Th (u l) i := by
        intro l
        obtain ⟨w, hw⟩ := hP l
        exact leibniz_seriesOperatorOfMatrix_mul_of_hasSenDerivative D hf hw
      simp only [hA, Pi.zero_apply]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      ring
    · intro v hv
      refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (le_trans (polyradiusGaussNorm_nonneg _ _)
        ((le_max_left _ _).trans (le_max_right _ _))) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
      have hx := (opS_mem' D (hfv v hv)).1 i
      have hy := T.mul_mem hEfT (hv i)
      have hz := T.mul_mem hfT ((opS_mem' D hv).1 i)
      refine (gauss_sub3 hr hx hy hz).trans ?_
      rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _)]
      refine max_le_max ?_ (max_le_max ?_ ?_)
      · refine (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans ((opS_mem' D (hfv v hv)).2.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (vectorGaussNorm_mul_left_le hr hfT hv) (matrixSupNorm_nonneg _)
      · rw [gaussNorm_equalRadius_mul hr hEfT (hv i)]
        exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)
      · rw [gaussNorm_equalRadius_mul hr hfT ((opS_mem' D hv).1 i), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (opS_mem' D hv).2)
          (polyradiusGaussNorm_nonneg _ _)
  funext i
  have := congrFun hΨ0 i
  simp only [hΨ, Pi.zero_apply] at this
  exact sub_eq_zero.1 this


end Op3

section Op4

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem fin_one_powerSeries_eq_const_apply_zero (F : Fin 1 → (MvPowerSeries (Fin g) ℂ_[p])) : F = fun _ => F 0 :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem seriesOperatorOfMatrix_mul_leibniz (D : radiusDerivativeData Y a H U c Th E) (f : (MvPowerSeries (Fin g) ℂ_[p]))
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) (v : Fin R → (MvPowerSeries (Fin g) ℂ_[p]))
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => functionDerivative c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hr : 0 < ‖c‖ := D.hc0
  set T := tateAlgebraEqualRadius ℂ_[p] g ‖c‖ with hTdef
  have hOv := opS_mem' D hv
  set Ψ : (Fin 1 → (MvPowerSeries (Fin g) ℂ_[p])) → (Fin R → (MvPowerSeries (Fin g) ℂ_[p])) := fun F => fun i =>
    seriesOperatorOfMatrix c Th (fun i => F 0 * v i) i - (seriesOperatorOfMatrix c E F 0 * v i + F 0 * seriesOperatorOfMatrix c Th v i)
    with hΨ
  have hFv : ∀ F : Fin 1 → (MvPowerSeries (Fin g) ℂ_[p]), (∀ i, F i ∈ T) → ∀ i, F 0 * v i ∈ T := fun F hF i =>
    T.mul_mem (hF 0) (hv i)
  have hOE : ∀ F : Fin 1 → (MvPowerSeries (Fin g) ℂ_[p]), (∀ i, F i ∈ T) →
      (∀ i, seriesOperatorOfMatrix c E F i ∈ T) ∧ vectorGaussNorm ‖c‖ (seriesOperatorOfMatrix c E F) ≤ matrixSupNorm E * vectorGaussNorm ‖c‖ F :=
    fun F hF => seriesOperatorOfMatrix_mem c D.hc0 D.hE one_pos hF
  have hT : ∀ F : Fin 1 → (MvPowerSeries (Fin g) ℂ_[p]), (∀ i, F i ∈ T) → ∀ i, Ψ F i ∈ T := by
    intro F hF i
    exact T.sub_mem ((opS_mem' D (hFv F hF)).1 i)
      (T.add_mem (T.mul_mem ((hOE F hF).1 0) (hv i)) (T.mul_mem (hF 0) (hOv.1 i)))
  have hΨ0 : Ψ (fun _ => f) = 0 := by
    refine bounded_operator_eq_zero_of_dense hr (fun u => ∃ w, hasSenDerivative Y ‖c‖ H
        (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g)))) u w) Ψ
      (max (matrixSupNorm Th * vectorGaussNorm ‖c‖ v)
        (max (matrixSupNorm E * vectorGaussNorm ‖c‖ v) (vectorGaussNorm ‖c‖ v * matrixSupNorm Th)))
      (le_trans (mul_nonneg (matrixSupNorm_nonneg _) (vectorGaussNorm_nonneg₂ _)) (le_max_left _ _)) hT ?_ ?_ ?_
      (fun F hF ε hε => dense_span_hasSenDerivative_vectors one_pos D.hY D.hι D.hc0 D.hc1 D.dE F hF ε hε)
      (fun _ => f) (fun _ => hf)
    · intro F G hF hG
      have e1 : (fun i => (F - G) 0 * v i) = (fun i => F 0 * v i) - fun i => G 0 * v i := by
        funext i; simp [sub_mul]
      funext i
      simp only [hΨ, Pi.sub_apply]
      rw [show (fun i => (F 0 - G 0) * v i) = (fun i => (F - G) 0 * v i) from rfl, e1,
        seriesOperatorOfMatrix_sub c D.hc0 D.hTh (hFv F hF) (hFv G hG), seriesOperatorOfMatrix_sub c D.hc0 D.hE hF hG]
      simp only [Pi.sub_apply]
      ring
    · intro k b u hu hP
      funext i
      simp only [hΨ, Pi.zero_apply, Finset.sum_apply]
      have e1 : (fun i => (∑ l, C (b l) * u l 0) * v i) = fun i => ∑ l, C (b l) * (u l 0 * v i) := by
        funext i; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      rw [e1, seriesOperatorOfMatrix_comb c D.hc0 D.hTh _ b (fun l i => u l 0 * v i)
        (fun l i => T.mul_mem (hu l 0) (hv i)),
        seriesOperatorOfMatrix_comb c D.hc0 D.hE _ b u hu]
      have hA : ∀ l, seriesOperatorOfMatrix c Th (fun i => u l 0 * v i) =
          fun i => functionDerivative c E (u l 0) * v i + u l 0 * seriesOperatorOfMatrix c Th v i := by
        intro l
        obtain ⟨w, hw⟩ := hP l
        rw [fin_one_powerSeries_eq_const_apply_zero (u l), fin_one_powerSeries_eq_const_apply_zero w] at hw
        exact leibniz_seriesOperatorOfMatrix_mul_of_hasSenDerivative_left D hw v hv
      have hEu : ∀ l, functionDerivative c E (u l 0) = seriesOperatorOfMatrix c E (u l) 0 := by
        intro l; unfold functionDerivative; rw [← fin_one_powerSeries_eq_const_apply_zero (u l)]
      simp only [hA, hEu]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      ring
    · intro F hF
      have hgF : vectorGaussNorm ‖c‖ F = polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (F 0) := by
        rw [fin_one_powerSeries_eq_const_apply_zero F, vectorGaussNorm_fin_one]
      refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (le_trans (mul_nonneg (matrixSupNorm_nonneg _)
        (vectorGaussNorm_nonneg₂ _)) (le_max_left _ _)) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
      have hx := (opS_mem' D (hFv F hF)).1 i
      have hy := T.mul_mem ((hOE F hF).1 0) (hv i)
      have hz := T.mul_mem (hF 0) (hOv.1 i)
      refine (gauss_sub3 hr hx hy hz).trans ?_
      rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), hgF]
      refine max_le_max ?_ (max_le_max ?_ ?_)
      · refine (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans ((opS_mem' D (hFv F hF)).2.trans ?_)
        refine (mul_le_mul_of_nonneg_left (vectorGaussNorm_mul_left_le hr (hF 0) hv) (matrixSupNorm_nonneg _)).trans
          (le_of_eq ?_)
        ring
      · rw [gaussNorm_equalRadius_mul hr ((hOE F hF).1 0) (hv i)]
        have h1 := (polyradiusGaussNorm_le_vectorGaussNorm₂ _ 0).trans (hOE F hF).2
        rw [hgF] at h1
        calc _ ≤ (matrixSupNorm E * polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (F 0)) * vectorGaussNorm ‖c‖ v :=
              mul_le_mul h1 (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)
                (mul_nonneg (matrixSupNorm_nonneg _) (polyradiusGaussNorm_nonneg _ _))
          _ = _ := by ring
      · rw [gaussNorm_equalRadius_mul hr (hF 0) (hOv.1 i)]
        calc _ ≤ polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (F 0) * (matrixSupNorm Th * vectorGaussNorm ‖c‖ v) :=
              mul_le_mul_of_nonneg_left ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans hOv.2) (polyradiusGaussNorm_nonneg _ _)
          _ = _ := by ring
  funext i
  have := congrFun hΨ0 i
  simp only [hΨ, Pi.zero_apply] at this
  exact sub_eq_zero.1 this


end Op4

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
