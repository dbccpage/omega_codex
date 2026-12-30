import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivativeOperator

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

theorem seriesOperatorOfMatrix_zero (c : ℂ_[p]) (Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    seriesOperatorOfMatrix c Th 0 = 0 := by
  have := seriesOperatorOfMatrix_smul c Th 0 (0 : Fin R → MvPowerSeries (Fin g) ℂ_[p])
  simp only [map_zero, zero_mul] at this
  exact this

theorem seriesOperatorOfMatrix_comb (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]} (hTh : isNullColMatrix Th)
    {ι' : Type} (s : Finset ι') (a : ι' → ℂ_[p]) (u : ι' → Fin R → MvPowerSeries (Fin g) ℂ_[p])
    (hu : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => ∑ l ∈ s, C (a l) * u l i) =
      fun i => ∑ l ∈ s, C (a l) * seriesOperatorOfMatrix c Th (u l) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact seriesOperatorOfMatrix_zero c Th
  | insert l s hl ih =>
    have e : (fun i => ∑ m ∈ insert l s, C (a m) * u m i) =
        (fun i => C (a l) * u l i) + fun i => ∑ m ∈ s, C (a m) * u m i := by
      funext i; rw [Finset.sum_insert hl]; rfl
    rw [e, seriesOperatorOfMatrix_add c hc0 hTh (fun i => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hu l i))
      (fun i => Subring.sum_mem _ fun m _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hu m i)),
      seriesOperatorOfMatrix_smul, ih]
    funext i
    rw [Pi.add_apply, Finset.sum_insert hl]

theorem vectorGaussNorm_mul_left_le {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) {v : Fin R → MvPowerSeries (Fin g) ℂ_[p]}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    vectorGaussNorm r (fun i => f * v i) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f * vectorGaussNorm r v := by
  refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
  rw [gaussNorm_equalRadius_mul hr hf (hv i)]
  exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)

theorem vectorGaussNorm_mul_right_le {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) {v : Fin R → MvPowerSeries (Fin g) ℂ_[p]}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    vectorGaussNorm r (fun i => v i * f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f * vectorGaussNorm r v := by
  simp_rw [mul_comm _ f]
  exact vectorGaussNorm_mul_left_le hr hf hv

theorem gauss_sub3 {r : ℝ} (hr : 0 < r) {x y z : MvPowerSeries (Fin g) ℂ_[p]}
    (hx : x ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hy : y ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hz : z ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (x - (y + z)) ≤ max (polyradiusGaussNorm (fun _ : Fin g => r) x)
      (max (polyradiusGaussNorm (fun _ : Fin g => r) y) (polyradiusGaussNorm (fun _ : Fin g => r) z)) := by
  rw [sub_eq_add_neg]
  have hyz : -(y + z) ∈ tateAlgebraEqualRadius ℂ_[p] g r := Subring.neg_mem _ (Subring.add_mem _ hy hz)
  refine (gaussNorm_equalRadius_add_le_max hr hx hyz).trans (max_le_max le_rfl ?_)
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.der_gauss_neg]
  exact gaussNorm_equalRadius_add_le_max hr hy hz

section Leaf

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)

theorem leafModuleMatrix_one :
    leafModuleMatrix (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))) =
      fun _ => (1 : Matrix (Fin 1) (Fin 1) S.PS) := by
  funext σ
  exact Matrix.map_one _ (map_zero _) (map_one _)

structure leibnizDerivativeData (a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (c : ℂ_[p])
    (Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p])
    (E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p]) : Prop where
  hR : 0 < R
  hY : ActsBySubstitution Y a
  hι : ∀ x, S.ι x = (rankOneBaseCp p).ι x
  hc0 : 0 < ‖c‖
  hc1 : ‖c‖ < 1
  hmul : ∀ σ f f', Y.act σ (f * f') = Y.act σ f * Y.act σ f'
  h1 : ∀ σ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖, Y.act σ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖
  hU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) →
    ∀ i, cocycleTwistedAction₂ Y (leafModuleMatrix U) σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖
  hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0)
  hχne : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → S.ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0
  hTh : isNullColMatrix Th
  hE : isNullColMatrix E
  dTh : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) Th
  dE : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))) c) E

variable {Y} {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p]}

theorem derivative_eq_seriesOperatorOfMatrix {R' : ℕ} (hR' : 0 < R') (hY : ActsBySubstitution Y a) (hι : ∀ x, S.ι x = (rankOneBaseCp p).ι x)
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p S.g)}
    {Θ : Fin R' × (Fin S.g →₀ ℕ) → Fin R' × (Fin S.g →₀ ℕ) → ℂ_[p]}
    (hd : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U' c) Θ) {f w : Fin R' → S.PS}
    (hfw : hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix U') f w) : w = seriesOperatorOfMatrix c Θ f := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hf := hfw.1
  have hw := hfw.2.1
  have hu := scaledCoeffFamily_c0 c hc hf
  have hu' := scaledCoeffFamily_c0 c hc hw
  rw [← sequenceToTateSeries_scaledCoeffFamily c hc f, ← sequenceToTateSeries_scaledCoeffFamily c hc w] at hfw
  have hD := (derivative_iff_sequence_derivative Y hR' hY hι H U' c hc0 hc1 _ _ hu hu').1 hfw
  have := hd.1 _ _ hu hD
  rw [← sequenceToTateSeries_scaledCoeffFamily c hc w, this]
  rfl

theorem differentiable_vectors_span_dense {R' : ℕ} (hR' : 0 < R') (hY : ActsBySubstitution Y a) (hι : ∀ x, S.ι x = (rankOneBaseCp p).ι x)
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p S.g)}
    {Θ : Fin R' × (Fin S.g →₀ ℕ) → Fin R' × (Fin S.g →₀ ℕ) → ℂ_[p]}
    (hd : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U' c) Θ) (v : Fin R' → S.PS)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (b : Fin k → ℂ_[p]) (u : Fin k → Fin R' → S.PS),
      (∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) ∧ (∀ l, ∃ w, hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix U') (u l) w) ∧
      vectorGaussNorm ‖c‖ (fun i => v i - ∑ l, C (b l) * u l i) < ε := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  obtain ⟨k, b, u, hu, hlt⟩ := hd.2 _ (scaledCoeffFamily_c0 c hc hv) ε hε
  refine ⟨k, b, fun l => sequenceToTateSeries c (u l), fun l i => sequenceToTateSeries_mem c hc (hu l).1 i,
    fun l => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (hu l).2
    exact ⟨sequenceToTateSeries c w, (derivative_iff_sequence_derivative Y hR' hY hι H U' c hc0 hc1 _ _ (hu l).1 hw.1).2 hw⟩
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

end Leaf

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
