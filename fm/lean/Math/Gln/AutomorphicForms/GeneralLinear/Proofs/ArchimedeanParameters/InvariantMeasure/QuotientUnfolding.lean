import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.UnipotentClosed

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanWhittaker

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem uni_rat {γ : GL (Fin n) k} (h : IsUnipotentFromRow 0 γ) : IsUnipotentTrivialColumns₂ 0 (rat γ : G k n) :=
  (Zs_zero_iff_unipotent _).2 (uni_map _ ((Qs_zero_iff_unipotent _).1 h))

theorem tsum_indicator_rational_mul_eq_one (B : Set (G k n)) (hB : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ 0 γ}, rat γ.1 * y ∈ B) (y : G k n) (hy : IsUnipotentTrivialColumns₂ 0 y) :
    ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, B.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * y) = 1 := by
  obtain ⟨γ0, h0, hu⟩ := hB y hy
  rw [tsum_eq_single (⟨γ0.1, (Qs_zero_iff_unipotent _).2 ((Zs_zero_iff_unipotent _).1 γ0.2)⟩ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ})]
  · exact Set.indicator_of_mem h0 _
  · intro γ hne
    refine Set.indicator_of_notMem (fun hm => hne ?_) _
    have := hu ⟨γ.1, (Zs_zero_iff_unipotent _).2 ((Qs_zero_iff_unipotent _).1 γ.2)⟩ hm
    exact Subtype.ext (congrArg Subtype.val this : γ.1 = γ0.1)

theorem L1 [Countable {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}] (ν : Measure (G k n)) (B : Set (G k n)) (hZ : ∀ᵐ y ∂ν, IsUnipotentTrivialColumns₂ 0 y) (hl : ∀ z : G k n, IsUnipotentTrivialColumns₂ 0 z → ν.map (z * ·) = ν)
    (hBm : MeasurableSet B) (hB : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ 0 γ}, rat γ.1 * y ∈ B)
    (f : G k n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂ν = ∫⁻ y in B, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, f ((rat γ.1)⁻¹ * y) ∂ν := by
  have hi : Measurable (B.indicator (1 : G k n → ℝ≥0∞)) := measurable_one.indicator hBm
  calc ∫⁻ y, f y ∂ν = ∫⁻ y, (∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, B.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * y)) * f y ∂ν :=
        lintegral_congr_ae (hZ.mono fun y hy => by simp only [tsum_indicator_rational_mul_eq_one B hB y hy, one_mul])
    _ = ∫⁻ y, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, B.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * y) * f y ∂ν := by
        simp_rw [ENNReal.tsum_mul_right]
    _ = ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, ∫⁻ y, B.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * y) * f y ∂ν :=
        lintegral_tsum fun γ => ((hi.comp (measurable_const_mul _)).mul hf).aemeasurable
    _ = ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, ∫⁻ y, B.indicator (1 : G k n → ℝ≥0∞) y * f ((rat γ.1)⁻¹ * y) ∂ν := by
        refine tsum_congr fun γ => ?_
        have h1 : ∫⁻ y, B.indicator (1 : G k n → ℝ≥0∞) y * f ((rat γ.1)⁻¹ * y) ∂(ν.map (rat γ.1 * ·)) =
            ∫⁻ y, B.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * y) * f y ∂ν := by
          have hm : Measurable fun y : G k n => B.indicator (1 : G k n → ℝ≥0∞) y * f ((rat γ.1)⁻¹ * y) := hi.mul (hf.comp (measurable_const_mul _))
          rw [lintegral_map hm (measurable_const_mul _)]
          simp only [inv_mul_cancel_left]
        rw [← h1, hl _ (uni_rat γ.2)]
    _ = ∫⁻ y, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, B.indicator (1 : G k n → ℝ≥0∞) y * f ((rat γ.1)⁻¹ * y) ∂ν :=
        (lintegral_tsum fun γ => (hi.mul (hf.comp (measurable_const_mul _))).aemeasurable).symm
    _ = ∫⁻ y in B, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, f ((rat γ.1)⁻¹ * y) ∂ν := by
        rw [← lintegral_indicator hBm]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.tsum_mul_left]
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; simp
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

theorem s1 (hq : ReductionTheoryDef4) (F w : G k n → ℝ≥0∞) (hF : Measurable F) (hw : Measurable w) (hI : IsInvariantUnipotentTrivialColumns 0 F) (y : G k n) (hy : IsUnipotentTrivialColumns₂ 0 y) :
    ∫⁻ g, F g * w g ∂Measure.haar = ∫⁻ g, F g * ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, w (y⁻¹ * (rat γ.1 * g)) ∂qm k n 0 := by
  obtain ⟨hcount, hsf, hun, -⟩ := hq k n 0
  have hFi : ∀ g, F (y⁻¹ * g) = F g := fun g => by
    have := hI y (y⁻¹ * g) hy
    rwa [mul_inv_cancel_left, eq_comm] at this
  have hm : Measurable fun g : G k n => F g * w (y⁻¹ * g) := hF.mul (hw.comp (measurable_const_mul _))
  have e1 : ∫⁻ g, F g * w g ∂Measure.haar = ∫⁻ g, F g * w (y⁻¹ * g) ∂Measure.haar := by
    rw [← lintegral_mul_left_eq_self (fun g => F g * w g) y⁻¹]
    exact lintegral_congr fun g => by rw [hFi]
  rw [e1, hun _ hm]
  refine lintegral_congr fun g => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun γ => by rw [hI _ g (uni_rat γ.2)]

theorem inner [Countable {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}] (ν : Measure (G k n)) (B : Set (G k n)) (hZ : ∀ᵐ y ∂ν, IsUnipotentTrivialColumns₂ 0 y) (hl : ∀ z : G k n, IsUnipotentTrivialColumns₂ 0 z → ν.map (z * ·) = ν)
    (hv : ν.map (·⁻¹) = ν) (hBm : MeasurableSet B)
    (hB : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ 0 γ}, rat γ.1 * y ∈ B) (w : G k n → ℝ≥0∞) (hw : Measurable w) (g : G k n) :
    ∫⁻ y in B, ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, w (y⁻¹ * (rat γ.1 * g)) ∂ν = ∫⁻ y, w (y * g) ∂ν := by
  have hm0 : Measurable fun y : G k n => w (y⁻¹ * g) := hw.comp (measurable_inv.mul_const g)
  have h2 := L1 ν B hZ hl hBm hB (fun y => w (y⁻¹ * g)) hm0
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc] at h2
  rw [← h2]
  have hm3 : Measurable fun y : G k n => w (y * g) := hw.comp (measurable_mul_const g)
  have := lintegral_map (μ := ν) hm3 measurable_inv
  rw [hv] at this
  exact this.symm

theorem hm2 [Countable {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}] (w : G k n → ℝ≥0∞) (hw : Measurable w) :
    Measurable fun p : G k n × G k n => ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, w (p.1⁻¹ * (rat γ.1 * p.2)) :=
  Measurable.tsum fun γ => hw.comp (measurable_fst.inv.mul (measurable_snd.const_mul _))

theorem hm4 [Countable {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}] (F w : G k n → ℝ≥0∞) (hF : Measurable F) (hw : Measurable w) :
    Measurable fun p : G k n × G k n => F p.2 * ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, w (p.1⁻¹ * (rat γ.1 * p.2)) :=
  (hF.comp measurable_snd).mul (hm2 w hw)

theorem lintegral_lintegral_mul_kernel_swap {X : Type} [MeasurableSpace X] (μ ν : Measure X) [SFinite μ] [SFinite ν] (F : X → ℝ≥0∞) (W : X → X → ℝ≥0∞)
    (h : Measurable fun p : X × X => F p.2 * W p.1 p.2) (h' : ∀ g, Measurable fun y => W y g) :
    ∫⁻ y, ∫⁻ g, F g * W y g ∂μ ∂ν = ∫⁻ g, F g * ∫⁻ y, W y g ∂ν ∂μ := by
  rw [lintegral_lintegral_swap (f := fun y g => F g * W y g) h.aemeasurable]
  exact lintegral_congr fun g => lintegral_const_mul _ (h' g)

theorem eq_lintegral_mul_lintegral_unfolding [Countable {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}] (μ : Measure (G k n)) (hμ : SigmaFinite μ) (ν : Measure (G k n)) [SFinite ν] (B : Set (G k n))
    (hZ : ∀ᵐ y ∂ν, IsUnipotentTrivialColumns₂ 0 y) (hl : ∀ z : G k n, IsUnipotentTrivialColumns₂ 0 z → ν.map (z * ·) = ν)
    (hv : ν.map (·⁻¹) = ν) (hBm : MeasurableSet B) (hB1 : ν B = 1)
    (hB : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ 0 γ}, rat γ.1 * y ∈ B)
    (F w : G k n → ℝ≥0∞) (hF : Measurable F) (hw : Measurable w) (I : ℝ≥0∞)
    (hs : ∀ y, IsUnipotentTrivialColumns₂ 0 y → I = ∫⁻ g, F g * ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, w (y⁻¹ * (rat γ.1 * g)) ∂μ) :
    I = ∫⁻ g, F g * ∫⁻ y, w (y * g) ∂ν ∂μ := by
  have a1 : I = ∫⁻ _y in B, I ∂ν := by
    rw [setLIntegral_const, hB1, mul_one]
  have a2 : ∫⁻ _y in B, I ∂ν =
      ∫⁻ y in B, ∫⁻ g, F g * ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, w (y⁻¹ * (rat γ.1 * g)) ∂μ ∂ν :=
    lintegral_congr_ae (ae_restrict_of_ae (hZ.mono fun y hy => hs y hy))
  have a3 := lintegral_lintegral_mul_kernel_swap μ (ν.restrict B) F (fun y g => ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, w (y⁻¹ * (rat γ.1 * g))) (hm4 F w hF hw)
    fun g => Measurable.tsum fun γ => hw.comp (measurable_inv.mul_const (rat γ.1 * g))
  refine a1.trans (a2.trans (a3.trans ?_))
  exact lintegral_congr fun g => by rw [inner ν B hZ hl hv hBm hB w hw g]

theorem lintegral_haar_mul_eq_unfold_quotient (hq : ReductionTheoryDef4) (ν : Measure (G k n)) [SFinite ν] (B : Set (G k n)) (hZ : ∀ᵐ y ∂ν, IsUnipotentTrivialColumns₂ 0 y) (hl : ∀ z : G k n, IsUnipotentTrivialColumns₂ 0 z → ν.map (z * ·) = ν)
    (hv : ν.map (·⁻¹) = ν) (hBm : MeasurableSet B) (hB1 : ν B = 1)
    (hB : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ 0 γ}, rat γ.1 * y ∈ B)
    (F w : G k n → ℝ≥0∞) (hF : Measurable F) (hw : Measurable w) (hI : IsInvariantUnipotentTrivialColumns 0 F) :
    ∫⁻ g, F g * w g ∂Measure.haar = ∫⁻ g, F g * ∫⁻ y, w (y * g) ∂ν ∂qm k n 0 :=
  have := (hq k n 0).1
  eq_lintegral_mul_lintegral_unfolding (qm k n 0) (hq k n 0).2.1 ν B hZ hl hv hBm hB1 hB F w hF hw _ fun y hy => s1 hq F w hF hw hI y hy

end GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
