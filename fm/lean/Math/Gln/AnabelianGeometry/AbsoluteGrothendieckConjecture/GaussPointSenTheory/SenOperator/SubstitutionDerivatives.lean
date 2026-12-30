import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Defs

variable {p : ℕ} [Fact p.Prime]

def cocycleTwistedAction {g R : ℕ} (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) (σ : padicInertiaSubgroup p)
    (v : Fin R → MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p] :=
  (U σ).mulVec fun i => Y σ (v i)

def hasSenDerivative {g R : ℕ} (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) (r : ℝ) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) (v w : Fin R → MvPowerSeries (Fin g) ℂ_[p]) : Prop :=
  (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧ (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧
  ∃ Hv : Subgroup (padicInertiaSubgroup p), IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → cocycleTwistedAction Y U σ v = v) ∧
    Tendsto (fun σ => vectorGaussNorm r (fun i =>
        C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction Y U σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

def isSenOperatorAtRadius {g R : ℕ} (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) (Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) (r : ℝ)
    (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (T : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) : Prop :=
  (∀ v w, hasSenDerivative Y r H U v w → w = fun i => Ed (v i) + (T.mulVec v) i) ∧
  ∀ v : Fin R → MvPowerSeries (Fin g) ℂ_[p], (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R → MvPowerSeries (Fin g) ℂ_[p]),
      (∀ l, ∃ w, hasSenDerivative Y r H U (u l) w) ∧
      vectorGaussNorm r (fun i => v i - ∑ l, C (a l) * u l i) < ε

theorem DiffA_iff {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (r : ℝ)
    (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (v w : Fin R → padicComplexPowerSeries p h) :
    hasSenDerivativePowerSeries p act r H U v w ↔ hasSenDerivative (inertiaPowerSeriesAction p act) r H (cocycleOverPadicComplex p U) v w := Iff.rfl

theorem PinA_iff (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) :
    isSenOperatorPowerSeriesAtRadius p d e act c th r H U T0 ↔
      isSenOperatorAtRadius (inertiaPowerSeriesAction p act) (senDerivation₂ p d e c th) r H (cocycleOverPadicComplex p U) T0 := Iff.rfl

end Defs

section Diff


variable {p : ℕ} [Fact p.Prime] {g : ℕ}
  (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) {R : ℕ}

def isSubstAction (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]) : Prop :=
  ∀ σ f, Y σ f = semilinearSeriesAction (rankOneBaseCp p).ι a σ f

abbrev cocyclePadicComplexCoeff (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) :
    padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]) :=
  fun σ => (U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)

theorem twistedAction_sequenceToTateSeries {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} (hY : isSubstAction Y a)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (c : ℂ_[p]) (hc : c ≠ 0)
    (σ : padicInertiaSubgroup p) (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ (sequenceToTateSeries c v) =
      sequenceToTateSeries c (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) := by
  unfold cocycleTwistedAction
  have hY' : ∀ f, Y σ f = semilinearSeriesAction (rankOneBaseCp p).ι a σ f := hY σ
  simp only [hY']
  exact sequenceToTateSeries_equiv _ a U c hc σ v

theorem tendstoZeroCofinite_inertia_smul (σ : padicInertiaSubgroup p) {J : Type} {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (fun j => σ • v j) := by
  unfold tendstoZeroCofinite at *
  rw [tendsto_zero_iff_norm_tendsto_zero] at *
  exact hv.congr fun j => ((rankOneBaseCp p).isom σ (v j)).symm

theorem vectorSupNorm_inertia_smul (σ : padicInertiaSubgroup p) {J : Type} (v : J → ℂ_[p]) :
    vectorSupNorm p (fun j => σ • v j) = vectorSupNorm p v := by
  unfold vectorSupNorm
  congr 1
  funext j
  exact (rankOneBaseCp p).isom σ (v j)

theorem M_norm_le (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : padicInertiaSubgroup p) :
    isNullColMatrix (twistedSubstMatrix (rankOneBaseCp p).ι a U c σ) ∧ matrixSupNorm (twistedSubstMatrix (rankOneBaseCp p).ι a U c σ) ≤ 1 := by
  have hσc : ‖σ • c‖ = ‖c‖ := (rankOneBaseCp p).isom σ c
  obtain ⟨hM, hle⟩ := twistedSubstMatrix_isMat (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one a U c σ hσc
    (norm_pos_iff.1 hc0) hc1
  exact ⟨hM, Real.iSup_le (fun x => Real.iSup_le (fun y => hle x y) zero_le_one) zero_le_one⟩

theorem vectorSupNorm_twistedSubstMatrix_action_le (hR : 0 < R) (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : padicInertiaSubgroup p) {v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) ∧
      vectorSupNorm p (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) ≤ vectorSupNorm p v := by
  have : Nonempty (Fin R × (Fin g →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨hM, hn⟩ := M_norm_le a U c hc0 hc1 σ
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_c0 hM (tendstoZeroCofinite_inertia_smul σ hv)
  refine ⟨h1, h2.trans ?_⟩
  rw [vectorSupNorm_inertia_smul]
  exact mul_le_of_le_one_left (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_vnorm_nonneg _) hn

theorem rankOneBaseCp_iota_cyclotomicChar_sub_one (hι : ∀ x, (rankOneBaseCp p).ι x = (rankOneBaseCp p).ι x) (σ : padicInertiaSubgroup p) :
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) = cyclotomicCharCp p σ - 1 := by
  rw [hι]; exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.iota_chi_sub_one σ

theorem hasSenDerivative_iff_coeff_derivative (hR : 0 < R) {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]}
    (hY : isSubstAction Y a) (hι : ∀ x, (rankOneBaseCp p).ι x = (rankOneBaseCp p).ι x) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (v w : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) (hv : tendstoZeroCofinite p v)
    (hw : tendstoZeroCofinite p w) :
    hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff U) (sequenceToTateSeries c v) (sequenceToTateSeries c w) ↔
      hasSenDerivAt p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) v w := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hEq := fun σ => twistedAction_sequenceToTateSeries Y hY U c hc σ v
  have hq : ∀ σ, tendstoZeroCofinite p (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
      (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) := by
    intro σ
    have h1 := (((vectorSupNorm_twistedSubstMatrix_action_le hR a U c hc0 hc1 σ hv).1).sub hv).const_mul (cyclotomicCharCp p σ - 1)⁻¹
    have h2 := h1.sub hw
    simp only [sub_zero, mul_zero] at h2
    exact h2
  have hvec : ∀ σ, (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ (sequenceToTateSeries c v) i - sequenceToTateSeries c v i) - sequenceToTateSeries c w i) =
      sequenceToTateSeries c (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) := by
    intro σ
    have e : (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) =
        (cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v - v) - w := by
      funext b; simp [smul_eq_mul]
    rw [e, sequenceToTateSeries_sub, sequenceToTateSeries_smul, sequenceToTateSeries_sub, hEq σ, rankOneBaseCp_iota_cyclotomicChar_sub_one hι]
    rfl
  have hnorm : ∀ σ, vectorGaussNorm ‖c‖ (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ (sequenceToTateSeries c v) i - sequenceToTateSeries c v i) - sequenceToTateSeries c w i) =
      vectorSupNorm p (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) := by
    intro σ
    rw [hvec σ]
    exact vectorGaussNorm_sequenceToTateSeries c hc (hq σ)
  have hset : ∀ Hv : Subgroup (padicInertiaSubgroup p), {σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1} =
      {σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1} := by
    intro Hv
    ext σ
    simp only [Set.mem_setOf_eq, ne_eq, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.chi_eq_one_iff_inertiaCyclotomicChar]
  have hfix : ∀ σ, cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ (sequenceToTateSeries c v) = sequenceToTateSeries c v ↔
      semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v = v := by
    intro σ
    rw [hEq σ]
    exact ⟨fun h => sequenceToTateSeries_inj c hc h, fun h => by rw [h]⟩
  constructor
  · rintro ⟨-, -, Hv, hHo, hHle, hfx, ht⟩
    refine ⟨hw, Hv, hHo, hHle, fun σ hσ h1 =>
      (hfix σ).1 (hfx σ hσ ((AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.chi_eq_one_iff_inertiaCyclotomicChar σ).2 h1)), ?_⟩
    rw [← hset Hv]
    exact ht.congr hnorm
  · rintro ⟨-, Hv, hHo, hHle, hfx, ht⟩
    refine ⟨fun i => sequenceToTateSeries_mem c hc hv i, fun i => sequenceToTateSeries_mem c hc hw i, Hv, hHo, hHle,
      fun σ hσ h1 => (hfix σ).2 (hfx σ hσ ((AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.chi_eq_one_iff_inertiaCyclotomicChar σ).1 h1)), ?_⟩
    rw [hset Hv]
    exact ht.congr fun σ => (hnorm σ).symm


end Diff

section Leib1

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

section Leib

variable {g : ℕ} (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])

theorem hasSenDerivative_mul_leibniz {r : ℝ} (hr : 0 < r) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (hmul : ∀ σ f f', Y σ (f * f') = Y σ f * Y σ f')
    (h1 : ∀ σ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, Y σ f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) → ∀ i, cocycleTwistedAction Y U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0))
    (hχne : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0)
    {f f' : (MvPowerSeries (Fin g) ℂ_[p])} {v v' : Fin R → (MvPowerSeries (Fin g) ℂ_[p])}
    (hf : hasSenDerivative Y r H (fun _ => (1 : Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin g) ℂ_[p]))) (fun _ => f) (fun _ => f'))
    (hv : hasSenDerivative Y r H U v v') :
    hasSenDerivative Y r H U (fun i => f * v i) (fun i => f' * v i + f * v' i) := by
  obtain ⟨hfT, hf'T, Hf, hHfo, hHf, hfx, hft⟩ := hf
  obtain ⟨hvT, hv'T, Hv, hHvo, hHv, hvx, hvt⟩ := hv
  set T := tateAlgebraEqualRadius ℂ_[p] g r with hTdef
  have hfT0 : f ∈ T := hfT 0
  have hf'T0 : f' ∈ T := hf'T 0
  have hact1 : ∀ σ, cocycleTwistedAction Y (fun _ => (1 : Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin g) ℂ_[p]))) σ (fun _ => f) =
      fun _ => Y σ f := by
    intro σ; unfold cocycleTwistedAction; rw [Matrix.one_mulVec]
  have hprod : ∀ σ, cocycleTwistedAction Y U σ (fun i => f * v i) = fun i => Y σ f * cocycleTwistedAction Y U σ v i := by
    intro σ
    unfold cocycleTwistedAction
    simp only [hmul]
    funext i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨fun i => T.mul_mem hfT0 (hvT i),
    fun i => T.add_mem (T.mul_mem hf'T0 (hvT i)) (T.mul_mem hfT0 (hv'T i)),
    Hf ⊓ Hv, hHfo.inter hHvo, inf_le_left.trans hHf, ?_, ?_⟩
  · intro σ hσ hχ1
    rw [hprod σ, hvx σ (Subgroup.mem_inf.1 hσ).2 hχ1]
    have := congrFun (hfx σ (Subgroup.mem_inf.1 hσ).1 hχ1) 0
    rw [hact1 σ] at this
    simp only at this
    funext i
    rw [this]
  set F : Filter (padicInertiaSubgroup p) := 𝓝[{σ | σ ∈ Hf ⊓ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 with hFdef
  have hFf : F ≤ 𝓝[{σ | σ ∈ Hf ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 :=
    nhdsWithin_mono _ fun σ hσ => ⟨(Subgroup.mem_inf.1 hσ.1).1, hσ.2⟩
  have hFv : F ≤ 𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 :=
    nhdsWithin_mono _ fun σ hσ => ⟨(Subgroup.mem_inf.1 hσ.1).2, hσ.2⟩
  set a : padicInertiaSubgroup p → (MvPowerSeries (Fin g) ℂ_[p]) := fun σ => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with ha
  set b : padicInertiaSubgroup p → (MvPowerSeries (Fin g) ℂ_[p]) := fun σ => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) with hb
  set Fs : padicInertiaSubgroup p → (MvPowerSeries (Fin g) ℂ_[p]) := fun σ => a σ * (Y σ f - f) - f' with hFs
  set Vs : padicInertiaSubgroup p → Fin R → (MvPowerSeries (Fin g) ℂ_[p]) := fun σ i => a σ * (cocycleTwistedAction Y U σ v i - v i) - v' i with hVs
  have hA : Tendsto (fun σ => polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) (Fs σ)) F (𝓝 0) := by
    refine (hft.mono_left hFf).congr fun σ => ?_
    rw [hact1 σ, vectorGaussNorm_fin_one]
  have hW : Tendsto (fun σ => vectorGaussNorm r (Vs σ)) F (𝓝 0) := hvt.mono_left hFv
  have hχF : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) F (𝓝 0) :=
    hχ.mono_left nhdsWithin_le_nhds
  set B : padicInertiaSubgroup p → ℝ := fun σ =>
    max (max (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) (Fs σ) * max (vectorGaussNorm r v) (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ *
        max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v')))
      (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) f' * (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ * max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v'))))
      (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) f * vectorGaussNorm r (Vs σ)) with hB
  have hBt : Tendsto B F (𝓝 0) := by
    have key : Tendsto B F (𝓝 (max (max (0 * max (vectorGaussNorm r v) (0 * max 0 (vectorGaussNorm r v')))
        (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) f' * (0 * max 0 (vectorGaussNorm r v'))))
        (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) f * 0))) :=
      ((hA.mul (tendsto_const_nhds.max (hχF.mul (hW.max tendsto_const_nhds)))).max
        (tendsto_const_nhds.mul (hχF.mul (hW.max tendsto_const_nhds)))).max
        (tendsto_const_nhds.mul hW)
    simpa using key
  have hev : ∀ᶠ σ in F, inertiaCyclotomicCharVal p σ ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ using hσ.2
  refine squeeze_zero' (Filter.Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ hBt
  filter_upwards [hev] with σ hσ
  have hbne := hχne σ hσ
  have hba : b σ * a σ = 1 := by
    rw [hb, ha, ← map_mul, mul_inv_cancel₀ hbne, map_one]
  have hsf : Y σ f ∈ T := h1 σ f hfT0
  have hρv : ∀ i, cocycleTwistedAction Y U σ v i ∈ T := hU σ v hvT
  have haT : a σ ∈ T := C_mem_tateAlgebraEqualRadius₄ _
  have hbT : b σ ∈ T := C_mem_tateAlgebraEqualRadius₄ _
  have hFsT : Fs σ ∈ T := T.sub_mem (T.mul_mem haT (T.sub_mem hsf hfT0)) hf'T0
  have hVsT : ∀ i, Vs σ i ∈ T := fun i =>
    T.sub_mem (T.mul_mem haT (T.sub_mem (hρv i) (hvT i))) (hv'T i)
  have hrv : ∀ i, cocycleTwistedAction Y U σ v i - v i = b σ * (Vs σ i + v' i) := by
    intro i
    rw [hVs]
    simp only
    rw [sub_add_cancel, ← mul_assoc, hba, one_mul]
  have hgb : polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) (b σ) = ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ := gaussNorm_equalRadius_C _
  have hVv : ∀ i, polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) (Vs σ i + v' i) ≤ max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v') := fun i =>
    (gaussNorm_equalRadius_add_le_max hr (hVsT i) (hv'T i)).trans
      (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i))
  have hρb : ∀ i, polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) (cocycleTwistedAction Y U σ v i) ≤ max (vectorGaussNorm r v) (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ *
      max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v')) := by
    intro i
    have e : cocycleTwistedAction Y U σ v i = v i + b σ * (Vs σ i + v' i) := by rw [← hrv i]; ring
    rw [e]
    refine (gaussNorm_equalRadius_add_le_max hr (hvT i) (T.mul_mem hbT (T.add_mem (hVsT i) (hv'T i)))).trans
      (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) ?_)
    rw [gaussNorm_equalRadius_mul hr hbT (T.add_mem (hVsT i) (hv'T i)), hgb]
    exact mul_le_mul_of_nonneg_left (hVv i) (norm_nonneg _)
  refine vectorGaussNorm_le_of_forall_le₂ (le_trans (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (vectorGaussNorm_nonneg₂ _))
    (le_max_right _ _)) fun i => ?_
  have e : C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction Y U σ (fun i => f * v i) i - f * v i) -
      (f' * v i + f * v' i) =
      Fs σ * cocycleTwistedAction Y U σ v i + f' * (b σ * (Vs σ i + v' i)) + f * Vs σ i := by
    rw [hprod σ, ← hrv i, hFs, hVs]
    simp only [ha]
    ring
  rw [e]
  have hx1 : Fs σ * cocycleTwistedAction Y U σ v i ∈ T := T.mul_mem hFsT (hρv i)
  have hx2 : f' * (b σ * (Vs σ i + v' i)) ∈ T :=
    T.mul_mem hf'T0 (T.mul_mem hbT (T.add_mem (hVsT i) (hv'T i)))
  have hx3 : f * Vs σ i ∈ T := T.mul_mem hfT0 (hVsT i)
  refine (gaussNorm_equalRadius_add_le_max hr (T.add_mem hx1 hx2) hx3).trans (max_le_max ?_ ?_)
  · refine (gaussNorm_equalRadius_add_le_max hr hx1 hx2).trans (max_le_max ?_ ?_)
    · rw [gaussNorm_equalRadius_mul hr hFsT (hρv i)]
      exact mul_le_mul_of_nonneg_left (hρb i) (polyradiusGaussNorm_nonneg _ _)
    · rw [gaussNorm_equalRadius_mul hr hf'T0 (T.mul_mem hbT (T.add_mem (hVsT i) (hv'T i))),
        gaussNorm_equalRadius_mul hr hbT (T.add_mem (hVsT i) (hv'T i)), hgb]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hVv i) (norm_nonneg _))
        (polyradiusGaussNorm_nonneg _ _)
  · rw [gaussNorm_equalRadius_mul hr hfT0 (hVsT i)]
    exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)

end Leib

end Leib1

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
