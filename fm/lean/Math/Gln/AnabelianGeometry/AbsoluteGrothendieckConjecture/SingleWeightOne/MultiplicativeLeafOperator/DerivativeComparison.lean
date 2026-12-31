import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.SeriesIsometry.Derivative

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  (Y : leafFunctionData S L) {R : ℕ}

def ActsBySubstitution (a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]) : Prop :=
  ∀ σ f, Y.act σ f = semilinearSeriesAction (rankOneBaseCp p).ι a σ f

abbrev leafModuleMatrix (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) :
    padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS :=
  fun σ => (U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)

theorem leafModuleAct_sequenceToTateSeries {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]} (hY : ActsBySubstitution Y a)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (c : ℂ_[p]) (hc : c ≠ 0)
    (σ : padicInertiaSubgroup p) (v : Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]) :
    cocycleTwistedAction₂ Y (leafModuleMatrix U) σ (sequenceToTateSeries c v) =
      sequenceToTateSeries c (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) := by
  unfold cocycleTwistedAction₂
  have hY' : ∀ f, Y.act σ f = semilinearSeriesAction (rankOneBaseCp p).ι a σ f := hY σ
  simp only [hY']
  exact sequenceToTateSeries_equiv _ a U c hc σ v

theorem tendstoZeroCofinite_smul (σ : padicInertiaSubgroup p) {J : Type} {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (fun j => σ • v j) := by
  unfold tendstoZeroCofinite at *
  rw [tendsto_zero_iff_norm_tendsto_zero] at *
  exact hv.congr fun j => ((rankOneBaseCp p).isom σ (v j)).symm

theorem vnorm_smul (σ : padicInertiaSubgroup p) {J : Type} (v : J → ℂ_[p]) :
    vectorSupNorm p (fun j => σ • v j) = vectorSupNorm p v := by
  unfold vectorSupNorm
  congr 1
  funext j
  exact (rankOneBaseCp p).isom σ (v j)

theorem twistedSubstMatrix_norm_le (a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : padicInertiaSubgroup p) :
    isNullColMatrix (twistedSubstMatrix (rankOneBaseCp p).ι a U c σ) ∧ matrixSupNorm (twistedSubstMatrix (rankOneBaseCp p).ι a U c σ) ≤ 1 := by
  have hσc : ‖σ • c‖ = ‖c‖ := (rankOneBaseCp p).isom σ c
  obtain ⟨hM, hle⟩ := twistedSubstMatrix_isMat (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one a U c σ hσc
    (norm_pos_iff.1 hc0) hc1
  exact ⟨hM, Real.iSup_le (fun x => Real.iSup_le (fun y => hle x y) zero_le_one) zero_le_one⟩

theorem rho_c0 (hR : 0 < R) (a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : padicInertiaSubgroup p) {v : Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) ∧
      vectorSupNorm p (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) ≤ vectorSupNorm p v := by
  have : Nonempty (Fin R × (Fin S.g →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨hM, hn⟩ := twistedSubstMatrix_norm_le a U c hc0 hc1 σ
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_c0 hM (tendstoZeroCofinite_smul σ hv)
  refine ⟨h1, h2.trans ?_⟩
  rw [vnorm_smul]
  exact mul_le_of_le_one_left (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_vnorm_nonneg _) hn

theorem iota_chi_sub_one_eq_cyclotomicCharCp (hι : ∀ x, S.ι x = (rankOneBaseCp p).ι x) (σ : padicInertiaSubgroup p) :
    S.ι (inertiaCyclotomicCharVal p σ - 1) = cyclotomicCharCp p σ - 1 := by
  rw [hι]; exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.iota_chi_sub_one σ

theorem derivative_iff_sequence_derivative (hR : 0 < R) {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]}
    (hY : ActsBySubstitution Y a) (hι : ∀ x, S.ι x = (rankOneBaseCp p).ι x) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (v w : Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]) (hv : tendstoZeroCofinite p v)
    (hw : tendstoZeroCofinite p w) :
    hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix U) (sequenceToTateSeries c v) (sequenceToTateSeries c w) ↔
      hasSenDerivAt p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) v w := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hEq := fun σ => leafModuleAct_sequenceToTateSeries Y hY U c hc σ v
  have hq : ∀ σ, tendstoZeroCofinite p (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
      (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) := by
    intro σ
    have h1 := (((rho_c0 hR a U c hc0 hc1 σ hv).1).sub hv).const_mul (cyclotomicCharCp p σ - 1)⁻¹
    have h2 := h1.sub hw
    simp only [sub_zero, mul_zero] at h2
    exact h2
  have hvec : ∀ σ, (fun i => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (cocycleTwistedAction₂ Y (leafModuleMatrix U) σ (sequenceToTateSeries c v) i - sequenceToTateSeries c v i) - sequenceToTateSeries c w i) =
      sequenceToTateSeries c (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) := by
    intro σ
    have e : (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) =
        (cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v - v) - w := by
      funext b; simp [smul_eq_mul]
    rw [e, sequenceToTateSeries_sub, sequenceToTateSeries_smul, sequenceToTateSeries_sub, hEq σ, iota_chi_sub_one_eq_cyclotomicCharCp hι]
    rfl
  have hnorm : ∀ σ, vectorGaussNorm ‖c‖ (fun i => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (cocycleTwistedAction₂ Y (leafModuleMatrix U) σ (sequenceToTateSeries c v) i - sequenceToTateSeries c v i) - sequenceToTateSeries c w i) =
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
  have hfix : ∀ σ, cocycleTwistedAction₂ Y (leafModuleMatrix U) σ (sequenceToTateSeries c v) = sequenceToTateSeries c v ↔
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

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
