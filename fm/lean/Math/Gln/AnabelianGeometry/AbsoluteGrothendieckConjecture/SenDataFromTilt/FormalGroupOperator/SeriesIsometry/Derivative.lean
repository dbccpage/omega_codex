import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.SeriesIsometry.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.OperatorUniqueness

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem iota_chi_sub_one (σ : baseGaloisGroup p) :
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) = cyclotomicCharCp p σ - 1 := by
  rw [map_sub, map_one]; rfl

theorem chi_eq_one_iff_inertiaCyclotomicChar (σ : baseGaloisGroup p) : inertiaCyclotomicCharVal p σ = 1 ↔ inertiaCyclotomicChar p σ = 1 := by
  simp only [inertiaCyclotomicCharVal, Units.val_eq_one]

abbrev cocycleMatrixAtRadius {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (c : ℂ_[p]) :
    baseGaloisGroup p → Fin R × ℕ → Fin R × ℕ → ℂ_[p] := fun τ =>
  substitutionMatrix₂ c (τ • c) ((U τ).map (MvPowerSeries.map (rankOneBaseCp p).ι))
    (padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharValue p τ) - 1)

theorem tendstoZeroCofinite_semilinearMatrixAction (hp3 : 3 ≤ p) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (c : ℂ_[p]) (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (σ : baseGaloisGroup p) {v : Fin R × ℕ → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) : tendstoZeroCofinite p (semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v) := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hmem : ∀ i, senSemilinearAction p hp3 U σ (seqToPowerSeries p c v) i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ‖c‖ :=
    act_mem_tateAlgebraEqualRadius hp3 U σ hc0 hc1 _ fun i => seqToPowerSeries_mem_tateAlgebra c hc hv i
  obtain ⟨u, hu, hdu⟩ := (seqToPowerSeriesIsometry_holds p R c hc0 hc1).2 _ hmem
  rw [seqToPowerSeries_equivariant hp3 U c hc σ v] at hdu
  rw [← seqToPowerSeries_injective c hc hdu]
  exact hu

theorem diff_seqToPowerSeries_iff_hasSenDerivAt (hp3 : 3 ≤ p) {R : ℕ} (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (v w : Fin R × ℕ → ℂ_[p]) (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    hasSenDerivative₂ p hp3 ‖c‖ H U (seqToPowerSeries p c v) (seqToPowerSeries p c w) ↔
      hasSenDerivAt p H (cocycleMatrixAtRadius U c) v w := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hEq : ∀ σ, senSemilinearAction p hp3 U σ (seqToPowerSeries p c v) =
      seqToPowerSeries p c (semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v) := fun σ =>
    seqToPowerSeries_equivariant hp3 U c hc σ v
  have hq : ∀ σ, tendstoZeroCofinite p (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
      (semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v b - v b) - w b) := by
    intro σ
    have h1 := ((tendstoZeroCofinite_semilinearMatrixAction hp3 U c hc0 hc1 σ hv).sub hv).const_mul (cyclotomicCharCp p σ - 1)⁻¹
    have h2 := h1.sub hw
    simp only [sub_zero, mul_zero] at h2
    exact h2
  have hvec : ∀ σ, (fun i => MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (senSemilinearAction p hp3 U σ (seqToPowerSeries p c v) i - seqToPowerSeries p c v i) - seqToPowerSeries p c w i) =
      seqToPowerSeries p c (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v b - v b) - w b) := by
    intro σ
    have e : (fun b => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v b - v b) - w b) =
        (cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v - v) - w := by
      funext b; simp [smul_eq_mul]
    rw [e, seqToPowerSeries_sub, seqToPowerSeries_smul, seqToPowerSeries_sub, hEq σ, iota_chi_sub_one]
    rfl
  have hnorm : ∀ σ, vectorGaussNorm ‖c‖ (fun i => MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (senSemilinearAction p hp3 U σ (seqToPowerSeries p c v) i - seqToPowerSeries p c v i) - seqToPowerSeries p c w i) =
      vectorSupNorm p (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v b - v b) - w b) := by
    intro σ
    rw [hvec σ]
    exact vectorGaussNorm_seqToPowerSeries c hc (hq σ)
  have hset : ∀ Hv : Subgroup (padicInertiaSubgroup p), {σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1} =
      {σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1} := by
    intro Hv
    ext σ
    simp only [Set.mem_setOf_eq, ne_eq, chi_eq_one_iff_inertiaCyclotomicChar]
  have hfix : ∀ σ, senSemilinearAction p hp3 U σ (seqToPowerSeries p c v) = seqToPowerSeries p c v ↔
      semilinearMatrixAction p (cocycleMatrixAtRadius U c) σ v = v := by
    intro σ
    rw [hEq σ]
    exact ⟨fun h => seqToPowerSeries_injective c hc h, fun h => by rw [h]⟩
  constructor
  · rintro ⟨-, -, Hv, hHo, hHle, hfx, ht⟩
    refine ⟨hw, Hv, hHo, hHle, fun σ hσ h1 => (hfix σ).1 (hfx σ hσ ((chi_eq_one_iff_inertiaCyclotomicChar σ).2 h1)), ?_⟩
    rw [← hset Hv]
    exact ht.congr hnorm
  · rintro ⟨-, Hv, hHo, hHle, hfx, ht⟩
    refine ⟨fun i => seqToPowerSeries_mem_tateAlgebra c hc hv i, fun i => seqToPowerSeries_mem_tateAlgebra c hc hw i, Hv, hHo, hHle,
      fun σ hσ h1 => (hfix σ).2 (hfx σ hσ ((chi_eq_one_iff_inertiaCyclotomicChar σ).1 h1)), ?_⟩
    rw [hset Hv]
    exact ht.congr fun σ => (hnorm σ).symm

theorem derivative_eq_under_coeff_isometry : seqToPowerSeriesDeriv := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H U vb n h0 h1 v w hv hw
  obtain ⟨hc0, hc1⟩ := norm_sharpRadiusElement_pos_lt_one TD vb n h0 h1
  exact diff_seqToPowerSeries_iff_hasSenDerivAt hp3 H U (sharpRadiusElement p TD vb n) hc0 hc1 v w hv hw

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
