import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizOnDenseSet
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivativeComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Filter Topology
  Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

def seriesSubstAction (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (f : MvPowerSeries (Fin h) ℂ_[p]) : MvPowerSeries (Fin h) ℂ_[p] :=
  semilinearSeriesAction (rankOneBaseCp p).ι a σ f

def semilinearVectorAction (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) : Fin R → MvPowerSeries (Fin h) ℂ_[p] :=
  ((U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)).mulVec fun i => seriesSubstAction a σ (v i)

def hasTateSenDerivative (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (r : ℝ) (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (v w : Fin R → MvPowerSeries (Fin h) ℂ_[p]) :
    Prop :=
  (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧ (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧
  ∃ Hv : Subgroup (padicInertiaSubgroup p), IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → semilinearVectorAction a U σ v = v) ∧
    Tendsto (fun σ => vectorGaussNorm r (fun i =>
        C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (semilinearVectorAction a U σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

theorem semilinearVectorAction_one (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (f : MvPowerSeries (Fin h) ℂ_[p]) :
    semilinearVectorAction a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) σ (fun _ => f) =
      fun _ => seriesSubstAction a σ f := by
  unfold semilinearVectorAction
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem seriesSubstAction_mul (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (f f' : MvPowerSeries (Fin h) ℂ_[p]) :
    seriesSubstAction a σ (f * f') = seriesSubstAction a σ f * seriesSubstAction a σ f' := by
  unfold seriesSubstAction semilinearSeriesAction
  rw [map_mul, subst_mul (hasSubst_of_constantCoeff_zero (PzC_const (rankOneBaseCp p).ι a σ))]

theorem vectorAction_sequenceToTateSeries (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (c : ℂ_[p]) (hc : c ≠ 0)
    (σ : padicInertiaSubgroup p) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    semilinearVectorAction a U σ (sequenceToTateSeries c v) = sequenceToTateSeries c (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) :=
  sequenceToTateSeries_equiv _ a U c hc σ v

theorem tendsto_norm_cyclotomic_sub_one_zero :
    Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0) := by
  have ht := (AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one (p := p)).sub_const 1
  rw [sub_self] at ht
  have ht2 := ht.norm
  rw [norm_zero] at ht2
  refine ht2.congr fun σ => ?_
  rw [map_sub, map_one]

theorem iota_cyclotomic_sub_one_ne_zero : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0 := by
  intro σ hσ h0
  have := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm (p := p) (inertiaCyclotomicCharVal p σ - 1)
  rw [h0, norm_zero] at this
  exact hσ (sub_eq_zero.1 (norm_eq_zero.1 this.symm))

theorem matrixSupNorm_twistedSubstMatrix_le_one (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : padicInertiaSubgroup p) :
    isNullColMatrix (twistedSubstMatrix (rankOneBaseCp p).ι a U c σ) ∧ matrixSupNorm (twistedSubstMatrix (rankOneBaseCp p).ι a U c σ) ≤ 1 := by
  have hσc : ‖σ • c‖ = ‖c‖ := (rankOneBaseCp p).isom σ c
  obtain ⟨hM, hle⟩ := twistedSubstMatrix_isMat (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one a U c σ hσc
    (norm_pos_iff.1 hc0) hc1
  exact ⟨hM, Real.iSup_le (fun x => Real.iSup_le (fun y => hle x y) zero_le_one) zero_le_one⟩

theorem vectorSupNorm_twistedSubstMatrix_action_le₂ (hR : 0 < R) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : padicInertiaSubgroup p) {v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) ∧
      vectorSupNorm p (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v) ≤ vectorSupNorm p v := by
  have : Nonempty (Fin R × (Fin h →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨hM, hn⟩ := matrixSupNorm_twistedSubstMatrix_le_one a U c hc0 hc1 σ
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_c0 hM (tendstoZeroCofinite_smul σ hv)
  refine ⟨h1, h2.trans ?_⟩
  rw [vnorm_smul]
  exact mul_le_of_le_one_left (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_vnorm_nonneg _) hn


theorem seriesSubstAction_mem_tateAlgebra (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) {c : ℂ_[p]} (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin h) ℂ_[p])
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) : seriesSubstAction a σ f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hv := scaledCoeffFamily_c0 c hc (f := fun _ : Fin 1 => f) (fun _ => hf)
  have e := vectorAction_sequenceToTateSeries a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c hc σ
    (scaledCoeffFamily c (fun _ : Fin 1 => f))
  rw [sequenceToTateSeries_scaledCoeffFamily c hc, semilinearVectorAction_one] at e
  have e0 := congrFun e 0
  rw [e0]
  exact sequenceToTateSeries_mem c hc (vectorSupNorm_twistedSubstMatrix_action_le₂ one_pos a _ c hc0 hc1 σ hv).1 0

theorem semilinearVectorAction_mem_tateAlgebra (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) {c : ℂ_[p]} (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) (i : Fin R) :
    semilinearVectorAction a U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hu := scaledCoeffFamily_c0 c hc hv
  have e := vectorAction_sequenceToTateSeries a U c hc σ (scaledCoeffFamily c v)
  rw [sequenceToTateSeries_scaledCoeffFamily c hc] at e
  rw [e]
  exact sequenceToTateSeries_mem c hc (vectorSupNorm_twistedSubstMatrix_action_le₂ hR a U c hc0 hc1 σ hu).1 i

theorem hasTateSenDerivative_iff_coords (hR : 0 < R) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (v w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hv : tendstoZeroCofinite p v)
    (hw : tendstoZeroCofinite p w) :
    hasTateSenDerivative a ‖c‖ H U (sequenceToTateSeries c v) (sequenceToTateSeries c w) ↔
      hasSenDerivAt p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) v w := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hEq := fun σ => vectorAction_sequenceToTateSeries a U c hc σ v
  have hq : ∀ σ, tendstoZeroCofinite p (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
      (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) := by
    intro σ
    have h1 := (((vectorSupNorm_twistedSubstMatrix_action_le₂ hR a U c hc0 hc1 σ hv).1).sub hv).const_mul (cyclotomicCharCp p σ - 1)⁻¹
    have h2 := h1.sub hw
    simp only [sub_zero, mul_zero] at h2
    exact h2
  have hvec : ∀ σ, (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (semilinearVectorAction a U σ (sequenceToTateSeries c v) i - sequenceToTateSeries c v i) - sequenceToTateSeries c w i) =
      sequenceToTateSeries c (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) := by
    intro σ
    have e : (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v b - v b) - w b) =
        (cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a U c) σ v - v) - w := by
      funext b; simp [smul_eq_mul]
    rw [e, sequenceToTateSeries_sub, sequenceToTateSeries_smul, sequenceToTateSeries_sub, hEq σ, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.iota_chi_sub_one σ]
    rfl
  have hnorm : ∀ σ, vectorGaussNorm ‖c‖ (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (semilinearVectorAction a U σ (sequenceToTateSeries c v) i - sequenceToTateSeries c v i) - sequenceToTateSeries c w i) =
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
  have hfix : ∀ σ, semilinearVectorAction a U σ (sequenceToTateSeries c v) = sequenceToTateSeries c v ↔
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

theorem hasTateSenDerivative_mul_via_leibniz (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) {r : ℝ} (hr : 0 < r)
    (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (hmul : ∀ σ f f', seriesSubstAction a σ (f * f') = seriesSubstAction a σ f * seriesSubstAction a σ f')
    (h1 : ∀ σ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h r, seriesSubstAction a σ f ∈ tateAlgebraEqualRadius ℂ_[p] h r)
    (hU : ∀ σ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) → ∀ i, semilinearVectorAction a U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h r)
    (hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0))
    (hχne : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0)
    {f f' : (MvPowerSeries (Fin h) ℂ_[p])} {v v' : Fin R → (MvPowerSeries (Fin h) ℂ_[p])}
    (hf : hasTateSenDerivative a r H (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) (fun _ => f) (fun _ => f'))
    (hv : hasTateSenDerivative a r H U v v') :
    hasTateSenDerivative a r H U (fun i => f * v i) (fun i => f' * v i + f * v' i) := by
  obtain ⟨hfT, hf'T, Hf, hHfo, hHf, hfx, hft⟩ := hf
  obtain ⟨hvT, hv'T, Hv, hHvo, hHv, hvx, hvt⟩ := hv
  set T := tateAlgebraEqualRadius ℂ_[p] h r with hTdef
  have hfT0 : f ∈ T := hfT 0
  have hf'T0 : f' ∈ T := hf'T 0
  have hact1 : ∀ σ, semilinearVectorAction a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) σ
      (fun _ => f) = fun _ => seriesSubstAction a σ f := fun σ => semilinearVectorAction_one a σ f
  have hprod : ∀ σ, semilinearVectorAction a U σ (fun i => f * v i) = fun i => seriesSubstAction a σ f * semilinearVectorAction a U σ v i := by
    intro σ
    unfold semilinearVectorAction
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
  set aa : padicInertiaSubgroup p → (MvPowerSeries (Fin h) ℂ_[p]) := fun σ => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with haa
  set b : padicInertiaSubgroup p → (MvPowerSeries (Fin h) ℂ_[p]) := fun σ => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) with hb
  set Fs : padicInertiaSubgroup p → (MvPowerSeries (Fin h) ℂ_[p]) := fun σ => aa σ * (seriesSubstAction a σ f - f) - f' with hFs
  set Vs : padicInertiaSubgroup p → Fin R → (MvPowerSeries (Fin h) ℂ_[p]) := fun σ i => aa σ * (semilinearVectorAction a U σ v i - v i) - v' i with hVs
  have hA : Tendsto (fun σ => polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) (Fs σ)) F (𝓝 0) := by
    refine (hft.mono_left hFf).congr fun σ => ?_
    rw [hact1 σ, vectorGaussNorm_fin_one]
  have hW : Tendsto (fun σ => vectorGaussNorm r (Vs σ)) F (𝓝 0) := hvt.mono_left hFv
  have hχF : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) F (𝓝 0) :=
    hχ.mono_left nhdsWithin_le_nhds
  set B : padicInertiaSubgroup p → ℝ := fun σ =>
    max (max (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) (Fs σ) * max (vectorGaussNorm r v) (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ *
        max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v')))
      (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) f' * (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ * max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v'))))
      (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) f * vectorGaussNorm r (Vs σ)) with hB
  have hBt : Tendsto B F (𝓝 0) := by
    have key : Tendsto B F (𝓝 (max (max (0 * max (vectorGaussNorm r v) (0 * max 0 (vectorGaussNorm r v')))
        (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) f' * (0 * max 0 (vectorGaussNorm r v'))))
        (polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) f * 0))) :=
      ((hA.mul (tendsto_const_nhds.max (hχF.mul (hW.max tendsto_const_nhds)))).max
        (tendsto_const_nhds.mul (hχF.mul (hW.max tendsto_const_nhds)))).max
        (tendsto_const_nhds.mul hW)
    simpa using key
  have hev : ∀ᶠ σ in F, inertiaCyclotomicCharVal p σ ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ using hσ.2
  refine squeeze_zero' (Filter.Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ hBt
  filter_upwards [hev] with σ hσ
  have hbne := hχne σ hσ
  have hba : b σ * aa σ = 1 := by
    rw [hb, haa, ← map_mul, mul_inv_cancel₀ hbne, map_one]
  have hsf : seriesSubstAction a σ f ∈ T := h1 σ f hfT0
  have hρv : ∀ i, semilinearVectorAction a U σ v i ∈ T := hU σ v hvT
  have haT : aa σ ∈ T := C_mem_tateAlgebraEqualRadius₄ _
  have hbT : b σ ∈ T := C_mem_tateAlgebraEqualRadius₄ _
  have hFsT : Fs σ ∈ T := T.sub_mem (T.mul_mem haT (T.sub_mem hsf hfT0)) hf'T0
  have hVsT : ∀ i, Vs σ i ∈ T := fun i =>
    T.sub_mem (T.mul_mem haT (T.sub_mem (hρv i) (hvT i))) (hv'T i)
  have hrv : ∀ i, semilinearVectorAction a U σ v i - v i = b σ * (Vs σ i + v' i) := by
    intro i
    rw [hVs]
    simp only
    rw [sub_add_cancel, ← mul_assoc, hba, one_mul]
  have hgb : polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) (b σ) = ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ := gaussNorm_equalRadius_C _
  have hVv : ∀ i, polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) (Vs σ i + v' i) ≤ max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v') := fun i =>
    (gaussNorm_equalRadius_add_le_max hr (hVsT i) (hv'T i)).trans
      (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i))
  have hρb : ∀ i, polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin h => r) (semilinearVectorAction a U σ v i) ≤ max (vectorGaussNorm r v) (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ *
      max (vectorGaussNorm r (Vs σ)) (vectorGaussNorm r v')) := by
    intro i
    have e : semilinearVectorAction a U σ v i = v i + b σ * (Vs σ i + v' i) := by rw [← hrv i]; ring
    rw [e]
    refine (gaussNorm_equalRadius_add_le_max hr (hvT i) (T.mul_mem hbT (T.add_mem (hVsT i) (hv'T i)))).trans
      (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) ?_)
    rw [gaussNorm_equalRadius_mul hr hbT (T.add_mem (hVsT i) (hv'T i)), hgb]
    exact mul_le_mul_of_nonneg_left (hVv i) (norm_nonneg _)
  refine vectorGaussNorm_le_of_forall_le₂ (le_trans (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (vectorGaussNorm_nonneg₂ _))
    (le_max_right _ _)) fun i => ?_
  have e : C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (semilinearVectorAction a U σ (fun i => f * v i) i - f * v i) -
      (f' * v i + f * v' i) =
      Fs σ * semilinearVectorAction a U σ v i + f' * (b σ * (Vs σ i + v' i)) + f * Vs σ i := by
    rw [hprod σ, ← hrv i, hFs, hVs]
    simp only [haa]
    ring
  rw [e]
  have hx1 : Fs σ * semilinearVectorAction a U σ v i ∈ T := T.mul_mem hFsT (hρv i)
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


theorem hasTateSenDerivative_eq_seriesOperatorOfMatrix (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) {c : ℂ_[p]}
    {R' : ℕ} (hR' : 0 < R') (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h)}
    {Θ : Fin R' × (Fin h →₀ ℕ) → Fin R' × (Fin h →₀ ℕ) → ℂ_[p]}
    (hd : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U' c) Θ) {f w : Fin R' → (MvPowerSeries (Fin h) ℂ_[p])}
    (hfw : hasTateSenDerivative a ‖c‖ H U' f w) : w = seriesOperatorOfMatrix c Θ f := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hf := hfw.1
  have hw := hfw.2.1
  have hu := scaledCoeffFamily_c0 c hc hf
  have hu' := scaledCoeffFamily_c0 c hc hw
  rw [← sequenceToTateSeries_scaledCoeffFamily c hc f, ← sequenceToTateSeries_scaledCoeffFamily c hc w] at hfw
  have hD := (hasTateSenDerivative_iff_coords hR' a H U' c hc0 hc1 _ _ hu hu').1 hfw
  have := hd.1 _ _ hu hD
  rw [← sequenceToTateSeries_scaledCoeffFamily c hc w, this]
  rfl

theorem dense_span_hasTateSenDerivative (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) {c : ℂ_[p]}
    {R' : ℕ} (hR' : 0 < R') (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h)}
    {Θ : Fin R' × (Fin h →₀ ℕ) → Fin R' × (Fin h →₀ ℕ) → ℂ_[p]}
    (hd : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U' c) Θ) (v : Fin R' → (MvPowerSeries (Fin h) ℂ_[p]))
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (b : Fin k → ℂ_[p]) (u : Fin k → Fin R' → (MvPowerSeries (Fin h) ℂ_[p])),
      (∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) ∧ (∀ l, ∃ w, hasTateSenDerivative a ‖c‖ H U' (u l) w) ∧
      vectorGaussNorm ‖c‖ (fun i => v i - ∑ l, C (b l) * u l i) < ε := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  obtain ⟨k, b, u, hu, hlt⟩ := hd.2 _ (scaledCoeffFamily_c0 c hc hv) ε hε
  refine ⟨k, b, fun l => sequenceToTateSeries c (u l), fun l i => sequenceToTateSeries_mem c hc (hu l).1 i,
    fun l => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (hu l).2
    exact ⟨sequenceToTateSeries c w, (hasTateSenDerivative_iff_coords hR' a H U' c hc0 hc1 _ _ (hu l).1 hw.1).2 hw⟩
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

section Op

variable {c : ℂ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]}

abbrev operatorOnSeries (c : ℂ_[p]) (E : Fin 1 × (Fin h →₀ ℕ) → Fin 1 × (Fin h →₀ ℕ) → ℂ_[p])
    (f : (MvPowerSeries (Fin h) ℂ_[p])) : (MvPowerSeries (Fin h) ℂ_[p]) :=
  seriesOperatorOfMatrix c E (fun _ => f) 0

theorem operatorOnSeries_mem (hc0 : 0 < ‖c‖) (hE : isNullColMatrix E) {f : (MvPowerSeries (Fin h) ℂ_[p])}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    operatorOnSeries c E f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin h => ‖c‖) (operatorOnSeries c E f) ≤
        matrixSupNorm E * polyradiusGaussNorm (fun _ : Fin h => ‖c‖) f := by
  obtain ⟨h1, h2⟩ := seriesOperatorOfMatrix_mem c hc0 hE one_pos (f := fun _ : Fin 1 => f) (fun _ => hf)
  refine ⟨h1 0, (polyradiusGaussNorm_le_vectorGaussNorm₂ _ 0).trans ?_⟩
  rwa [vectorGaussNorm_fin_one] at h2

theorem seriesOperatorOfMatrix_leibniz_of_differentiable (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (hR : 0 < R)
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (hTh : isNullColMatrix Th) (hE : isNullColMatrix E)
    (dTh : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) Th)
    (dE : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c) E) {f f' : (MvPowerSeries (Fin h) ℂ_[p])} {v v' : Fin R → (MvPowerSeries (Fin h) ℂ_[p])}
    (hf : hasTateSenDerivative a ‖c‖ H ((fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))))
      (fun _ => f) (fun _ => f'))
    (hv : hasTateSenDerivative a ‖c‖ H U v v') :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => operatorOnSeries c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hL := hasTateSenDerivative_mul_via_leibniz a hc0 H U (seriesSubstAction_mul a) (seriesSubstAction_mem_tateAlgebra a hc0 hc1) (semilinearVectorAction_mem_tateAlgebra a hc0 hc1 U)
    tendsto_norm_cyclotomic_sub_one_zero iota_cyclotomic_sub_one_ne_zero hf hv
  have e1 := hasTateSenDerivative_eq_seriesOperatorOfMatrix a H hR hc0 hc1 dTh hL
  have e2 := hasTateSenDerivative_eq_seriesOperatorOfMatrix a H hR hc0 hc1 dTh hv
  have e3 := congrFun (hasTateSenDerivative_eq_seriesOperatorOfMatrix a H one_pos hc0 hc1 dE hf) 0
  rw [← e1, e2, e3]

theorem seriesOperatorOfMatrix_leibniz_of_differentiable_left (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (hR : 0 < R)
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (hTh : isNullColMatrix Th) (hE : isNullColMatrix E)
    (dTh : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) Th)
    (dE : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c) E) {f f' : (MvPowerSeries (Fin h) ℂ_[p])}
    (hf : hasTateSenDerivative a ‖c‖ H ((fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))))
      (fun _ => f) (fun _ => f'))
    (v : Fin R → (MvPowerSeries (Fin h) ℂ_[p])) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => operatorOnSeries c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hr : 0 < ‖c‖ := hc0
  set T := tateAlgebraEqualRadius ℂ_[p] h ‖c‖ with hTdef
  have hfT : f ∈ T := hf.1 0
  obtain ⟨hEfT, hEfb⟩ := operatorOnSeries_mem hc0 hE hfT
  set Ψ : (Fin R → (MvPowerSeries (Fin h) ℂ_[p])) → (Fin R → (MvPowerSeries (Fin h) ℂ_[p])) := fun v => fun i =>
    seriesOperatorOfMatrix c Th (fun i => f * v i) i - (operatorOnSeries c E f * v i + f * seriesOperatorOfMatrix c Th v i) with hΨ
  have hfv : ∀ v : Fin R → (MvPowerSeries (Fin h) ℂ_[p]), (∀ i, v i ∈ T) → ∀ i, f * v i ∈ T := fun v hv i => T.mul_mem hfT (hv i)
  have hT : ∀ v : Fin R → (MvPowerSeries (Fin h) ℂ_[p]), (∀ i, v i ∈ T) → ∀ i, Ψ v i ∈ T := by
    intro v hv i
    exact T.sub_mem ((seriesOperatorOfMatrix_mem c hc0 hTh hR (hfv v hv)).1 i)
      (T.add_mem (T.mul_mem hEfT (hv i)) (T.mul_mem hfT ((seriesOperatorOfMatrix_mem c hc0 hTh hR hv).1 i)))
  have hΨ0 : Ψ v = 0 := by
    refine bounded_operator_eq_zero_of_dense hr (fun u => ∃ w, hasTateSenDerivative a ‖c‖ H U u w) Ψ
      (max (matrixSupNorm Th * polyradiusGaussNorm (fun _ : Fin h => ‖c‖) f)
        (max (polyradiusGaussNorm (fun _ : Fin h => ‖c‖) (operatorOnSeries c E f))
          (polyradiusGaussNorm (fun _ : Fin h => ‖c‖) f * matrixSupNorm Th)))
      (le_trans (polyradiusGaussNorm_nonneg _ _) ((le_max_left _ _).trans (le_max_right _ _))) hT ?_ ?_ ?_
      (fun v hv ε hε => dense_span_hasTateSenDerivative a H hR hc0 hc1 dTh v hv ε hε) v hv
    · intro v w hv hw
      have e1 : (fun i => f * (v i - w i)) = (fun i => f * v i) - fun i => f * w i := by
        funext i; simp [mul_sub]
      funext i
      simp only [hΨ, Pi.sub_apply]
      rw [e1, seriesOperatorOfMatrix_sub c hc0 hTh (hfv v hv) (hfv w hw),
        seriesOperatorOfMatrix_sub c hc0 hTh hv hw]
      simp only [Pi.sub_apply]
      ring
    · intro k b u hu hP
      funext i
      have e1 : (fun i => f * ∑ l, C (b l) * u l i) = fun i => ∑ l, C (b l) * (f * u l i) := by
        funext i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      simp only [hΨ]
      rw [e1, seriesOperatorOfMatrix_comb c hc0 hTh _ b (fun l i => f * u l i) (fun l i => hfv (u l) (hu l) i),
        seriesOperatorOfMatrix_comb c hc0 hTh _ b u hu]
      have hA : ∀ l, seriesOperatorOfMatrix c Th (fun i => f * u l i) =
          fun i => operatorOnSeries c E f * u l i + f * seriesOperatorOfMatrix c Th (u l) i := by
        intro l
        obtain ⟨w, hw⟩ := hP l
        exact seriesOperatorOfMatrix_leibniz_of_differentiable a H hR hc0 hc1 hTh hE dTh dE hf hw
      simp only [hA, Pi.zero_apply]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      ring
    · intro v hv
      refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (le_trans (polyradiusGaussNorm_nonneg _ _)
        ((le_max_left _ _).trans (le_max_right _ _))) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
      have hx := (seriesOperatorOfMatrix_mem c hc0 hTh hR (hfv v hv)).1 i
      have hy := T.mul_mem hEfT (hv i)
      have hz := T.mul_mem hfT ((seriesOperatorOfMatrix_mem c hc0 hTh hR hv).1 i)
      refine (gauss_sub3 hr hx hy hz).trans ?_
      rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _)]
      refine max_le_max ?_ (max_le_max ?_ ?_)
      · refine (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans ((seriesOperatorOfMatrix_mem c hc0 hTh hR (hfv v hv)).2.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (vectorGaussNorm_mul_left_le hr hfT hv) (matrixSupNorm_nonneg _)
      · rw [gaussNorm_equalRadius_mul hr hEfT (hv i)]
        exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)
      · rw [gaussNorm_equalRadius_mul hr hfT ((seriesOperatorOfMatrix_mem c hc0 hTh hR hv).1 i), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (seriesOperatorOfMatrix_mem c hc0 hTh hR hv).2)
          (polyradiusGaussNorm_nonneg _ _)
  funext i
  have := congrFun hΨ0 i
  simp only [hΨ, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

theorem fin_one_fun_eq_const (F : Fin 1 → (MvPowerSeries (Fin h) ℂ_[p])) : F = fun _ => F 0 :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem seriesOperatorOfMatrix_leibniz (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (hR : 0 < R)
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (hTh : isNullColMatrix Th) (hE : isNullColMatrix E)
    (dTh : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U c) Th)
    (dE : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c) E) (f : (MvPowerSeries (Fin h) ℂ_[p]))
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) (v : Fin R → (MvPowerSeries (Fin h) ℂ_[p]))
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => operatorOnSeries c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hr : 0 < ‖c‖ := hc0
  set T := tateAlgebraEqualRadius ℂ_[p] h ‖c‖ with hTdef
  have hOv := seriesOperatorOfMatrix_mem c hc0 hTh hR hv
  set Ψ : (Fin 1 → (MvPowerSeries (Fin h) ℂ_[p])) → (Fin R → (MvPowerSeries (Fin h) ℂ_[p])) := fun F => fun i =>
    seriesOperatorOfMatrix c Th (fun i => F 0 * v i) i - (seriesOperatorOfMatrix c E F 0 * v i + F 0 * seriesOperatorOfMatrix c Th v i)
    with hΨ
  have hFv : ∀ F : Fin 1 → (MvPowerSeries (Fin h) ℂ_[p]), (∀ i, F i ∈ T) → ∀ i, F 0 * v i ∈ T := fun F hF i =>
    T.mul_mem (hF 0) (hv i)
  have hOE : ∀ F : Fin 1 → (MvPowerSeries (Fin h) ℂ_[p]), (∀ i, F i ∈ T) →
      (∀ i, seriesOperatorOfMatrix c E F i ∈ T) ∧ vectorGaussNorm ‖c‖ (seriesOperatorOfMatrix c E F) ≤ matrixSupNorm E * vectorGaussNorm ‖c‖ F :=
    fun F hF => seriesOperatorOfMatrix_mem c hc0 hE one_pos hF
  have hT : ∀ F : Fin 1 → (MvPowerSeries (Fin h) ℂ_[p]), (∀ i, F i ∈ T) → ∀ i, Ψ F i ∈ T := by
    intro F hF i
    exact T.sub_mem ((seriesOperatorOfMatrix_mem c hc0 hTh hR (hFv F hF)).1 i)
      (T.add_mem (T.mul_mem ((hOE F hF).1 0) (hv i)) (T.mul_mem (hF 0) (hOv.1 i)))
  have hΨ0 : Ψ (fun _ => f) = 0 := by
    refine bounded_operator_eq_zero_of_dense hr (fun u => ∃ w, hasTateSenDerivative a ‖c‖ H
        ((fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h)))) u w) Ψ
      (max (matrixSupNorm Th * vectorGaussNorm ‖c‖ v)
        (max (matrixSupNorm E * vectorGaussNorm ‖c‖ v) (vectorGaussNorm ‖c‖ v * matrixSupNorm Th)))
      (le_trans (mul_nonneg (matrixSupNorm_nonneg _) (vectorGaussNorm_nonneg₂ _)) (le_max_left _ _)) hT ?_ ?_ ?_
      (fun F hF ε hε => dense_span_hasTateSenDerivative a H one_pos hc0 hc1 dE F hF ε hε)
      (fun _ => f) (fun _ => hf)
    · intro F G hF hG
      have e1 : (fun i => (F - G) 0 * v i) = (fun i => F 0 * v i) - fun i => G 0 * v i := by
        funext i; simp [sub_mul]
      funext i
      simp only [hΨ, Pi.sub_apply]
      rw [show (fun i => (F 0 - G 0) * v i) = (fun i => (F - G) 0 * v i) from rfl, e1,
        seriesOperatorOfMatrix_sub c hc0 hTh (hFv F hF) (hFv G hG), seriesOperatorOfMatrix_sub c hc0 hE hF hG]
      simp only [Pi.sub_apply]
      ring
    · intro k b u hu hP
      funext i
      simp only [hΨ, Pi.zero_apply, Finset.sum_apply]
      have e1 : (fun i => (∑ l, C (b l) * u l 0) * v i) = fun i => ∑ l, C (b l) * (u l 0 * v i) := by
        funext i; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      rw [e1, seriesOperatorOfMatrix_comb c hc0 hTh _ b (fun l i => u l 0 * v i)
        (fun l i => T.mul_mem (hu l 0) (hv i)),
        seriesOperatorOfMatrix_comb c hc0 hE _ b u hu]
      have hA : ∀ l, seriesOperatorOfMatrix c Th (fun i => u l 0 * v i) =
          fun i => operatorOnSeries c E (u l 0) * v i + u l 0 * seriesOperatorOfMatrix c Th v i := by
        intro l
        obtain ⟨w, hw⟩ := hP l
        rw [fin_one_fun_eq_const (u l), fin_one_fun_eq_const w] at hw
        exact seriesOperatorOfMatrix_leibniz_of_differentiable_left a H hR hc0 hc1 hTh hE dTh dE hw v hv
      have hEu : ∀ l, operatorOnSeries c E (u l 0) = seriesOperatorOfMatrix c E (u l) 0 := by
        intro l; unfold operatorOnSeries; rw [← fin_one_fun_eq_const (u l)]
      simp only [hA, hEu]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      ring
    · intro F hF
      have hgF : vectorGaussNorm ‖c‖ F = polyradiusGaussNorm (fun _ : Fin h => ‖c‖) (F 0) := by
        rw [fin_one_fun_eq_const F, vectorGaussNorm_fin_one]
      refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (le_trans (mul_nonneg (matrixSupNorm_nonneg _)
        (vectorGaussNorm_nonneg₂ _)) (le_max_left _ _)) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
      have hx := (seriesOperatorOfMatrix_mem c hc0 hTh hR (hFv F hF)).1 i
      have hy := T.mul_mem ((hOE F hF).1 0) (hv i)
      have hz := T.mul_mem (hF 0) (hOv.1 i)
      refine (gauss_sub3 hr hx hy hz).trans ?_
      rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), hgF]
      refine max_le_max ?_ (max_le_max ?_ ?_)
      · refine (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans ((seriesOperatorOfMatrix_mem c hc0 hTh hR (hFv F hF)).2.trans ?_)
        refine (mul_le_mul_of_nonneg_left (vectorGaussNorm_mul_left_le hr (hF 0) hv) (matrixSupNorm_nonneg _)).trans
          (le_of_eq ?_)
        ring
      · rw [gaussNorm_equalRadius_mul hr ((hOE F hF).1 0) (hv i)]
        have h1 := (polyradiusGaussNorm_le_vectorGaussNorm₂ _ 0).trans (hOE F hF).2
        rw [hgF] at h1
        calc _ ≤ (matrixSupNorm E * polyradiusGaussNorm (fun _ : Fin h => ‖c‖) (F 0)) * vectorGaussNorm ‖c‖ v :=
              mul_le_mul h1 (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)
                (mul_nonneg (matrixSupNorm_nonneg _) (polyradiusGaussNorm_nonneg _ _))
          _ = _ := by ring
      · rw [gaussNorm_equalRadius_mul hr (hF 0) (hOv.1 i)]
        calc _ ≤ polyradiusGaussNorm (fun _ : Fin h => ‖c‖) (F 0) * (matrixSupNorm Th * vectorGaussNorm ‖c‖ v) :=
              mul_le_mul_of_nonneg_left ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans hOv.2) (polyradiusGaussNorm_nonneg _ _)
          _ = _ := by ring
  funext i
  have := congrFun hΨ0 i
  simp only [hΨ, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end Op

theorem sequenceToTateSeries_fin_one {c : ℂ_[p]} (f : Fin 1 × (Fin h →₀ ℕ) → ℂ_[p]) :
    (fun _ : Fin 1 => sequenceToTateSeries c f 0) = sequenceToTateSeries c f :=
  funext fun i => by rw [Subsingleton.elim i 0]

end

variable (p : ℕ) [Fact p.Prime]

theorem senOperator_leibniz : senOperatorLeibniz p := by
  intro hp2 h R H a U _hMod k Θ hΘ dΘ Th hTh dTh f u w hf hu _hw hdw
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    funext i
    exact i.elim0
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hn : ‖sharpRootEpsilonSubOne p hp2 k‖ = torsionPointRadius p k := sharpRootEpsilonSubOne_norm p hp3 k
  have hc0 : 0 < ‖sharpRootEpsilonSubOne p hp2 k‖ := by
    rw [hn]
    unfold torsionPointRadius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hc1 : ‖sharpRootEpsilonSubOne p hp2 k‖ < 1 := by
    rw [hn]; exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.rho_lt_one (p := p) k
  have hc : sharpRootEpsilonSubOne p hp2 k ≠ 0 := norm_pos_iff.1 hc0
  have dTh' : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U (sharpRootEpsilonSubOne p hp2 k)) Th := dTh
  have dΘ' : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) (sharpRootEpsilonSubOne p hp2 k)) Θ := dΘ
  have key := seriesOperatorOfMatrix_leibniz a H hR hc0 hc1 hTh hΘ dTh' dΘ' (sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0)
    (sequenceToTateSeries_mem _ hc hf 0) (sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) u) (sequenceToTateSeries_mem _ hc hu)
  have e1 : seriesOperatorOfMatrix (sharpRootEpsilonSubOne p hp2 k) Th (sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) w) =
      sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Th w) := by
    unfold seriesOperatorOfMatrix; rw [scaledCoeffFamily_sequenceToTateSeries _ hc]
  have e2 : seriesOperatorOfMatrix (sharpRootEpsilonSubOne p hp2 k) Th (sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) u) =
      sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Th u) := by
    unfold seriesOperatorOfMatrix; rw [scaledCoeffFamily_sequenceToTateSeries _ hc]
  have e3 : operatorOnSeries (sharpRootEpsilonSubOne p hp2 k) Θ (sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0) =
      sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Θ f) 0 := by
    show sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) (infiniteMatrixMulVec p Θ (scaledCoeffFamily (sharpRootEpsilonSubOne p hp2 k)
      (fun _ => sequenceToTateSeries (sharpRootEpsilonSubOne p hp2 k) f 0))) 0 = _
    rw [sequenceToTateSeries_fin_one, scaledCoeffFamily_sequenceToTateSeries _ hc]
  rw [← hdw, e1, e2, e3] at key
  exact key

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
