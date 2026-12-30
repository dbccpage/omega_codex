import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem tendsto_slope_cyclotomic_zpow (w : ℤ) : Tendsto (fun σ : padicInertiaSubgroup p => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
    ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w - 1) - (w : ℂ_[p])‖) (𝓝[{σ | inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_zpow (𝕜 := ℂ_[p]) w 1 (Or.inl one_ne_zero))
  have h2 : Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) (𝓝[{σ | inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun σ hσ => AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ⟩
  have h3 := tendsto_iff_norm_sub_tendsto_zero.1 (h1.comp h2)
  refine h3.congr fun σ => ?_
  simp [slope_def_field, div_eq_inv_mul]

theorem eig_diff (Y : padicInertiaSubgroup p → padicComplexPowerSeries p h → padicComplexPowerSeries p h) {r : ℝ} (hr : 0 < r) {H K : Subgroup (padicInertiaSubgroup p)}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (hK : IsOpen (K : Set (padicInertiaSubgroup p))) (hKH : K ≤ H)
    {v : Fin R → padicComplexPowerSeries p h} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) (w : ℤ)
    (hσ : ∀ σ ∈ K, cocycleTwistedAction Y U σ v = fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) * v i) :
    hasSenDerivative Y r H U v fun i => C (w : ℂ_[p]) * v i := by
  refine ⟨hv, fun i => mul_mem (C_mem_tateAlgebraEqualRadius₄ _) (hv i), K, hK, hKH, fun σ hσK h1 => ?_, ?_⟩
  · rw [hσ σ hσK, h1, map_one, one_zpow, map_one]
    simp only [one_mul]
  · have h0 := ((tendsto_slope_cyclotomic_zpow (p := p) w).mono_left
      (nhdsWithin_mono _ (fun σ (hs : σ ∈ {σ | σ ∈ K ∧ inertiaCyclotomicCharVal p σ ≠ 1}) => hs.2))).mul_const (vectorGaussNorm r v)
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with σ hs
    refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (norm_nonneg _) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
    rw [hσ σ hs.1]
    have e : ∀ a b c : ℂ_[p], C a * (C b * v i - v i) - C c * v i = C (a * (b - 1) - c) * v i := fun a b c => by
      simp only [map_sub, map_mul, map_one]; ring
    simp only [e]
    rw [gaussNorm_equalRadius_mul hr (C_mem_tateAlgebraEqualRadius₄ _) (hv i), gaussNorm_equalRadius_C]
    exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ v i) (norm_nonneg _)

variable {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}

theorem wt_vec {w : ℤ} {c : Fin h → ℂ_[p]} {σ : padicInertiaSubgroup p}
    (hc : ∀ a, form c (acZ p act σ a) = chi p (σ : padicAbsGaloisGroup p) ^ w * (σ : padicAbsGaloisGroup p) • form c a) (i : Fin h) :
    (latticeMapMatrix (openActionMatrixEntry p act σ)).mulVec c i = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w * (σ : padicAbsGaloisGroup p) • c i := by
  have e : ∀ d : Fin h → ℂ_[p], form d (Pi.single i 1) = d i := fun d => by
    simp [form_eq_sum_mul, Pi.single_apply, apply_ite]
  have e2 : acZ p act σ (Pi.single i 1) = ∑ j, (Pi.single i 1 : Fin h → ℤ_[p]) j • openActionMatrixEntry p act σ j := by
    funext j
    simp only [acZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have := hc (Pi.single i 1)
  rwa [e2, form_sum_eq_form_mulVec, e, e, chi_inertia_eq] at this

theorem exists_eigencoordinates (hL : Lat p act N) : ∃ (A : Matrix (Fin h) (Fin h) ℂ_[p]) (w : Fin h → ℤ)
    (K : Subgroup (padicInertiaSubgroup p)), IsUnit A.det ∧ IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ act.G ∧ ∀ k,
      (∀ σ ∈ K, semilinearSeriesAction₂ p act σ (matrixLogSeries₂ A k) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w k) * matrixLogSeries₂ A k) ∧
      LogarithmicVectorField p N (matrixLogSeries₂ A k) = C (w k : ℂ_[p]) * matrixLogSeries₂ A k := by
  obtain ⟨c, w, hc, hw⟩ := hL.2.2.2.1
  set M := (Matrix.of c).transpose with hMdef
  have hM : IsUnit M := by
    rw [hMdef, Matrix.isUnit_transpose]
    exact Matrix.linearIndependent_rows_iff_isUnit.1 hc
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hd
  have hdiag : ∀ (d : Fin h → ℂ_[p]) k, matrixLogSeries₂ (Matrix.diagonal d * M⁻¹) k = C (d k) * matrixLogSeries₂ M⁻¹ k := fun d k => by
    simp only [matrixLogSeries₂, Matrix.diagonal_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hw' := hw
  choose K hK hKG hKc using hw'
  refine ⟨M⁻¹, w, (⨅ k, K k) ⊓ act.G, Matrix.isUnit_nonsing_inv_det _ hd, ?_, inf_le_right, fun k => ⟨?_, ?_⟩⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite hK).inter act.G_open
  · intro σ hσ
    set f := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ with hf
    set D := Matrix.diagonal fun k => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w k with hD
    have hA : latticeMapMatrix (openActionMatrixEntry p act σ) * M = M.map f * D := by
      ext i l
      rw [hD, Matrix.mul_diagonal, mul_comm]
      exact wt_vec (hKc l σ (Subgroup.mem_iInf.1 hσ.1 l)) i
    have h1 : M⁻¹.map f * M.map f = 1 := by
      rw [← Matrix.map_mul, hNM, Matrix.map_one f (map_zero f) (map_one f)]
    have h2 : M⁻¹.map f * latticeMapMatrix (openActionMatrixEntry p act σ) = D * M⁻¹ :=
      calc _ = M⁻¹.map f * latticeMapMatrix (openActionMatrixEntry p act σ) * (M * M⁻¹) := by rw [hMN, Matrix.mul_one]
        _ = M⁻¹.map f * (latticeMapMatrix (openActionMatrixEntry p act σ) * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (M⁻¹.map f * M.map f) * D * M⁻¹ := by rw [hA]; simp only [Matrix.mul_assoc]
        _ = D * M⁻¹ := by rw [h1, Matrix.one_mul]
    rw [SenEquivariantTransport.actA_eq, ps_R_eq, pushforward_matrixLogSeries, h2]
    exact hdiag _ k
  · have hA : N * M = M * Matrix.diagonal fun k => (w k : ℂ_[p]) := by
      ext i l
      rw [Matrix.mul_diagonal, mul_comm]
      exact congrFun (hL.2.2.2.2 _ _ (hw l)) i
    have h2 : M⁻¹ * N = (Matrix.diagonal fun k => (w k : ℂ_[p])) * M⁻¹ :=
      calc _ = M⁻¹ * N * (M * M⁻¹) := by rw [hMN, Matrix.mul_one]
        _ = M⁻¹ * (N * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (M⁻¹ * M) * (Matrix.diagonal fun k => (w k : ℂ_[p])) * M⁻¹ := by
          rw [hA]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hNM, Matrix.one_mul]
    rw [eulerDerivation_Q, h2, hdiag]

theorem continuous_lattice_action (hL : Lat p act N) (a : padicRationalSpace p h) : Continuous fun σ : padicInertiaSubgroup p => act σ a := by
  have h1 : ContinuousOn (fun σ : padicInertiaSubgroup p => act σ a) act.G :=
    continuousOn_iff_continuous_restrict.2 (hL.2.2.1 a)
  have h2 : ContinuousOn (fun σ : padicInertiaSubgroup p => act σ a) (act.G : Set (padicInertiaSubgroup p))ᶜ :=
    (continuousOn_const (c := a)).congr fun σ hσ => by
      simp only [act.fn_not hσ]; rfl
  rw [← continuousOn_univ, ← Set.union_compl_self (act.G : Set (padicInertiaSubgroup p))]
  exact h1.union_of_isClosed h2 (act.G.isClosed_of_isOpen act.G_open) act.G_open.isClosed_compl

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sen
