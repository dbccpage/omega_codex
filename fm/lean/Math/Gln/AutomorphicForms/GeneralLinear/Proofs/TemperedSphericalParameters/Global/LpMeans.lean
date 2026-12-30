import Gln.AutomorphicForms.GeneralLinear.TemperedSphericalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Archimedean.UnitaryWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IdeleNorms.SpecialLinearClosed
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ConjugateClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.SphericalVectors

theorem rinv {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [SecondCountableTopology Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (μ : Measure Γ) [μ.IsHaarMeasure] (K : Set Γ) (hK : IsCompact K) (h1 : 1 ∈ K) (s : Γ) (hs : ∀ x, x * s ∈ K ↔ x ∈ K) : μ.map (· * s) = μ := by
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : Γ)
  have e := Measure.isMulLeftInvariant_eq_smul (μ.map (· * s)) μ
  have cK := hC.mul hK
  have e2 : μ.map (· * s) (C * K) = μ (C * K) := by
    rw [Measure.map_apply (measurable_mul_const s) cK.measurableSet]
    congr 1
    ext x
    constructor
    · rintro ⟨c, hc, y, hy, h⟩
      exact ⟨c, hc, y * s⁻¹, (hs _).1 (by simpa using hy), by simp only [← mul_assoc]; rw [show c * y = x * s from h]; simp⟩
    · rintro ⟨c, hc, y, hy, rfl⟩
      exact ⟨c, hc, y * s, (hs _).2 hy, by simp only [mul_assoc]⟩
  have p : μ (C * K) ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (s := C * K) (mem_of_superset hC1 fun x hx => ⟨x, hx, 1, h1, mul_one x⟩)).ne'
  rw [e, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e2
  have : (Measure.haarScalarFactor (μ.map (· * s)) μ : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj p cK.measure_lt_top.ne).1 (by rw [e2, one_mul])
  rw [e, ENNReal.coe_eq_one.1 this, one_smul]

theorem memLp_integral_minkowski {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Y) [SFinite μ] (Φ : Y → X → ℂ) (hΦ : Measurable (Function.uncurry Φ))
    (p : ℝ) (hp : 1 ≤ p) (N : ℝ≥0∞) (hN : N ≠ ⊤) (h : ∀ᵐ x ∂π, ∫⁻ y, ‖Φ y x‖ₑ ^ p ∂μ ≤ N) : MemLp (fun y => ∫ x, Φ y x ∂π) (ENNReal.ofReal p) μ := by
  have p0 : 0 < p := by linarith
  have q0 : ENNReal.ofReal p ≠ 0 := by simpa using p0
  rw [memLp_iff]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top (hΦ.stronglyMeasurable.integral_prod_right).aestronglyMeasurable, ENNReal.toReal_ofReal p0.le]
  have k : ∀ y, ‖∫ x, Φ y x ∂π‖ₑ ^ p ≤ ∫⁻ x, ‖Φ y x‖ₑ ^ p ∂π := fun y => by
    have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := π) (f := Φ y) (p := 1) (q := ENNReal.ofReal p) (by simpa using hp)
    rw [eLpNorm_one_eq_lintegral_enorm (f := Φ y) (hΦ.comp measurable_prodMk_left).aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_enorm_toReal (f := Φ y) q0 ENNReal.ofReal_ne_top (hΦ.comp measurable_prodMk_left).aestronglyMeasurable, ENNReal.toReal_ofReal p0.le] at h1
    refine (ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans h1) p0.le).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ p0.ne', ENNReal.rpow_one]
  refine (lintegral_mono k).trans_lt ?_
  rw [lintegral_lintegral_swap (hΦ.enorm.pow_const p).aemeasurable]
  refine (lintegral_mono_ae h).trans_lt ?_
  simpa using hN.lt_top

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem root (h : dd 𝕜 ≠ 1) (hn : 0 < n) (x : 𝕜) : ∃ z : 𝕜, z ^ n = x := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h0
  · exact absurd ((RCLike.realLinearIsometryEquiv h0).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)) h
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (RCLike.complexRingEquiv h0 x) hn
    exact ⟨(RCLike.complexRingEquiv h0).symm z, by rw [← map_pow, hz, RingEquiv.symm_apply_apply]⟩

theorem lpMeans_scalar_val {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • 1 := by
  ext a b
  simp [blockScalarDiagonal, Matrix.diagonal, Matrix.one_apply]

theorem mul_scalar_comm₃ {R : Type} [CommRing R] (z : Rˣ) (x : GL (Fin n) R) : x * blockScalarDiagonal n z = blockScalarDiagonal n z * x := by
  ext1
  simp [lpMeans_scalar_val]

theorem scalar_mul_scalar₂ {R : Type} [CommRing R] (z w : Rˣ) : (blockScalarDiagonal n (z * w) : GL (Fin n) R) = blockScalarDiagonal n z * blockScalarDiagonal n w := by
  ext1
  simp [lpMeans_scalar_val, smul_smul, mul_comm]

theorem scalar_one_eq_one {R : Type} [CommRing R] : (blockScalarDiagonal n 1 : GL (Fin n) R) = 1 := by
  ext1
  simp [lpMeans_scalar_val]

abbrev SL (n : ℕ) (K : Type) [Field K] := (GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker

theorem spl (hn : 0 < n) {o : GL (Fin n) 𝕜} (ho : IsUnitaryGL o) (hd : dd 𝕜 = 1 → o.val.det = 1) : ∃ (z : 𝕜ˣ) (s : SL n 𝕜), IsUnitaryGL s.1 ∧ o = blockScalarDiagonal n z * s.1 := by
  by_cases h : dd 𝕜 = 1
  · exact ⟨1, ⟨o, Units.ext (hd h)⟩, ho, by rw [scalar_one_eq_one, one_mul]⟩
  obtain ⟨z, hz⟩ := root h hn o.val.det
  have n1 : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [norm_pow, UnitaryGroupWeight.det_norm ho] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
  have z0 : z ≠ 0 := by rintro rfl; simp at n1
  refine ⟨Units.mk0 z z0, ⟨blockScalarDiagonal n (Units.mk0 z z0)⁻¹ * o, Units.ext ?_⟩, ?_, by rw [← mul_assoc, ← scalar_mul_scalar₂, mul_inv_cancel, scalar_one_eq_one, one_mul]⟩
  · show (blockScalarDiagonal n (Units.mk0 z z0)⁻¹ * o).val.det = 1
    simp [lpMeans_scalar_val, ← hz, z0]
  · have : z⁻¹ * conj z⁻¹ = 1 := by rw [RCLike.mul_conj, norm_inv, n1]; simp
    have ho' : o.val * o.val.conjTranspose = 1 := ho
    show (blockScalarDiagonal n (Units.mk0 z z0)⁻¹ * o).val * (blockScalarDiagonal n (Units.mk0 z z0)⁻¹ * o).val.conjTranspose = 1
    simp only [Units.val_mul, lpMeans_scalar_val, Matrix.smul_mul, Matrix.one_mul, conjTranspose_smul, Matrix.mul_smul, smul_smul, ho', Units.val_inv_eq_inv_val, Units.val_mk0, RCLike.star_def]
    rw [mul_comm, this, one_smul]

def LpS (c : GL (Fin n) 𝕜 → ℂ) : Prop := ∀ μ : Measure (SL n 𝕜), μ.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp (fun h => c h.1) (ENNReal.ofReal p) μ

theorem lp_conj {c : GL (Fin n) 𝕜 → ℂ} (h : LpS c) (y : GL (Fin n) 𝕜) : LpS fun x => c (y⁻¹ * x * y) := by
  intro μ hμ p hp
  have : BorelSpace (SL n 𝕜) := ⟨rfl⟩
  let e : SL n 𝕜 ≃* SL n 𝕜 := MulAut.conjNormal y⁻¹
  have ev : ∀ x, (e x).1 = y⁻¹ * x.1 * y := fun x => by simp [e]
  have ec : Continuous e := continuous_induced_rng.2 (by
    simp only [Function.comp_def, ev]; fun_prop)
  have ec' : Continuous e.symm := continuous_induced_rng.2 (by
    have : ∀ x, (e.symm x).1 = y * x.1 * y⁻¹ := fun x => by
      have := ev (e.symm x)
      rw [MulEquiv.apply_symm_apply] at this
      rw [this]; group
    simp only [Function.comp_def, this]; fun_prop)
  have := (h _ (e.isHaarMeasure_map μ ec ec') p hp).comp_of_map ec.aemeasurable
  simpa only [Function.comp_def, ev] using this

theorem lp_mean (k2 : JacquetFunctionals.St_k2) (bk : SphericalVectors.CompactWeightProperties) (hn : 0 < n) {c : GL (Fin n) 𝕜 → ℂ} (hc : Continuous c) (hz : ∀ z x, ‖c (blockScalarDiagonal n z * x)‖ = ‖c x‖) (h : LpS c) {ν : Measure (GL (Fin n) 𝕜)} (hν : NuK ν) :
    LpS fun x => ∫ w : GL (Fin n) 𝕜 × GL (Fin n) 𝕜, bK w.1 * conj (bK w.2) * c (w.2⁻¹ * x * w.1) ∂ν.prod ν := by
  intro μ hμ p hp
  have : BorelSpace (SL n 𝕜) := ⟨rfl⟩
  have := hν.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  have : SecondCountableTopology (GL (Fin n) 𝕜) := sc_units _
  have hemb : Topology.IsClosedEmbedding (Subtype.val : SL n 𝕜 → GL (Fin n) 𝕜) := SpecialLinearClosed.sl_closed.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace (SL n 𝕜) := hemb.locallyCompactSpace
  have : SecondCountableTopology (SL n 𝕜) := hemb.isEmbedding.secondCountableTopology
  have := hμ
  have : SigmaFinite μ := inferInstance
  obtain ⟨b1, b2, -⟩ := bk 𝕜 n ν hν
  obtain ⟨K1, K2, -⟩ := k2 𝕜 n
  have p0 : 0 < p := by linarith
  have q0 : ENNReal.ofReal p ≠ 0 := by simpa using p0
  have hN := memLp_iff.1 (h μ hμ p hp)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top (f := fun h : SL n 𝕜 => c h) (hc.comp continuous_subtype_val).aestronglyMeasurable, ENNReal.toReal_ofReal p0.le] at hN
  refine memLp_integral_minkowski _ μ _ (Continuous.measurable ?_) p (by linarith) (4 ^ p * _) (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg p0.le (by simp)) hN.ne) ?_
  · exact ((b1.comp continuous_snd.fst).mul (continuous_conj.comp (b1.comp continuous_snd.snd))).mul (hc.comp (by fun_prop))
  have a1 : ∀ᵐ w ∂ν.prod ν, IsUnitaryGL w.1 := Measure.quasiMeasurePreserving_fst.ae hν.2.1
  have a2 : ∀ᵐ w ∂ν.prod ν, IsUnitaryGL w.2 := Measure.quasiMeasurePreserving_snd.ae hν.2.1
  filter_upwards [a1, a2] with w h1 h2
  by_cases e1 : bK w.1 = 0
  · simp [e1, p0]
  by_cases e2 : bK w.2 = 0
  · simp [e2, p0]
  obtain ⟨z, s, hs, e⟩ := spl hn h1 ((b2 _ h1).2 e1)
  obtain ⟨z', s', hs', e'⟩ := spl hn h2 ((b2 _ h2).2 e2)
  have r := rinv μ {x : SL n 𝕜 | IsUnitaryGL x.1} (hemb.isCompact_preimage K1) (by simp [IsUnitaryGL]) s fun x =>
    ⟨fun hx => by simpa using (K2 _ _ hx (K2 _ _ hs hs).2.1).2.2, fun hx => (K2 _ _ hx hs).2.2⟩
  let F : SL n 𝕜 → ℝ≥0∞ := fun h => ‖c h.1‖ₑ ^ p
  have mF : Measurable F := (hc.comp continuous_subtype_val).measurable.enorm.pow_const p
  have : ∫⁻ y, F (s'⁻¹ * (y * s)) ∂μ = ∫⁻ y, F y ∂μ := by
    rw [← lintegral_map (f := fun y => F (s'⁻¹ * y)) (mF.comp (measurable_const_mul _)) (measurable_mul_const s), r, lintegral_mul_left_eq_self]
  rw [← this, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg p0.le (by simp))]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ p0.le]
  refine ENNReal.rpow_le_rpow ?_ p0.le
  have : ‖c (w.2⁻¹ * y.1 * w.1)‖ = ‖c (s'⁻¹ * (y * s)).1‖ := by
    rw [← hz z', ← hz z (s'⁻¹ * (y * s)).1, e, e']
    congr 2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev]
    calc _ = (blockScalarDiagonal n z' * s'.1⁻¹) * (blockScalarDiagonal n z')⁻¹ * y.1 * blockScalarDiagonal n z * s.1 := by group
      _ = (s'.1⁻¹ * y.1) * blockScalarDiagonal n z * s.1 := by rw [← mul_scalar_comm₃ z']; group
      _ = _ := by rw [mul_scalar_comm₃ z]; group
  rw [← ofReal_norm, ← ofReal_norm, ← this, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num), norm_mul, norm_mul, RCLike.norm_conj]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [(b2 _ h1).1, (b2 _ h2).1, norm_nonneg (bK w.1), norm_nonneg (bK w.2)]

end GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
