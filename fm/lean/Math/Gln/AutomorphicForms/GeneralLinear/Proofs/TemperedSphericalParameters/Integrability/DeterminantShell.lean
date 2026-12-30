import Gln.AutomorphicForms.GeneralLinear.TemperedSphericalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.RealPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_int
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.HarishChandraFunction_xi GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem scalar_mul_val_apply₃ {R : Type} [CommRing R] (z : Rˣ) (y : GL (Fin n) R) (a b : Fin n) : (blockScalarDiagonal n z * y).val a b = z.val * y.val a b := by
  rw [Units.val_mul]
  show (Matrix.diagonal (fun a : Fin n => if a.val < n then z.val else 1) * y.val) a b = _
  rw [Matrix.diagonal_mul, if_pos a.2]

theorem det_scalar_mul₂ {R : Type} [CommRing R] (z : Rˣ) (y : GL (Fin n) R) : (blockScalarDiagonal n z * y).val.det = z.val ^ n * y.val.det := by
  rw [Units.val_mul, det_mul]
  congr 1
  show (Matrix.diagonal (fun a : Fin n => if a.val < n then z.val else 1)).det = _
  rw [Matrix.det_diagonal]
  simp

theorem scalar_eq_diagonal_const₃ {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R) = dg fun _ => z := by
  apply Units.ext
  show Matrix.diagonal (fun a : Fin n => if a.val < n then z.val else 1) = Matrix.diagonal _
  simp

theorem root (𝕜 : Type) [RCLike 𝕜] (m : ℕ) : ∃ ζ : 𝕜 → 𝕜, Measurable ζ ∧ ∀ t, (dd 𝕜 = 1 → 0 < RCLike.re t) → ζ t ^ (m + 1) = t := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · have hd : dd 𝕜 = 1 := by
      rw [dd, (RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq, Module.finrank_self]
    refine ⟨fun t => ((RCLike.re t ^ (((m + 1 : ℕ) : ℝ))⁻¹ : ℝ) : 𝕜), RCLike.continuous_ofReal.measurable.comp (RCLike.continuous_re.measurable.pow_const _), fun t ht => ?_⟩
    rw [← RCLike.ofReal_pow, Real.rpow_inv_natCast_pow (ht hd).le m.succ_ne_zero]
    exact (RCLike.realRingEquiv h).left_inv t
  · let E := RCLike.complexRingEquiv h
    have c1 : Continuous E := (RCLike.complexLinearIsometryEquiv h).continuous
    have c2 : Continuous E.symm := (RCLike.complexLinearIsometryEquiv h).symm.continuous
    refine ⟨fun t => E.symm (E t ^ (((m + 1 : ℕ) : ℂ))⁻¹), c2.measurable.comp (c1.measurable.pow_const _), fun t _ => ?_⟩
    rw [← map_pow, Complex.cpow_nat_inv_pow _ m.succ_ne_zero, E.symm_apply_apply]

def DeterminantShell (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Set (GL (Fin n) 𝕜) := {x | (1 ≤ ‖x.val.det‖ ∧ ‖x.val.det‖ < 2 ^ n) ∧ (dd 𝕜 = 1 → 0 < RCLike.re x.val.det)}

theorem continuous_det_val₂ : Continuous fun x : GL (Fin n) 𝕜 => x.val.det := Units.continuous_val.matrix_det

theorem pos_open : IsOpen {x : GL (Fin n) 𝕜 | dd 𝕜 = 1 → 0 < RCLike.re x.val.det} := by
  by_cases h : dd 𝕜 = 1
  · simpa [h] using isOpen_lt continuous_const (RCLike.continuous_re.comp continuous_det_val₂)
  · simp [h]

theorem sh_meas : MeasurableSet (DeterminantShell 𝕜 n) :=
  ((isClosed_le continuous_const continuous_det_val₂.norm).measurableSet.inter (isOpen_lt continuous_det_val₂.norm continuous_const).measurableSet).inter pos_open.measurableSet

theorem sh_ne (m : ℕ) (ν : Measure (GL (Fin (m + 1)) 𝕜)) [ν.IsHaarMeasure] : ν (DeterminantShell 𝕜 (m + 1)) ≠ 0 := by
  have hU : IsOpen ({x : GL (Fin (m + 1)) 𝕜 | 1 < ‖x.val.det‖ ∧ ‖x.val.det‖ < 2 ^ (m + 1)} ∩ {x | dd 𝕜 = 1 → 0 < RCLike.re x.val.det}) :=
    ((isOpen_lt continuous_const continuous_det_val₂.norm).inter (isOpen_lt continuous_det_val₂.norm continuous_const)).inter pos_open
  refine fun h => hU.measure_ne_zero ν ⟨blockScalarDiagonal (m + 1) (Units.mk0 ((3 / 2 : ℝ) : 𝕜) (by simp)) * 1, ?_⟩ (measure_mono_null (fun x hx => show x ∈ DeterminantShell 𝕜 (m + 1) from ⟨⟨hx.1.1.le, hx.1.2⟩, hx.2⟩) h)
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, det_scalar_mul₂]
  simp only [Units.val_one, det_one, mul_one, Units.val_mk0, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.norm_ofReal]
  rw [abs_of_pos (by positivity)]
  exact ⟨⟨one_lt_pow₀ (by norm_num) m.succ_ne_zero, pow_lt_pow_left₀ (by norm_num) (by norm_num) m.succ_ne_zero⟩, fun _ => by positivity⟩

theorem tr (m : ℕ) (ν : Measure (GL (Fin (m + 1)) 𝕜)) [ν.IsHaarMeasure] : ∃ μ : Measure (SL (m + 1) 𝕜), μ.IsHaarMeasure ∧
    ∀ F : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞, Measurable F → (∀ z x, F (blockScalarDiagonal (m + 1) z * x) = F x) → ∫⁻ x in DeterminantShell 𝕜 (m + 1), F x ∂ν = ∫⁻ h, F h.1 ∂μ := by
  obtain ⟨ζ, hζ, hr⟩ := root 𝕜 m
  have : BorelSpace (SL (m + 1) 𝕜) := ⟨rfl⟩
  have hemb : Topology.IsClosedEmbedding (Subtype.val : SL (m + 1) 𝕜 → GL (Fin (m + 1)) 𝕜) := SpecialLinearClosed.sl_closed.isClosedEmbedding_subtypeVal
  have hne : ∀ x ∈ DeterminantShell 𝕜 (m + 1), ζ x.val.det ≠ 0 := fun x hx h => by
    have := hr _ hx.2
    rw [h, zero_pow m.succ_ne_zero] at this
    exact det_ne x this.symm
  let π : GL (Fin (m + 1)) 𝕜 → SL (m + 1) 𝕜 := fun x => if hx : x ∈ DeterminantShell 𝕜 (m + 1) then ⟨blockScalarDiagonal (m + 1) (Units.mk0 _ (hne x hx))⁻¹ * x, by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show Matrix.det _ = 1
    rw [det_scalar_mul₂, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, hr _ hx.2, inv_mul_cancel₀ (det_ne x)]⟩ else 1
  have hp : ∀ x (hx : x ∈ DeterminantShell 𝕜 (m + 1)), (π x).1 = blockScalarDiagonal (m + 1) (Units.mk0 _ (hne x hx))⁻¹ * x := fun x hx => by simp only [π, dif_pos hx]
  have hπ : Measurable π := by
    rw [← hemb.measurableEmbedding.measurable_comp_iff, ← me.measurable_comp_iff]
    refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
    have : (fun x => (e ∘ Subtype.val ∘ π) x a b) = (DeterminantShell 𝕜 (m + 1)).piecewise (fun x => (ζ x.val.det)⁻¹ * x.val a b) fun _ => (1 : Matrix _ _ 𝕜) a b := by
      funext x
      by_cases hx : x ∈ DeterminantShell 𝕜 (m + 1)
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
        show (π x).1.val a b = _
        rw [hp x hx, scalar_mul_val_apply₃, Units.val_inv_eq_inv_val, Units.val_mk0]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        show (π x).1.val a b = _
        simp only [π, dif_neg hx]; rfl
    rw [this]
    exact Measurable.piecewise sh_meas ((hζ.comp continuous_det_val₂.measurable).inv.mul (Units.continuous_val.matrix_elem a b).measurable) measurable_const
  have hs : ∀ (h : SL (m + 1) 𝕜) x, (h.1 * x).val.det = x.val.det := fun h x => by
    have h1 : h.1.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.1 h.2)
    rw [Units.val_mul, det_mul, h1, one_mul]
  have hl : ∀ (h : SL (m + 1) 𝕜), ∀ x ∈ DeterminantShell 𝕜 (m + 1), π (h.1 * x) = h * π x := fun h x hx => by
    have hx' : h.1 * x ∈ DeterminantShell 𝕜 (m + 1) := by simpa only [DeterminantShell, Set.mem_setOf_eq, hs] using hx
    apply Subtype.ext
    rw [Subgroup.coe_mul, hp _ hx, hp _ hx', ← mul_assoc, ← mul_assoc, scalar_eq_diagonal_const₃, scalar_eq_diagonal_const₃, mul_diagonal_const_comm]
    simp only [hs]
  set μ := (ν.restrict (DeterminantShell 𝕜 (m + 1))).map π with hμ
  have i1 : μ.IsMulLeftInvariant := by
    refine (forall_measure_preimage_mul_iff μ).1 fun h A hA => ?_
    rw [hμ, Measure.map_apply hπ hA, Measure.map_apply hπ (measurable_const_mul h hA), Measure.restrict_apply (hπ hA),
      Measure.restrict_apply (hπ (measurable_const_mul h hA)), ← measure_preimage_mul ν h.1 (π ⁻¹' A ∩ _)]
    congr 1
    ext x
    have e1 : h.1 * x ∈ DeterminantShell 𝕜 (m + 1) ↔ x ∈ DeterminantShell 𝕜 (m + 1) := by simp only [DeterminantShell, Set.mem_setOf_eq, hs]
    simp only [Set.mem_inter_iff, Set.mem_preimage, e1]
    exact and_congr_left fun hx => by rw [hl h x hx]
  have i2 : IsFiniteMeasureOnCompacts μ := ⟨fun C hC => by
    obtain ⟨r, -, hr'⟩ := exists_entryBound_of_isCompact _ (hC.image hemb.continuous)
    rw [hμ, Measure.map_apply hπ hC.measurableSet, Measure.restrict_apply (hπ hC.measurableSet)]
    refine (measure_mono fun x hx => ?_).trans_lt (isCompact_setOf_entryBound (((m + 1 : ℕ) : ℝ) * 2 * r)).measure_lt_top
    have e1 : x = dg (fun _ => Units.mk0 _ (hne x hx.2)) * (π x).1 := by
      rw [hp x hx.2, scalar_eq_diagonal_const₃, ← mul_assoc]
      apply Units.ext
      simp [dg, hne x hx.2]
    have e2 : ‖ζ x.val.det‖ ^ (m + 1) = ‖x.val.det‖ := by rw [← norm_pow, hr _ hx.2.2]
    have e3 : 1 ≤ ‖ζ x.val.det‖ := (one_le_pow_iff_of_nonneg (norm_nonneg _) m.succ_ne_zero).1 (e2 ▸ hx.2.1.1)
    have e4 : ‖ζ x.val.det‖ < 2 := lt_of_pow_lt_pow_left₀ (m + 1) zero_le_two (e2 ▸ hx.2.1.2)
    rw [Set.mem_setOf_eq, e1]
    exact entryBound_mul₅ (entryBound_diagonal _ fun _ => ⟨e4.le, (inv_le_one_of_one_le₀ e3).trans one_le_two⟩) (hr' _ ⟨_, hx.1, rfl⟩)⟩
  have i3 : μ.IsOpenPosMeasure := by
    by_contra hc
    refine sh_ne m ν ?_
    have : μ (⋃ r : ℕ, Subtype.val ⁻¹' {x | HasEntriesBoundedBy r x}) = 0 := measure_iUnion_null fun r => by
      by_contra h
      exact hc (isOpenPosMeasure_of_mulLeftInvariant_of_compact _ (hemb.isCompact_preimage (isCompact_setOf_entryBound _)) h)
    rwa [Set.eq_univ_of_forall (s := ⋃ r : ℕ, _) fun h => ?_, hμ, Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ] at this
    obtain ⟨C, hC⟩ := BruhatCellMinorBound.exists_bn h.1
    exact Set.mem_iUnion.2 ⟨⌈C⌉₊, fun a b => ⟨(hC a b).1.trans (Nat.le_ceil C), (hC a b).2.trans (Nat.le_ceil C)⟩⟩
  refine ⟨μ, {}, fun F hF hz => ?_⟩
  rw [hμ, lintegral_map (f := fun h : SL (m + 1) 𝕜 => F h.1) (hF.comp hemb.continuous.measurable) hπ]
  exact setLIntegral_congr_fun sh_meas fun x hx => by simp only [hp x hx, hz]

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_int
