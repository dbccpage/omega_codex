import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.UnipotentCoordinates
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G1
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
theorem invol_haar (μ : Measure H) [μ.IsHaarMeasure] (φ : H → H) (hφ : Measurable φ) (h2 : ∀ x, φ (φ x) = x)
    (hH : (μ.map φ).IsHaarMeasure) : μ.map φ = μ := by
  set c := haarScalarFactor (μ.map φ) μ with hc
  have e : μ.map φ = c • μ := isMulLeftInvariant_eq_smul _ _
  have e2 : μ = (c * c) • μ := by
    have : (μ.map φ).map φ = μ := by
      rw [Measure.map_map hφ hφ]
      have : φ ∘ φ = id := funext h2
      rw [this, Measure.map_id]
    conv_lhs => rw [← this, e]
    rw [Measure.map_smul (hf := hφ.aemeasurable), e, smul_smul]
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have p0 : μ K ≠ 0 := (measure_pos_of_mem_nhds μ hK1).ne'
  have p1 : μ K ≠ ∞ := hK.measure_lt_top.ne
  have e3 : ((c * c : ℝ≥0) : ℝ≥0∞) = 1 := by
    have := congrArg (fun m : Measure H => m K) e2
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at this
    have h := (ENNReal.mul_left_inj p0 p1 (a := 1) (b := ((c * c : ℝ≥0) : ℝ≥0∞))).1 (by rw [one_mul]; exact this)
    exact h.symm
  have e4 : c * c = 1 := by exact_mod_cast e3
  have e5 : c = 1 := (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 (by rw [sq, e4])
  rw [e, e5, one_smul]
end gen
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
instance vh0 : (volume : Measure 𝕜).IsAddHaarMeasure := instIsAddHaarMeasureVolume
instance vh1 {ι : Type} [Fintype ι] : (volume : Measure (ι → 𝕜)).IsAddHaarMeasure := by
  show (Measure.pi fun _ : ι => (volume : Measure 𝕜)).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure _
instance vh2 {ι ι' : Type} [Fintype ι] [Fintype ι'] : (volume : Measure (ι → ι' → 𝕜)).IsAddHaarMeasure := by
  show (Measure.pi fun _ : ι => (volume : Measure (ι' → 𝕜))).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure _
instance μG_haar : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
abbrev νL (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Measure (G 𝕜 n) := LocalHarmonicAnalysis.Lr.A.νG (volume : Measure (Fin n → Fin n → 𝕜))
theorem μG_eq : ∃ c : ℝ≥0, c ≠ 0 ∧ μG 𝕜 n = c • νL 𝕜 n :=
  ⟨haarScalarFactor (μG 𝕜 n) (νL 𝕜 n), (haarScalarFactor_pos_of_isHaarMeasure _ _).ne', isMulLeftInvariant_eq_smul _ _⟩
instance μG_right : (μG 𝕜 n).IsMulRightInvariant := by
  obtain ⟨c, -, e⟩ := μG_eq (𝕜 := 𝕜) (n := n)
  rw [e]; infer_instance
theorem lebesgue : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : (Fin n → Fin n → 𝕜) → ℝ≥0∞, Measurable f →
    ∫⁻ g, f g.val * ENNReal.ofReal (‖dt g‖ ^ (dk 𝕜 * n)) ∂μG 𝕜 n = c * ∫⁻ x, f x := by
  obtain ⟨c, c0, e⟩ := μG_eq (𝕜 := 𝕜) (n := n)
  refine ⟨c, by simpa using c0, ENNReal.coe_ne_top, fun f hf => ?_⟩
  rw [e, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1
  have m1 : Measurable fun g : G 𝕜 n => (LocalHarmonicAnalysis.Lr.A.mG g : ℝ≥0∞) * f (LocalHarmonicAnalysis.Lr.A.eG g) :=
    LocalHarmonicAnalysis.Lr.A.continuous_groupDensity.measurable.coe_nnreal_ennreal.mul (hf.comp LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG.continuous.measurable)
  have e1 : ∀ g : G 𝕜 n, f g.val * ENNReal.ofReal (‖dt g‖ ^ (dk 𝕜 * n)) = LocalHarmonicAnalysis.Lr.A.mG g * f (LocalHarmonicAnalysis.Lr.A.eG g) := fun g => by
    rw [mul_comm, ← ENNReal.ofReal_coe_nnreal]
    congr 2
  simp only [e1]
  exact LocalHarmonicAnalysis.Lr.A.lintegral_hme _ LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG (LocalHarmonicAnalysis.Lr.A.continuous_groupDensity.inv₀ (LocalHarmonicAnalysis.Lr.A.m_ne LocalHarmonicAnalysis.Lr.A.mG))
    (by rw [LocalHarmonicAnalysis.Lr.A.range_eG]; exact LocalHarmonicAnalysis.Lr.A.null_sub _ Function.injective_id) m1
    fun g => by rw [← mul_assoc, ← ENNReal.coe_mul, Pi.inv_apply, inv_mul_cancel₀ (LocalHarmonicAnalysis.Lr.A.m_ne _ _)]; simp
instance μG_inv : (μG 𝕜 n).IsInvInvariant := ⟨by
  have h := invol_haar (μG 𝕜 n) (fun x => x⁻¹) measurable_inv (fun x => inv_inv x) (by
    show ((μG 𝕜 n).inv).IsHaarMeasure
    exact {})
  exact h⟩
theorem tr_tr (g : G 𝕜 n) : tr (tr g) = g := Units.ext (by
  show ((tr g)⁻¹).valᵀ = g.val
  rfl)
theorem tr_mul (g h : G 𝕜 n) : tr (g * h) = tr g * tr h := Units.ext (by
  show ((g * h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])
theorem tr_cont : Continuous (tr : G 𝕜 n → G 𝕜 n) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
    (Units.continuous_val.comp (continuous_inv.comp (continuous_inv))).matrix_transpose.congr fun g => by
      simp [tr]⟩
def trE : G 𝕜 n ≃* G 𝕜 n where
  toFun := tr
  invFun := tr
  left_inv := tr_tr
  right_inv := tr_tr
  map_mul' := tr_mul
theorem map_tr : (μG 𝕜 n).map tr = μG 𝕜 n :=
  invol_haar _ _ tr_cont.measurable tr_tr (trE.isHaarMeasure_map (μG 𝕜 n) tr_cont tr_cont)
theorem sfin : SFinite (νS 𝕜 n) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  unfold νS
  infer_instance
end ArchimedeanWhittakerTheory.GodementSections.G1
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G1
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem toGL_of {M : Matrix (Fin n) (Fin n) 𝕜} {g : GL (Fin n) 𝕜} (h : g.val = M) : AutomorphicRepresentationsGL.toGL M = g :=
  Units.ext ((Classical.epsilon_spec (p := fun g' : GL (Fin n) 𝕜 => g'.val = M) ⟨g, h⟩).trans h.symm)
theorem unipotentChart_eq_unitriangular (y : AboveDiagonalIndex₃ n → 𝕜) : uN y = uG y := toGL_of (by
  ext a c
  rw [unitriangularOf_val, Matrix.add_apply, of_apply]
  by_cases h : a < c
  · simp [h, sU, Matrix.one_apply_ne h.ne]
  · by_cases e : a = c
    · subst e; simp [sU]
    · simp [h, e, sU, Matrix.one_apply_ne e])
def ExpDiagonalMatrix (t : Fin n → ℝ) : G 𝕜 n := ⟨diagonal fun i => ((Real.exp (t i) : ℝ) : 𝕜), diagonal fun i => ((Real.exp (-t i) : ℝ) : 𝕜),
  by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp,
  by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp⟩
theorem Dt_eq_diagonal_exp (t : Fin n → ℝ) : (ExpDiagonalMatrix t : G 𝕜 n).val = diagonal fun i => ((Real.exp (t i) : ℝ) : 𝕜) := rfl
theorem diagonal_eq_expDiagonal (t : Fin n → ℝ) : (dg t : G 𝕜 n) = ExpDiagonalMatrix t := toGL_of rfl
theorem Dt_add_eq_mul (s t : Fin n → ℝ) : (ExpDiagonalMatrix (s + t) : G 𝕜 n) = ExpDiagonalMatrix s * ExpDiagonalMatrix t := Units.ext (by
  rw [Units.val_mul, Dt_eq_diagonal_exp, Dt_eq_diagonal_exp, Dt_eq_diagonal_exp, diagonal_mul_diagonal]
  congr 1; ext i
  rw [← RCLike.ofReal_mul, ← Real.exp_add]; rfl)
theorem expDiagonal_zero₃ : (ExpDiagonalMatrix 0 : G 𝕜 n) = 1 := Units.ext (by
  rw [Dt_eq_diagonal_exp, Units.val_one, ← diagonal_one]
  congr 1; ext i; simp)
theorem Dt_neg_eq_inv (t : Fin n → ℝ) : (ExpDiagonalMatrix (-t) : G 𝕜 n) = (ExpDiagonalMatrix t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Dt_add_eq_mul, neg_add_cancel, expDiagonal_zero₃])
theorem continuous_Dt : Continuous (ExpDiagonalMatrix : (Fin n → ℝ) → G 𝕜 n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun a b => ?_
    show Continuous fun t : Fin n → ℝ => (diagonal fun i => ((Real.exp (t i) : ℝ) : 𝕜)) a b
    by_cases h : a = b
    · subst h; simp only [diagonal_apply_eq]
      exact RCLike.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply a))
    · simp only [diagonal_apply_ne _ h]; exact continuous_const
  · refine continuous_matrix fun a b => ?_
    show Continuous fun t : Fin n → ℝ => (diagonal fun i => ((Real.exp (-t i) : ℝ) : 𝕜)) a b
    by_cases h : a = b
    · subst h; simp only [diagonal_apply_eq]
      exact RCLike.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply a).neg)
    · simp only [diagonal_apply_ne _ h]; exact continuous_const
def cf (t : Fin n → ℝ) (p : AboveDiagonalIndex₃ n) : 𝕜 := ((Real.exp (t p.1.1 - t p.1.2) : ℝ) : 𝕜)
def DiagonalScalingMap (t : Fin n → ℝ) : (AboveDiagonalIndex₃ n → 𝕜) →ₗ[𝕜] (AboveDiagonalIndex₃ n → 𝕜) := toLin' (diagonal (cf t))
theorem Cn_apply_eq_cf_mul (t : Fin n → ℝ) (y : AboveDiagonalIndex₃ n → 𝕜) (p) : DiagonalScalingMap t y p = cf t p * y p := by
  rw [DiagonalScalingMap, toLin'_apply, mulVec_diagonal]
theorem expDiagonal_mul_unitriangular (t : Fin n → ℝ) (y : AboveDiagonalIndex₃ n → 𝕜) : ExpDiagonalMatrix t * uG y = uG (DiagonalScalingMap t y) * ExpDiagonalMatrix t := Units.ext (by
  rw [Units.val_mul, Units.val_mul, Dt_eq_diagonal_exp, unitriangularOf_val, unitriangularOf_val]
  ext a b
  rw [diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.add_apply]
  by_cases h : a < b
  · simp only [Matrix.one_apply_ne h.ne, zero_add, sU, h, dif_pos, Cn_apply_eq_cf_mul, cf]
    rw [mul_right_comm, ← RCLike.ofReal_mul, ← Real.exp_add, sub_add_cancel]
  · by_cases e : a = b
    · subst e; simp [sU]
    · simp [sU, h, Matrix.one_apply_ne e])
theorem unitriangular_zero₂ : (uG 0 : G 𝕜 n) = 1 := Units.ext (by rw [unitriangularOf_val]; ext a b; simp [sU])
theorem unitriangular_mul (y z : AboveDiagonalIndex₃ n → 𝕜) : uG y * uG z = uG (lT (uG y).val z + y) := by
  rw [mul_uG_eq_uG_lT_add_cU (unitriangularOf_unipotent y), cU_uG_eq_self]
def UnipotentTorusSubgroup (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Subgroup (G 𝕜 n) where
  carrier := {g | ∃ y t, g = uG y * ExpDiagonalMatrix t}
  one_mem' := ⟨0, 0, by rw [unitriangular_zero₂, expDiagonal_zero₃, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨y, t, rfl⟩ ⟨y', t', rfl⟩
    refine ⟨lT (uG y).val (DiagonalScalingMap t y') + y, t + t', ?_⟩
    rw [Dt_add_eq_mul, ← unitriangular_mul]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, expDiagonal_mul_unitriangular, mul_assoc]
  inv_mem' := by
    rintro _ ⟨y, t, rfl⟩
    refine ⟨DiagonalScalingMap (-t) (cU (uG y)⁻¹), -t, ?_⟩
    rw [← expDiagonal_mul_unitriangular, uG_cU_of_uniT (unitriangularOf_unipotent y).inv, Dt_neg_eq_inv, _root_.mul_inv_rev]
theorem unitriangular_mul_expDiagonal_apply (y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ) (a b) : (uG y * ExpDiagonalMatrix t : G 𝕜 n).val a b =
    (1 + sU y) a b * ((Real.exp (t b) : ℝ) : 𝕜) := by
  rw [Units.val_mul, unitriangularOf_val, Dt_eq_diagonal_exp, mul_diagonal]
theorem unitriangular_mul_expDiagonal_diag (y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ) (a) : (uG y * ExpDiagonalMatrix t : G 𝕜 n).val a a = ((Real.exp (t a) : ℝ) : 𝕜) := by
  rw [unitriangular_mul_expDiagonal_apply, Matrix.add_apply, St_sU y a a le_rfl]; simp
theorem mem_S {g : G 𝕜 n} : g ∈ UnipotentTorusSubgroup 𝕜 n ↔ g.val.BlockTriangular id ∧ ∀ a, g.val a a = ((‖g.val a a‖ : ℝ) : 𝕜) := by
  constructor
  · rintro ⟨y, t, rfl⟩
    refine ⟨fun a b (h : b < a) => ?_, fun a => ?_⟩
    · rw [unitriangular_mul_expDiagonal_apply, Matrix.add_apply, St_sU y a b h.le, Matrix.one_apply_ne h.ne']; simp
    · rw [unitriangular_mul_expDiagonal_diag, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  · rintro ⟨h1, h2⟩
    have d0 : ∀ a, g.val a a ≠ 0 := fun a => by
      have : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
      rw [Matrix.det_of_isUpperTriangular h1] at this
      exact Finset.prod_ne_zero_iff.1 this a (Finset.mem_univ a)
    have n0 : ∀ a, 0 < ‖g.val a a‖ := fun a => norm_pos_iff.2 (d0 a)
    set t : Fin n → ℝ := fun a => Real.log ‖g.val a a‖ with ht
    have hu : SymplecticTransfer.UniT (g * ExpDiagonalMatrix (-t)) := fun a b hb => by
      rw [Units.val_mul, Dt_eq_diagonal_exp, mul_diagonal]
      rcases hb.lt_or_eq with h | rfl
      · rw [h1 h, zero_mul, Matrix.one_apply_ne h.ne']
      · rw [Matrix.one_apply_eq]
        conv_lhs => rw [h2 b]
        rw [← RCLike.ofReal_mul, Pi.neg_apply, Real.exp_neg, ht]
        simp only [Real.exp_log (n0 b)]
        rw [mul_inv_cancel₀ (n0 b).ne']; simp
    refine ⟨cU (g * ExpDiagonalMatrix (-t)), t, ?_⟩
    rw [uG_cU_of_uniT hu, Dt_neg_eq_inv]; simp
theorem S_closed : IsClosed (UnipotentTorusSubgroup 𝕜 n : Set (G 𝕜 n)) := by
  have e : (UnipotentTorusSubgroup 𝕜 n : Set (G 𝕜 n)) = (⋂ (a : Fin n) (b : Fin n) (_ : b < a), {g | g.val a b = 0}) ∩
      ⋂ a : Fin n, {g | g.val a a = ((‖g.val a a‖ : ℝ) : 𝕜)} := by
    ext g
    simp only [SetLike.mem_coe, mem_S, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun a b e => h.1 e, h.2⟩, fun h => ⟨fun a b e => h.1 a b e, h.2⟩⟩
  have c (a b : Fin n) : Continuous fun g : G 𝕜 n => g.val a b := Units.continuous_val.matrix_elem a b
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (c a b) continuous_const) (isClosed_iInter fun a => isClosed_eq (c a a) ?_)
  exact RCLike.continuous_ofReal.comp (c a a).norm
instance : LocallyCompactSpace (UnipotentTorusSubgroup 𝕜 n) := S_closed.locallyCompactSpace
def lg (g : G 𝕜 n) (a : Fin n) : ℝ := Real.log ‖g.val a a‖
theorem lg_uG_mul_Dt (y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ) : lg (uG y * ExpDiagonalMatrix t : G 𝕜 n) = t := funext fun a => by
  rw [lg, unitriangular_mul_expDiagonal_diag, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), Real.log_exp]
def eS : (AboveDiagonalIndex₃ n → 𝕜) × (Fin n → ℝ) ≃ₜ UnipotentTorusSubgroup 𝕜 n where
  toFun p := ⟨uG p.1 * ExpDiagonalMatrix p.2, p.1, p.2, rfl⟩
  invFun s := (cU (s.1 * ExpDiagonalMatrix (-lg s.1)), lg s.1)
  left_inv p := by
    simp only [lg_uG_mul_Dt, Dt_neg_eq_inv, mul_inv_cancel_right, cU_uG_eq_self]
  right_inv s := by
    obtain ⟨_, y, t, rfl⟩ := s
    simp only [lg_uG_mul_Dt, Dt_neg_eq_inv, mul_inv_cancel_right, cU_uG_eq_self]
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_unitriangularOf.comp continuous_fst).mul (continuous_Dt.comp continuous_snd)) _
  continuous_invFun := by
    have l : Continuous fun s : UnipotentTorusSubgroup 𝕜 n => lg s.1 := continuous_pi fun a => by
      refine Continuous.log ((Units.continuous_val.matrix_elem a a).comp continuous_subtype_val).norm fun s => ?_
      obtain ⟨_, y, t, rfl⟩ := s
      show ‖(uG y * ExpDiagonalMatrix t : G 𝕜 n).val a a‖ ≠ 0
      rw [unitriangular_mul_expDiagonal_diag, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_pos _).ne'
    exact (continuous_aboveDiagonalEntries.comp (continuous_subtype_val.mul (continuous_Dt.comp l.neg))).prodMk l
end ArchimedeanWhittakerTheory.GodementSections.G1
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G1
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem rho_sum (t : Fin n → ℝ) : ∑ p : AboveDiagonalIndex₃ n, (t p.1.1 - t p.1.2) = 2 * ∑ i, (rhoB n i).re * t i := by
  have e (f : Fin n × Fin n → ℝ) : ∑ p : AboveDiagonalIndex₃ n, f p.1 = ∑ a, ∑ b, if a < b then f (a, b) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) f, Finset.sum_filter,
      Fintype.sum_prod_type]
  have c1 (a : Fin n) : ∑ b, (if a < b then t a else 0) = ((n : ℝ) - 1 - a) * t a := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, nsmul_eq_mul]
    have : 1 + a.val ≤ n := by have := a.2; omega
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  have c2 (b : Fin n) : ∑ a, (if a < b then t b else 0) = (b : ℝ) * t b := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_gt_eq_Iio, Fin.card_Iio, nsmul_eq_mul]
  have e2 : ∑ a : Fin n, ∑ b : Fin n, (if a < b then t a - t b else 0) =
      ∑ a : Fin n, ∑ b : Fin n, (if a < b then t a else 0) - ∑ b : Fin n, ∑ a : Fin n, (if a < b then t b else 0) := by
    rw [Finset.sum_comm (f := fun b a => if a < b then t b else 0), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [e fun p => t p.1 - t p.2, e2]
  simp only [c1, c2]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rhoB]
  ring
def wN (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (t : Fin n → ℝ) : ℝ≥0 :=
  (Real.exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i))).toNNReal
theorem continuous_wN₂ : Continuous (wN 𝕜 n) := continuous_real_toNNReal.comp (by fun_prop)
theorem haarWeight_ne_zero (t : Fin n → ℝ) : wN 𝕜 n t ≠ 0 := by
  simp [wN, Real.exp_pos]
abbrev vD (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Measure (Fin n → ℝ) := volume.withDensity fun t => (wN 𝕜 n t : ℝ≥0∞)
abbrev rS (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Measure ((AboveDiagonalIndex₃ n → 𝕜) × (Fin n → ℝ)) := volume.prod (vD 𝕜 n)
def kp (𝕜 : Type) [RCLike 𝕜] (t : Fin n → ℝ) : ℝ≥0 := (Real.exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)).toNNReal
theorem scalingModulus_ne_zero (t : Fin n → ℝ) : kp 𝕜 t ≠ 0 := by simp [kp, Real.exp_pos]
theorem wN_sub_eq_mul_kp (t t0 : Fin n → ℝ) : (wN 𝕜 n (t - t0)) = wN 𝕜 n t * kp 𝕜 t0 := by
  rw [wN, wN, kp, ← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring
theorem det_diagonalScalingMap (t : Fin n → ℝ) : ‖(DiagonalScalingMap t : (AboveDiagonalIndex₃ n → 𝕜) →ₗ[𝕜] _).det‖₊ ^ Module.finrank ℝ 𝕜 = kp 𝕜 t := by
  rw [DiagonalScalingMap, LinearMap.det_toLin', det_diagonal]
  apply NNReal.coe_injective
  rw [kp, Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_pow, coe_nnnorm, norm_prod]
  have e : ∏ p : AboveDiagonalIndex₃ n, ‖(cf t p : 𝕜)‖ = Real.exp (∑ p : AboveDiagonalIndex₃ n, (t p.1.1 - t p.1.2)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => by rw [cf, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  rw [e, ← Real.exp_nat_mul, rho_sum]
  congr 1; ring
theorem det_Cn_ne_zero (t : Fin n → ℝ) : (DiagonalScalingMap t : (AboveDiagonalIndex₃ n → 𝕜) →ₗ[𝕜] _).det ≠ 0 := by
  rw [DiagonalScalingMap, LinearMap.det_toLin', det_diagonal]
  refine Finset.prod_ne_zero_iff.2 fun p _ => ?_
  simp [cf, (Real.exp_pos _).ne']
theorem measurePreserving_diagonalScalingMap (t : Fin n → ℝ) : MeasurePreserving (DiagonalScalingMap t : (AboveDiagonalIndex₃ n → 𝕜) →ₗ[𝕜] _) volume ((kp 𝕜 t)⁻¹ • volume) := by
  have m : Measurable (DiagonalScalingMap t : (AboveDiagonalIndex₃ n → 𝕜) →ₗ[𝕜] _) := (LinearMap.continuous_of_finiteDimensional _).measurable
  refine ⟨m, Measure.ext fun s hs => ?_⟩
  rw [map_apply m hs, LocalHarmonicAnalysis.Lr.A.pre_lin volume _ (det_Cn_ne_zero t) s, det_diagonalScalingMap]
  rfl
theorem mp_add (t0 : Fin n → ℝ) : MeasurePreserving (fun t => t0 + t) (vD 𝕜 n) (kp 𝕜 t0 • vD 𝕜 n) := by
  have m : Measurable fun t : Fin n → ℝ => t0 + t := measurable_const_add t0
  have mw : Measurable fun t => (wN 𝕜 n t : ℝ≥0∞) := continuous_wN₂.measurable.coe_nnreal_ennreal
  refine ⟨m, Measure.ext fun s hs => ?_⟩
  rw [map_apply m hs, withDensity_apply _ (m hs), Measure.smul_apply, withDensity_apply _ hs,
    ← lintegral_indicator (m hs), ← lintegral_indicator hs]
  have e : ∫⁻ t, ((fun t => t0 + t) ⁻¹' s).indicator (fun t => (wN 𝕜 n t : ℝ≥0∞)) t =
      ∫⁻ t, (fun u => s.indicator (fun u => (wN 𝕜 n (u - t0) : ℝ≥0∞)) u) (t0 + t) := lintegral_congr fun t => by
    show _ = s.indicator (fun u => (wN 𝕜 n (u - t0) : ℝ≥0∞)) (t0 + t)
    by_cases h : t0 + t ∈ s
    · rw [indicator_of_mem (show t ∈ (fun t => t0 + t) ⁻¹' s from h), indicator_of_mem h, add_sub_cancel_left]
    · rw [indicator_of_notMem (show t ∉ (fun t => t0 + t) ⁻¹' s from h), indicator_of_notMem h]
  rw [e, lintegral_add_left_eq_self (μ := volume) (fun u => s.indicator (fun u => (wN 𝕜 n (u - t0) : ℝ≥0∞)) u) t0,
    ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul _ (mw.indicator hs)]
  refine lintegral_congr fun u => ?_
  by_cases h : u ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h, wN_sub_eq_mul_kp, ENNReal.coe_mul, mul_comm]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
theorem mp_T (y0 : AboveDiagonalIndex₃ n → 𝕜) (t0 : Fin n → ℝ) : MeasurePreserving
    (Prod.map (fun y => lT (uG y0).val (DiagonalScalingMap t0 y) + y0) fun t => t0 + t) (rS 𝕜 n) (rS 𝕜 n) := by
  have hL := measurePreserving_unipotent_left_translation (volume : Measure (AboveDiagonalIndex₃ n → 𝕜)) (unitriangularOf_unipotent y0)
  rw [cU_uG_eq_self] at hL
  have hL' : MeasurePreserving (fun y => lT (uG y0).val y + y0) ((kp 𝕜 t0)⁻¹ • (volume : Measure (AboveDiagonalIndex₃ n → 𝕜)))
      ((kp 𝕜 t0)⁻¹ • volume) := ⟨hL.measurable, by rw [Measure.map_smul (hf := hL.measurable.aemeasurable), hL.map_eq]⟩
  have h1 := hL'.comp (measurePreserving_diagonalScalingMap t0)
  have h2 := h1.prod (mp_add (𝕜 := 𝕜) t0)
  have e : ((kp 𝕜 t0)⁻¹ • (volume : Measure (AboveDiagonalIndex₃ n → 𝕜))).prod (kp 𝕜 t0 • vD 𝕜 n) = rS 𝕜 n := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, inv_mul_cancel₀ (scalingModulus_ne_zero t0), one_smul]
  rw [e] at h2
  exact h2
theorem unitriangular_mul_expDiagonal_mul (y0 y : AboveDiagonalIndex₃ n → 𝕜) (t0 t : Fin n → ℝ) : (uG y0 * ExpDiagonalMatrix t0) * (uG y * ExpDiagonalMatrix t) =
    uG (lT (uG y0).val (DiagonalScalingMap t0 y) + y0) * ExpDiagonalMatrix (t0 + t) := by
  rw [Dt_add_eq_mul, ← unitriangular_mul]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, expDiagonal_mul_unitriangular, mul_assoc]
def sS (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Measure (UnipotentTorusSubgroup 𝕜 n) := (rS 𝕜 n).map eS
instance solvableMeasure_isMulLeftInvariant : (sS 𝕜 n).IsMulLeftInvariant := ⟨fun s => by
  obtain ⟨⟨y0, t0⟩, rfl⟩ := eS.surjective s
  have me : Measurable (eS : _ → UnipotentTorusSubgroup 𝕜 n) := eS.continuous.measurable
  have e : (fun x => eS (y0, t0) * x) ∘ (eS : _ → UnipotentTorusSubgroup 𝕜 n) =
      eS ∘ (Prod.map (fun y => lT (uG y0).val (DiagonalScalingMap t0 y) + y0) fun t => t0 + t) := by
    funext p
    exact Subtype.ext (unitriangular_mul_expDiagonal_mul y0 p.1 t0 p.2)
  rw [sS, map_map (measurable_const_mul _) me, e, ← map_map me (mp_T y0 t0).measurable, (mp_T y0 t0).map_eq]⟩
instance coordMeasure_isLocallyFiniteMeasure : IsLocallyFiniteMeasure (vD 𝕜 n) := IsLocallyFiniteMeasure.withDensity_coe continuous_wN₂
instance coordMeasure_isOpenPosMeasure : (vD 𝕜 n).IsOpenPosMeasure := (withDensity_absolutelyContinuous'
  continuous_wN₂.measurable.coe_nnreal_ennreal.aemeasurable (ae_of_all _ fun x => by simpa using haarWeight_ne_zero x)).isOpenPosMeasure
instance solvableMeasure_isHaarMeasure : (sS 𝕜 n).IsHaarMeasure :=
  have : IsFiniteMeasureOnCompacts (sS 𝕜 n) := IsFiniteMeasureOnCompacts.map _ eS
  have : (sS 𝕜 n).IsOpenPosMeasure := eS.continuous.isOpenPosMeasure_map eS.surjective
  {}
end ArchimedeanWhittakerTheory.GodementSections.G1
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G1
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem diag_ne {g : G 𝕜 n} (h1 : g.val.BlockTriangular id) (a) : g.val a a ≠ 0 := by
  have : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  rw [Matrix.det_of_isUpperTriangular h1] at this
  exact Finset.prod_ne_zero_iff.1 this a (Finset.mem_univ a)
theorem S_K_mul (g : G 𝕜 n) : ∃ s ∈ UnipotentTorusSubgroup 𝕜 n, ∃ k ∈ MaximalCompactGL 𝕜 n, g = s * k := by
  obtain ⟨b, k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
  have d0 := diag_ne hb
  have n0 : ∀ a, ((‖b.val a a‖ : ℝ) : 𝕜) ≠ 0 := fun a => by simpa using d0 a
  let c : Fin n → 𝕜 := fun a => ((‖b.val a a‖ : ℝ) : 𝕜) / b.val a a
  let c' : Fin n → 𝕜 := fun a => b.val a a / ((‖b.val a a‖ : ℝ) : 𝕜)
  have cc (a) : c a * c' a = 1 := by simp only [c, c']; field_simp [n0 a, d0 a]
  let m : G 𝕜 n := ⟨diagonal c, diagonal c', by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a; exact cc a, by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a; rw [mul_comm]; exact cc a⟩
  have nc (a) : ‖c a‖ = 1 := by
    simp only [c, norm_div, RCLike.norm_ofReal, abs_norm]
    exact div_self (norm_ne_zero_iff.2 (d0 a))
  have ms : m ∈ MaximalCompactGL 𝕜 n := Loc.mem_unitaryMaximalCompact.2 (by
    show (diagonal c)ᴴ * diagonal c = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext a
    show star (c a) * c a = 1
    rw [RCLike.star_def, RCLike.conj_mul, nc]; simp)
  have hs : b * m ∈ UnipotentTorusSubgroup 𝕜 n := mem_S.2 (by
    have e (a d) : (b * m).val a d = b.val a d * c d := by
      show (b.val * diagonal c) a d = _
      rw [mul_diagonal]
    refine ⟨fun a d h => ?_, fun a => ?_⟩
    · rw [e, hb h, zero_mul]
    · have : (b * m).val a a = ((‖b.val a a‖ : ℝ) : 𝕜) := by
        rw [e]; simp only [c]; field_simp [d0 a]
      rw [this, RCLike.norm_ofReal, abs_norm])
  exact ⟨_, hs, m⁻¹ * k, mul_mem (inv_mem ms) hk, by simp [mul_assoc]⟩
theorem S_K_inter {g : G 𝕜 n} (hS : g ∈ UnipotentTorusSubgroup 𝕜 n) (hK : g ∈ MaximalCompactGL 𝕜 n) : g = 1 := by
  obtain ⟨hu, hd⟩ := mem_S.1 hS
  have hK' : g.valᴴ * g.val = 1 := Loc.mem_unitaryMaximalCompact.1 hK
  have e : (g⁻¹).val = g.valᴴ := Units.inv_eq_of_mul_eq_one_left hK'
  have hinv : (g⁻¹).val.BlockTriangular id := by
    have := g.invertible
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hu
  have off (a b : Fin n) (h : a ≠ b) : g.val a b = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · have := hinv h
      rw [e, conjTranspose_apply] at this
      simpa using this
    · exact hu h
  have he : g.val = diagonal fun a => g.val a a := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · rw [off a b h, diagonal_apply_ne _ h]
  have one (a) : g.val a a = 1 := by
    have h3 := congr_fun (congr_fun hK' a) a
    rw [he, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at h3
    have h3 : star (g.val a a) * g.val a a = 1 := h3
    rw [RCLike.star_def, RCLike.conj_mul] at h3
    have h2 := hd a
    set r := ‖g.val a a‖
    have e2 : r * r = 1 := by
      have : ((r * r : ℝ) : 𝕜) = 1 := by
        rw [RCLike.ofReal_mul, ← sq]; exact h3
      exact_mod_cast this
    have : r = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [sq, e2])
    rw [h2, this]; simp
  refine Units.ext ?_
  rw [he, Units.val_one, ← diagonal_one]
  congr 1; ext a; exact one a
theorem νS_eq : νS 𝕜 n = ((vD 𝕜 n).prod (hm (MaximalCompactGL 𝕜 n))).map fun p => ExpDiagonalMatrix p.1 * p.2.1 := by
  unfold νS
  simp only [diagonal_eq_expDiagonal]
  rfl
theorem isCompact_triangular_inf_maximalCompact : IsCompact ((UnipotentTorusSubgroup 𝕜 n ⊓ MaximalCompactGL 𝕜 n : Subgroup (G 𝕜 n)) : Set (G 𝕜 n)) := by
  have : ((UnipotentTorusSubgroup 𝕜 n ⊓ MaximalCompactGL 𝕜 n : Subgroup (G 𝕜 n)) : Set (G 𝕜 n)) = {1} := by
    ext g
    constructor
    · intro h; exact S_K_inter h.1 h.2
    · rintro rfl; exact one_mem (UnipotentTorusSubgroup 𝕜 n ⊓ MaximalCompactGL 𝕜 n)
  rw [this]; exact isCompact_singleton
theorem iw2 : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : G 𝕜 n → ℝ≥0∞, Measurable f →
    ∫⁻ g, f g ∂μG 𝕜 n = c * ∫⁻ x, ∫⁻ Y : NP n → 𝕜, f (uN Y * x) ∂volume ∂νS 𝕜 n := by
  obtain ⟨c0, c00, e0⟩ := μG_eq (𝕜 := 𝕜) (n := n)
  have e : {g : G 𝕜 n | ∃ a ∈ UnipotentTorusSubgroup 𝕜 n, ∃ b ∈ MaximalCompactGL 𝕜 n, g = a * b} = univ := eq_univ_of_forall S_K_mul
  obtain ⟨c, c1, c2, h⟩ := WhittakerFunctionals.inProdHaar _ (UnipotentTorusSubgroup 𝕜 n) (MaximalCompactGL 𝕜 n) (νL 𝕜 n) (sS 𝕜 n) (hm _) S_closed
    Loc.isCompact_unitaryMaximalCompact.isClosed isCompact_triangular_inf_maximalCompact (e ▸ isOpen_univ) inferInstance inferInstance inferInstance inferInstance
  have c00' : (c0 : ℝ≥0∞) ≠ 0 := by simpa using c00
  refine ⟨c0 * c, mul_ne_zero c00' c1, ENNReal.mul_ne_top ENNReal.coe_ne_top c2, fun f hf => ?_⟩
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have h1 := h f hf
  rw [e, restrict_univ] at h1
  rw [e0, lintegral_smul_measure, h1, ENNReal.smul_def, smul_eq_mul, mul_assoc]
  congr 2
  have mSK : Measurable fun p : UnipotentTorusSubgroup 𝕜 n × MaximalCompactGL 𝕜 n => f (p.1.1 * p.2.1) :=
    hf.comp (Continuous.measurable (by fun_prop))
  have mΦ : Measurable fun s : UnipotentTorusSubgroup 𝕜 n => ∫⁻ k : MaximalCompactGL 𝕜 n, f (s.1 * k.1) ∂hm _ := mSK.lintegral_prod_right'
  have mΨ : Measurable fun x : G 𝕜 n => ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * x) ∂volume :=
    Measurable.lintegral_prod_right' (f := fun p : G 𝕜 n × (AboveDiagonalIndex₃ n → 𝕜) => f (uG p.2 * p.1))
      (hf.comp (Continuous.measurable ((continuous_unitriangularOf.comp continuous_snd).mul continuous_fst)))
  have md : Measurable fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => (ExpDiagonalMatrix p.1 * p.2.1 : G 𝕜 n) :=
    Continuous.measurable ((continuous_Dt.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  simp only [unipotentChart_eq_unitriangular]
  have l1 : ∀ s : UnipotentTorusSubgroup 𝕜 n, ∫⁻ k : MaximalCompactGL 𝕜 n, f (s.1 * (k.1)⁻¹) ∂hm _ = ∫⁻ k : MaximalCompactGL 𝕜 n, f (s.1 * k.1) ∂hm _ := fun s =>
    lintegral_inv_eq_self (fun k : MaximalCompactGL 𝕜 n => f (s.1 * k.1))
  simp only [l1]
  rw [sS, lintegral_map mΦ eS.continuous.measurable, νS_eq, lintegral_map mΨ md]
  refine (lintegral_prod (μ := volume) (ν := vD 𝕜 n) (fun a => ∫⁻ k : MaximalCompactGL 𝕜 n, f ((eS a : UnipotentTorusSubgroup 𝕜 n).1 * k.1) ∂hm _)
    (mΦ.comp eS.continuous.measurable).aemeasurable).trans ?_
  refine Eq.trans ?_ (lintegral_prod (μ := vD 𝕜 n) (ν := hm _) (fun a => ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * (ExpDiagonalMatrix a.1 * a.2.1)))
    (mΨ.comp md).aemeasurable).symm
  have s1 : ∀ (y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ), ∫⁻ k : MaximalCompactGL 𝕜 n, f ((eS (y, t) : UnipotentTorusSubgroup 𝕜 n).1 * k.1) ∂hm _ =
      ∫⁻ k : MaximalCompactGL 𝕜 n, f (uG y * (ExpDiagonalMatrix t * k.1)) ∂hm _ := fun y t =>
    lintegral_congr fun k => by
      show f (uG y * ExpDiagonalMatrix t * k.1) = _
      rw [mul_assoc]
  simp only [s1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    rw [lintegral_lintegral_swap]
    exact Measurable.aemeasurable (hf.comp (Continuous.measurable (f := fun p : (AboveDiagonalIndex₃ n → 𝕜) × MaximalCompactGL 𝕜 n => uG p.1 * (ExpDiagonalMatrix t * p.2.1))
      ((continuous_unitriangularOf.comp continuous_fst).mul (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
  · refine Measurable.aemeasurable ?_
    exact Measurable.lintegral_prod_right' (f := fun p : ((AboveDiagonalIndex₃ n → 𝕜) × (Fin n → ℝ)) × MaximalCompactGL 𝕜 n =>
      f (uG p.1.1 * (ExpDiagonalMatrix p.1.2 * p.2.1))) (hf.comp (Continuous.measurable
        ((continuous_unitriangularOf.comp (continuous_fst.comp continuous_fst)).mul ((continuous_Dt.comp (continuous_snd.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)))))
end ArchimedeanWhittakerTheory.GodementSections.G1
end
end
