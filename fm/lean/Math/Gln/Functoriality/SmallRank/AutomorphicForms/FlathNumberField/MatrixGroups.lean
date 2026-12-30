import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
open Set Filter Topology Function MeasureTheory Matrix
open scoped Pointwise ContDiff ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
def MatrixGroupProd {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] {K : Subgroup G}
    {K' : Subgroup G'} (M : IwasawaMatrixGroup G K) (M' : IwasawaMatrixGroup G' K') : IwasawaMatrixGroup (G × G') (K.prod K') where
  ι := M.ι ⊕ M'.ι
  r := { toFun := fun g => fromBlocks (M.r g.1) 0 0 (M'.r g.2)
         map_one' := by simp
         map_mul' := fun g h => by simp [fromBlocks_multiply] }
  emb := (LeftInverse.isEmbedding (f := fun A : Matrix (M.ι ⊕ M'.ι) (M.ι ⊕ M'.ι) ℝ => (A.toBlocks₁₁, A.toBlocks₂₂))
    (g := fun p : Matrix M.ι M.ι ℝ × Matrix M'.ι M'.ι ℝ => fromBlocks p.1 0 0 p.2) (fun p => by simp)
    ((continuous_matrix fun i j => continuous_id.matrix_elem _ _).prodMk
      (continuous_matrix fun i j => continuous_id.matrix_elem _ _))
    (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd)).comp (M.emb.prodMap M'.emb)
  wt := Sum.elim M.wt M'.wt
  tr := fun g => let ⟨a, h⟩ := M.tr g.1; let ⟨b, h'⟩ := M'.tr g.2
    ⟨(a, b), by simp [h, h', fromBlocks_transpose]⟩
  cpt := M.cpt.prod M'.cpt
  orth := fun k hk => by simp [fromBlocks_transpose, fromBlocks_multiply, M.orth _ hk.1, M'.orth _ hk.2]
  iwa := fun g => by
    obtain ⟨k, hk, b, h1, h2⟩ := M.iwa g.1
    obtain ⟨k', hk', b', h1', h2'⟩ := M'.iwa g.2
    refine ⟨(k, k'), ⟨hk, hk'⟩, (b, b'), Prod.ext h1 h1', ?_⟩
    rintro (i | i) (j | j) h
    exacts [(h2 i j h).imp (congrArg _) id, absurd rfl h, absurd rfl h, (h2' i j h).imp (congrArg _) id]
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (𝕜) in
abbrev Bk := stdOrthonormalBasis ℝ 𝕜
abbrev RealBasisIndex (𝕜 : Type) [RCLike 𝕜] := Fin (Module.finrank ℝ 𝕜)
def rl : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] (Fin n × RealBasisIndex 𝕜 → Fin n × RealBasisIndex 𝕜 → ℝ) where
  toFun X p q := ⟪Bk 𝕜 p.2, X p.1 q.1 * Bk 𝕜 q.2⟫_ℝ
  map_add' X Y := by funext p q; simp [add_mul, inner_add_right]
  map_smul' c X := by funext p q; simp [inner_smul_right, real_inner_smul_right]
theorem in_mul (x a y : 𝕜) : ⟪x, a * y⟫_ℝ = ⟪conj a * x, y⟫_ℝ := by
  simp only [real_inner_eq_re_inner 𝕜, RCLike.inner_apply, map_mul, RCLike.conj_conj]; congr 1; ring
def rM : Matrix (Fin n) (Fin n) 𝕜 →* Matrix (Fin n × RealBasisIndex 𝕜) (Fin n × RealBasisIndex 𝕜) ℝ where
  toFun X := of (rl X)
  map_one' := Matrix.ext fun p q => by
    by_cases h : p.1 = q.1
    · simp [rl, h, one_apply, Prod.ext_iff, orthonormal_iff_ite.1 (Bk 𝕜).orthonormal]
    · simp [rl, h, one_apply, Prod.ext_iff]
  map_mul' X Y := Matrix.ext fun p q => by
    simp only [rl, of_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_apply, Finset.sum_mul, inner_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [in_mul _ (X p.1 j)]
    rw [(Bk 𝕜).sum_inner_mul_inner, mul_assoc, in_mul _ (X p.1 j)]
theorem rM_conjTranspose_eq_transpose (X : Matrix (Fin n) (Fin n) 𝕜) : rM Xᴴ = (rM X)ᵀ := Matrix.ext fun p q => by
  show ⟪Bk 𝕜 p.2, star (X q.1 p.1) * Bk 𝕜 q.2⟫_ℝ = ⟪Bk 𝕜 q.2, X q.1 p.1 * Bk 𝕜 p.2⟫_ℝ
  rw [in_mul, real_inner_comm]; simp
theorem realification_injective : Injective (rl (𝕜 := 𝕜) (n := n)) := (injective_iff_map_eq_zero _).2 fun X h => Matrix.ext fun i j => by
  have c : RealBasisIndex 𝕜 := ⟨0, Module.finrank_pos⟩
  have : X i j * Bk 𝕜 c = 0 := by
    rw [← (Bk 𝕜).sum_repr' (X i j * Bk 𝕜 c)]
    exact Finset.sum_eq_zero fun d _ => by rw [show ⟪Bk 𝕜 d, _⟫_ℝ = 0 from congrFun (congrFun h (i, d)) (j, c), zero_smul]
  exact (mul_eq_zero.1 this).resolve_right ((Bk 𝕜).orthonormal.ne_zero c)
theorem qr (g : Matrix (Fin n) (Fin n) 𝕜) : ∃ U T : Matrix (Fin n) (Fin n) 𝕜, Uᴴ * U = 1 ∧ T.IsUpperTriangular ∧ U * T = g := by
  let f : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j => WithLp.toLp 2 fun i => g i j
  have h : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by simp
  let S := EuclideanSpace.basisFun (Fin n) 𝕜
  have hT := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular h f
  generalize InnerProductSpace.gramSchmidtOrthonormalBasis h f = B at hT
  refine ⟨S.toBasis.toMatrix B, B.toBasis.toMatrix f, mem_unitaryGroup_iff'.1 (S.toMatrix_orthonormalBasis_mem_unitary B),
    hT, ?_⟩
  rw [← B.coe_toBasis, Module.Basis.toMatrix_mul_toMatrix]
  ext i j
  simp [S, f, Module.Basis.toMatrix_apply]
theorem iwasawa_archimedeanGL (g : GL (Fin n) 𝕜) : ∃ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ b : GL (Fin n) 𝕜, g = k * b ∧ b.val.BlockTriangular id ∧
    ∀ i, ∃ x : ℝ, b.val i i = x := by
  obtain ⟨U, T, hU, hT, e⟩ := qr g.val
  have d : ∀ i, T i i ≠ 0 := fun i z => g.det_ne_zero (by
    rw [← e, det_mul, det_of_isUpperTriangular hT, Finset.prod_eq_zero (f := fun i => T i i) (Finset.mem_univ i) z, mul_zero])
  let p : Fin n → 𝕜 := fun i => T i i / (‖T i i‖ : 𝕜)
  have pp : ∀ i, star (p i) * p i = 1 := fun i => by
    have : (‖T i i‖ : 𝕜) ≠ 0 := by simpa using d i
    simp only [p, RCLike.star_def, map_div₀, RCLike.conj_ofReal]
    rw [div_mul_div_comm, RCLike.conj_mul]; field_simp
  have u1 : (U * diagonal p)ᴴ * (U * diagonal p) = 1 := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, hU, one_mul,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, pp, diagonal_one]
  let k : GL (Fin n) 𝕜 := ⟨U * diagonal p, (U * diagonal p)ᴴ, mul_eq_one_comm.1 u1, u1⟩
  have e2 : (k⁻¹ * g).val = diagonal (star p) * T := by
    show (U * diagonal p)ᴴ * g.val = _
    rw [← e, conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, hU, one_mul,
      diagonal_conjTranspose]
  refine ⟨k, mem_unitaryMaximalCompact.2 u1, k⁻¹ * g, by simp, fun i j h => by rw [e2, diagonal_mul, hT h, mul_zero], fun i => ⟨‖T i i‖, ?_⟩⟩
  have : (‖T i i‖ : 𝕜) ≠ 0 := by simpa using d i
  rw [e2, diagonal_mul]
  simp only [p, Pi.star_apply, RCLike.star_def, map_div₀, RCLike.conj_ofReal]
  rw [div_mul_eq_mul_div, RCLike.conj_mul]; field_simp
theorem val_emb : IsEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 hA).ne_zero)).continuousWithinAt) fun u => by simp
def glConjTranspose (g : GL (Fin n) 𝕜) : GL (Fin n) 𝕜 :=
  ⟨g.valᴴ, (g⁻¹).valᴴ, by rw [← conjTranspose_mul]; simp, by rw [← conjTranspose_mul]; simp⟩
variable (𝕜 n) in
def generalLinearMatrixGroup₂ : IwasawaMatrixGroup (GL (Fin n) 𝕜) (UnitaryMaximalCompact 𝕜 (Fin n)) where
  ι := Fin n × RealBasisIndex 𝕜
  r := rM.comp (Units.coeHom _)
  emb := (LinearMap.isClosedEmbedding_of_injective (f := (rl : (Fin n → Fin n → 𝕜) →ₗ[ℝ] _))
    (LinearMap.ker_eq_bot.2 realification_injective)).isEmbedding.comp val_emb
  wt := fun p => (p.1 : ℕ)
  tr := fun g => ⟨glConjTranspose g, rM_conjTranspose_eq_transpose _⟩
  cpt := isCompact_unitaryMaximalCompact
  orth := fun k hk => by
    show rM k.val * (rM k.val)ᵀ = 1
    rw [← rM_conjTranspose_eq_transpose, ← map_mul, mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 hk), map_one]
  iwa := fun g => by
    obtain ⟨k, hk, b, e, h1, h2⟩ := iwasawa_archimedeanGL g
    refine ⟨k, hk, b, e, fun p q h => ?_⟩
    replace h : ⟪Bk 𝕜 p.2, b.val p.1 q.1 * Bk 𝕜 q.2⟫_ℝ ≠ 0 := h
    rcases lt_trichotomy p.1 q.1 with x | x | x
    · exact .inr (Int.ofNat_lt.2 x)
    · refine .inl (Prod.ext x (by_contra fun z => h ?_))
      obtain ⟨y, hy⟩ := h2 q.1
      rw [x, hy, ← RCLike.real_smul_eq_coe_mul, real_inner_smul_right, (Bk 𝕜).orthonormal.2 z, mul_zero]
    · exact absurd (by rw [h1 x]; simp) h
theorem par_smooth {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {Ω : Set Y}
    (hΩ : IsCompact Ω) {L : Y → E →L[ℝ] E} (hL : Continuous L) (m : ℕ) : ∀ {a : E → ℂ} {c : Y → ℂ}, ContDiff ℝ ∞ a →
      Continuous c → ContDiff ℝ m fun x => ∫ y in Ω, a (L y x) * c y ∂μ := by
  have cL : Continuous fun p : E × Y => L p.2 p.1 := (hL.comp continuous_snd).clm_apply continuous_fst
  have key : ∀ {a : E → ℂ} {c : Y → ℂ}, ContDiff ℝ ∞ a → Continuous c → ∀ x,
      HasFDerivAt (fun x => ∫ y in Ω, a (L y x) * c y ∂μ) (∫ y in Ω, c y • (fderiv ℝ a (L y x)).comp (L y) ∂μ) x ∧
      Continuous fun y => c y • (fderiv ℝ a (L y x)).comp (L y) := fun {a c} ha hc x => by
    have cF : Continuous fun p : E × Y => c p.2 • (fderiv ℝ a (L p.2 p.1)).comp (L p.2) :=
      (hc.comp continuous_snd).smul (((ha.continuous_fderiv (by simp)).comp cL).clm_comp (hL.comp continuous_snd))
    have cG : ∀ x, Continuous fun y => a (L y x) * c y := fun x => (ha.continuous.comp (cL.comp (.prodMk_right x))).mul hc
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod hΩ).exists_bound_of_continuousOn cF.continuousOn
    exact ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ.restrict Ω) (bound := fun _ => C)
      (F' := fun x y => c y • (fderiv ℝ a (L y x)).comp (L y)) (Metric.closedBall_mem_nhds x one_pos)
      (.of_forall fun Y => ((cG Y).continuousOn.integrableOn_compact hΩ).1) ((cG x).continuousOn.integrableOn_compact hΩ)
      ((cF.comp (.prodMk_right x)).continuousOn.integrableOn_compact hΩ).1
      ((ae_restrict_mem hΩ.measurableSet).mono fun g hg Y hY => hC (Y, g) ⟨hY, hg⟩)
      (continuous_const.continuousOn.integrableOn_compact hΩ)
      (.of_forall fun g Y _ => ((ha.differentiable (by simp) _).hasFDerivAt.comp Y (L g).hasFDerivAt).mul_const _),
      cF.comp (.prodMk_right x)⟩
  induction m with
  | zero => exact fun ha hc => contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (key ha hc x).1.continuousAt)
  | succ m ih =>
    intro a c ha hc
    let b := Module.finBasis ℝ E
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (key ha hc x).1.differentiableAt, by simp, fun z => ?_⟩
    have cc : ∀ i, Continuous fun y => ((b.repr (L y z) i : ℝ) : ℂ) * c y := fun i =>
      (Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp (hL.clm_apply continuous_const))).mul hc
    have da : ∀ i, ContDiff ℝ ∞ fun x => fderiv ℝ a x (b i) := fun i =>
      (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    convert ContDiff.sum (s := Finset.univ) fun i _ => ih (da i) (cc i) using 2 with x
    rw [(key ha hc x).1.fderiv, ContinuousLinearMap.integral_apply ((key ha hc x).2.continuousOn.integrableOn_compact hΩ),
      ← integral_finsetSum (f := fun i y => fderiv ℝ a (L y x) (b i) * (((b.repr (L y z) i : ℝ) : ℂ) * c y)) _
        fun i _ => (((da i).continuous.comp (cL.comp (.prodMk_right x))).mul
        (cc i)).continuousOn.integrableOn_compact hΩ]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr (L y z)]
    simp only [map_sum, map_smul, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun i _ => by ring
def rlC : (Fin n → Fin n → 𝕜) →L[ℝ] (Fin n × RealBasisIndex 𝕜 → Fin n × RealBasisIndex 𝕜 → ℝ) := LinearMap.toContinuousLinearMap rl
theorem coef_smooth (σ : URep (GL (Fin n) 𝕜)) {u : σ.E} (hu : σ.IsKFiniteVector (UnitaryMaximalCompact 𝕜 (Fin n)) u) (a0 : σ.E) :
    SmoothG fun g => ⟪a0, σ.ρ g u⟫_ℂ := by
  classical
  borelize (GL (Fin n) 𝕜)
  let μ : Measure (GL (Fin n) 𝕜) := Measure.haar
  obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := exists_smooth_conjInvariant_fixing_kFinite μ (generalLinearMatrixGroup₂ 𝕜 n) σ (fun _ : Unit => u) (fun _ => hu) univ_mem
  have ca : Continuous α := by rw [funext a2]; exact a1.continuous.comp (generalLinearMatrixGroup₂ 𝕜 n).emb.continuous
  let G : (Fin n → Fin n → 𝕜) → GL (Fin n) 𝕜 := fun x => if h : (of x).det ≠ 0 then .mkOfDetNeZero _ h else 1
  have Ge : ∀ g, G (ent g) = g := fun g => (dif_pos (ent_mem g)).trans (Units.ext rfl)
  refine ⟨fun x => ⟪a0, σ.ρ (G x) u⟫_ℂ, fun x hx => ContDiffAt.contDiffWithinAt ?_, fun g => congrArg (fun h => ⟪a0, σ.ρ h u⟫_ℂ) (Ge g).symm⟩
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds (G x)
  have cΩ : IsCompact (N * tsupport α) := n1.mul a3.isCompact
  let Lg : GL (Fin n) 𝕜 → (Fin n → Fin n → 𝕜) →L[ℝ] (Fin n → Fin n → 𝕜) := fun g => LinearMap.toContinuousLinearMap
    { toFun := fun Y i j => (Matrix.of Y * g.val) i j
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) g.val }
  have cL : Continuous Lg := continuous_clm_apply.2 fun Y =>
    Continuous.matrix_mul (A := fun _ => Matrix.of Y) continuous_const Units.continuous_val
  have sm := contDiff_infty.2 fun m => par_smooth μ cΩ cL m (a := fun Y => a (rlC Y))
    (c := fun y => ⟪a0, σ.ρ y u⟫_ℂ) (a1.comp (rlC (𝕜 := 𝕜) (n := n)).contDiff)
    (continuous_const.inner (σ.cont u))
  have iv : ContDiffAt ℝ ∞ (fun x : Fin n → Fin n → 𝕜 => fun i j => (of x)⁻¹ i j) x := contDiffAt_pi.2 fun i =>
    contDiffAt_pi.2 fun j => by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      refine (contDiff_det_matrixOf.contDiffAt.inv hx).mul (contDiff_det_of_entries fun a b => ?_).contDiffAt
      simp only [updateRow_apply, of_apply]; split_ifs <;> fun_prop
  refine (sm.contDiffAt.comp x iv).congr_of_eventuallyEq ?_
  have cG : ContinuousAt G x := val_emb.isInducing.continuousAt_iff.2 (continuousAt_id.congr
    (Eventually.mono (isOpen_invertibleMatrixSet.mem_nhds hx) fun y hy => by simp only [G, Function.comp, dif_pos hy]; rfl))
  filter_upwards [cG.preimage_mem_nhds n2, isOpen_invertibleMatrixSet.mem_nhds hx] with y h1 h2
  have e : ∀ g, a (rlC (Lg g fun i j => (of y)⁻¹ i j)) = α ((G y)⁻¹ * g) := fun g => by
    rw [a2]; simp only [G, dif_pos (show (of y).det ≠ 0 from h2)]
    show a (rl ((of y)⁻¹ * g.val)) = a (rl _)
    congr 2; simp
  simp only [Function.comp, e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_, ← integral_mul_left_eq_self _ (G y)]
  · conv_lhs => rw [← a4 ()]
    change innerSL ℂ a0 (rL σ _ _) = _
    rw [← (rL σ (G y)).integral_comp_comm (integrable_compactSupport_smul_action μ σ ca a3 u), ← (innerSL ℂ a0).integral_comp_comm
      ((rL σ (G y)).integrable_comp (integrable_compactSupport_smul_action μ σ ca a3 u))]
    simp [rL]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hg (mem_mul.2 ⟨_, h1, _, h, by simp⟩), zero_mul]
end LocalHarmonicAnalysis.NumberFieldFlath
