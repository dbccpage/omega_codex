import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.FreeActionOrbitIntegrals
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.ShellPointAlgebra
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act d1_act d2_act D1_act D2_act D1_borderedPoint₂ D2_borderedPoint₂ d1_borderedPoint d2_borderedPoint mt_yd_eq_Bk row_borderedPoint column_borderedPoint
  act_embed_borderedPoint stab eq_of_yd_eq reg_iff regular_borderedPoint_iff reg_act AppendLast v_ext emb_eq det_ne)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}

theorem rows_nrm (l : Fin j → Fv K v) (a : Fin j → (Fv K v)ˣ) :
    (of fun i : Fin j => rw (nrm l a) ᵥ* mt (nrm l a) ^ i.val) = (vandermonde l)ᵀ * diagonal (fun i => (a i).val) := by
  ext i k
  simp only [nrm, rw_mk, matrixPart_mk, diagonal_pow, of_apply, vecMul_diagonal, mul_diagonal, transpose_apply, vandermonde_apply, Pi.pow_apply]
  ring_nf
theorem cols_nrm (l : Fin j → Fv K v) (a : Fin j → (Fv K v)ˣ) :
    (of fun i : Fin j => mt (nrm l a) ^ i.val *ᵥ cl (nrm l a)) = (vandermonde l)ᵀ := by
  ext i k
  simp only [nrm, cl_mk, matrixPart_mk, diagonal_pow, of_apply, mulVec_diagonal, transpose_apply, vandermonde_apply, Pi.pow_apply, Pi.one_apply, mul_one]
theorem D1_nrm (l : Fin j → Fv K v) (a : Fin j → (Fv K v)ˣ) : D1 (nrm l a) = (vandermonde l).det * ∏ i, (a i).val := by
  rw [D1, rows_nrm, det_mul, det_transpose, det_diagonal]
theorem D2_nrm (l : Fin j → Fv K v) (a : Fin j → (Fv K v)ˣ) : D2 (nrm l a) = (vandermonde l).det := by
  rw [D2, cols_nrm, det_transpose]
def VandermondeNorm (L : Fin j → ℝ) : ℝ := ∏ i, ∏ k ∈ Finset.Ioi i, max (L k) (L i)
def ScaledVandermondeNorm (L A : Fin j → ℝ) : ℝ := VandermondeNorm L * ∏ i, A i
theorem norm_sub_max {x y : Fv K v} (h : ‖x‖ ≠ ‖y‖) : ‖x - y‖ = max ‖x‖ ‖y‖ := by
  have : ‖x‖ ≠ ‖-y‖ := by rwa [norm_neg]
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this
  rwa [← sub_eq_add_neg, norm_neg] at this
theorem norm_det_vandermonde_eq_VN {L : Fin j → ℝ} (hL : Function.Injective L) {l : Fin j → Fv K v} (h : ∀ i, ‖l i‖ = L i) :
    ‖(vandermonde l).det‖ = VandermondeNorm L := by
  rw [det_vandermonde, norm_prod, VandermondeNorm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  have : k ≠ i := (Finset.mem_Ioi.1 hk).ne'
  rw [norm_sub_max (by rw [h, h]; exact fun e => this (hL e)), h, h]
theorem norm_D1 {L A : Fin j → ℝ} (hL : Function.Injective L) {l : Fin j → Fv K v} {a : Fin j → (Fv K v)ˣ}
    (h : IsInNormShell L A l a) : ‖D1 (nrm l a)‖ = ScaledVandermondeNorm L A := by
  rw [D1_nrm, norm_mul, norm_det_vandermonde_eq_VN hL fun i => (h i).1, norm_prod, ScaledVandermondeNorm]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (h i).2)
theorem reg_nrm {L A : Fin j → ℝ} (hL : Function.Injective L) {l : Fin j → Fv K v} {a : Fin j → (Fv K v)ˣ}
    (h : IsInNormShell L A l a) : Reg (nrm l a) := by
  have hl : Function.Injective l := fun x y e => hL (by rw [← (h x).1, ← (h y).1, e])
  have hv : (vandermonde l).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hl
  rw [reg_iff, D1_nrm, D2_nrm]
  exact ⟨mul_ne_zero hv (Finset.prod_ne_zero_iff.2 fun i _ => (a i).ne_zero), hv⟩
theorem A_lt {ε : ℝ} {L A : Fin n → ℝ} (h : IsRapidChain ε L A) {i i' : Fin n} (hi : i < i') : A i < A i' := by
  obtain ⟨h0, h1, hp, hc⟩ := h
  have := (hc i i' hi).1
  nlinarith [(hp i').2]
theorem mul_lt_mul_of_chn {ε : ℝ} {L A : Fin n → ℝ} (h : IsRapidChain ε L A) {i i' : Fin n} (hi : i < i') : L i' * A i' < L i * A i := by
  obtain ⟨h0, h1, hp, hc⟩ := h
  have := (hc i i' hi).2
  nlinarith [mul_pos (hp i).1 (hp i).2]
theorem L_inj {ε : ℝ} {L A : Fin n → ℝ} (h : IsRapidChain ε L A) : Function.Injective L := by
  have : StrictAnti L := fun i i' hi => by
    have h1 := A_lt h hi
    have h2 := mul_lt_mul_of_chn h hi
    have p := h.2.2.1 i
    have p' := h.2.2.1 i'
    by_contra c
    rw [not_lt] at c
    nlinarith [mul_le_mul c h1.le p.2.le p'.1.le]
  exact this.injective
theorem L'_inj {ε : ℝ} {L A : Fin (j + 1) → ℝ} (h : IsRapidChain ε L A) :
    Function.Injective fun i : Fin j => L i.succ * A i.succ / A i.castSucc := by
  have : StrictAnti fun i : Fin j => L i.succ * A i.succ / A i.castSucc := fun i i' hi => by
    have h1 := A_lt h (Fin.castSucc_lt_castSucc_iff.2 hi)
    have h2 := mul_lt_mul_of_chn h (Fin.succ_lt_succ_iff.2 hi)
    have p := h.2.2.1 i.castSucc
    have p' := h.2.2.1 i.succ
    exact div_lt_div₀ h2 h1.le (mul_pos (h.2.2.1 _).1 (h.2.2.1 _).2).le p.2 
  exact this.injective
theorem exists_act_of_act_descentPoint_eq (d e : (Fv K v)ˣ) {p q : X (Fv K v) j} {z : GL (Fin (j + 1)) (Fv K v)} (h : act z (yd d e q) = yd d e p) :
    ∃ h', p = act h' q := by
  have h1 := congrArg rw h
  have h2 := congrArg cl h
  have hr : AppendLast 0 1 ᵥ* z.val = AppendLast 0 1 := by
    simpa [act, rw_mk, row_borderedPoint] using h1
  have e0 : cl (yd d e q) = e.val • AppendLast (0 : Fin j → Fv K v) 1 := by
    rw [column_borderedPoint]; exact v_ext (by simp [AppendLast]) (by simp [AppendLast])
  have e1 : cl (yd d e p) = e.val • AppendLast (0 : Fin j → Fv K v) 1 := by
    rw [column_borderedPoint]; exact v_ext (by simp [AppendLast]) (by simp [AppendLast])
  have hz : z.val * (z⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h3 : (z⁻¹).val *ᵥ AppendLast (0 : Fin j → Fv K v) 1 = AppendLast 0 1 := by
    have : (z⁻¹).val *ᵥ (e.val • AppendLast (0 : Fin j → Fv K v) 1) = e.val • AppendLast 0 1 := by
      have h2' : (z⁻¹).val *ᵥ cl (yd d e q) = cl (yd d e p) := h2
      rwa [e0, e1] at h2'
    rw [mulVec_smul] at this
    exact smul_right_injective _ e.ne_zero this
  have hc : z.val *ᵥ AppendLast (0 : Fin j → Fv K v) 1 = AppendLast 0 1 := by
    conv_lhs => rw [← h3, mulVec_mulVec, hz, one_mulVec]
  obtain ⟨h', rfl⟩ := stab z hr hc
  rw [act_embed_borderedPoint] at h
  exact ⟨h', (eq_of_yd_eq d e h).symm⟩
def cm (C : UnitaryIdeleCharacterPair K) (u : (Fv K v)ˣ) : ℂ := C.χ₁ (localIdeleEmbedding₂ v u) / C.χ₂ (localIdeleEmbedding₂ v u)
theorem cm_mul (C : UnitaryIdeleCharacterPair K) (u u' : (Fv K v)ˣ) : cm C (u * u') = cm C u * cm C u' := by
  simp only [cm, localIdeleInclusion_mul, map_mul, Units.val_mul, mul_div_mul_comm]
theorem cm_ne (C : UnitaryIdeleCharacterPair K) (u : (Fv K v)ˣ) : cm C u ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
theorem cm_eq (C : UnitaryIdeleCharacterPair K) {u u' : (Fv K v)ˣ} (h : ‖u.val‖ = ‖u'.val‖) : cm C u = cm C u' := by
  have n : ‖(u / u').val‖ = 1 := by
    rw [Units.val_div_eq_div_val, norm_div, h, div_self (by simp)]
  have e : u = (u / u') * u' := by simp
  obtain ⟨a, b⟩ := C.unr v _ n
  rw [e, cm, cm, localIdeleInclusion_mul, map_mul, map_mul, a, b]; simp
theorem muv_eq_cm_det (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : localDetCharacterRatio C x = cm C (GeneralLinearGroup.det x) := rfl
theorem muv_map_mul (C : UnitaryIdeleCharacterPair K) (x y : GLv (Fin j) v) : localDetCharacterRatio C (x * y) = localDetCharacterRatio C x * localDetCharacterRatio C y := by
  simp only [muv_eq_cm_det, map_mul, cm_mul]
theorem muv_ne_zero (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : localDetCharacterRatio C x ≠ 0 := cm_ne C _
theorem muv_eq_of_norm_det_eq (C : UnitaryIdeleCharacterPair K) {x y : GLv (Fin j) v} (h : ‖x.val.det‖ = ‖y.val.det‖) : localDetCharacterRatio C x = localDetCharacterRatio C y :=
  cm_eq C h
theorem muv_emb_eq (C : UnitaryIdeleCharacterPair K) (h : GLv (Fin j) v) : localDetCharacterRatio C (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h) = localDetCharacterRatio C h := by
  refine cm_eq C ?_
  show ‖(LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h).val.det‖ = ‖h.val.det‖
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det]
end CyclicBaseChange.E.ShellPointAlgebra
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.ShellPointAlgebra
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act d1_act d2_act D1_act D2_act D1_borderedPoint₂ D2_borderedPoint₂ d1_borderedPoint d2_borderedPoint mt_yd_eq_Bk row_borderedPoint column_borderedPoint
  act_embed_borderedPoint stab eq_of_yd_eq reg_iff regular_borderedPoint_iff reg_act AppendLast v_ext emb_eq det_ne)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}

open ShellPointAlgebra
instance hasCompactOpenSubgroupBasis_local : SimpleTraceFormula.LG (GLv (Fin n) v) := SimpleTraceFormula.gl_borel
instance hKh : (hK v n).IsHaarMeasure := SymplecticTransfer.haarGL_haar
theorem cs_gen {G : Type} [TopologicalSpace G] [T2Space G] {f : G → ℂ} {W : Set G} (hW : IsCompact W) (h : ∀ x, x ∉ W → f x = 0) :
    HasCompactSupport f := HasCompactSupport.intro hW h
theorem act_cont' (p : X (Fv K v) j) : Continuous fun x : GLv (Fin j) v => act x p := by
  have c0 : Continuous fun x : GLv (Fin j) v => x.val := Units.continuous_val
  have c1 : Continuous fun x : GLv (Fin j) v => (x⁻¹).val := Units.continuous_val.comp continuous_inv
  refine continuous_pi ?_
  rintro (⟨a, b⟩ | a | a)
  · exact ((c1.matrix_mul continuous_const).matrix_mul c0).matrix_elem a b
  · exact (continuous_apply a).comp (continuous_const.matrix_vecMul c0)
  · exact (continuous_apply a).comp (c1.matrix_mulVec continuous_const)
def RowKrylovMatrix (q : X (Fv K v) j) : Matrix (Fin j) (Fin j) (Fv K v) := of fun i : Fin j => rw q ᵥ* mt q ^ i.val
def ColumnKrylovMatrix (q : X (Fv K v) j) : Matrix (Fin j) (Fin j) (Fv K v) := of fun i : Fin j => mt q ^ i.val *ᵥ cl q
theorem rowMatrix_act₂ (x : GLv (Fin j) v) (p : X (Fv K v) j) : RowKrylovMatrix (act x p) = RowKrylovMatrix p * x.val := by
  have h1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext i s
  simp only [RowKrylovMatrix, act, rw_mk, matrixPart_mk, Units.conj_pow', vecMul_vecMul, of_apply]
  have : x.val * ((x⁻¹).val * mt p ^ i.val * x.val) = mt p ^ i.val * x.val := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [this, ← vecMul_vecMul]; rfl
theorem Cm_act (x : GLv (Fin j) v) (p : X (Fv K v) j) : ColumnKrylovMatrix (act x p) = ColumnKrylovMatrix p * ((x⁻¹).val)ᵀ := by
  have h1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext i s
  simp only [ColumnKrylovMatrix, act, cl_mk, matrixPart_mk, Units.conj_pow', mulVec_mulVec, of_apply]
  have : (x⁻¹).val * mt p ^ i.val * x.val * (x⁻¹).val = (x⁻¹).val * mt p ^ i.val := by
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [this, ← mulVec_mulVec, ← vecMul_transpose]; rfl
theorem matrixPart_continuous : Continuous (mt : X (Fv K v) j → _) := continuous_matrix fun a b => continuous_apply _
theorem rw_cont : Continuous (rw : X (Fv K v) j → _) := continuous_pi fun a => continuous_apply _
theorem cl_cont : Continuous (cl : X (Fv K v) j → _) := continuous_pi fun a => continuous_apply _
theorem continuous_rowMatrix₂ : Continuous (RowKrylovMatrix : X (Fv K v) j → _) := continuous_matrix fun i k =>
  (continuous_apply k).comp (rw_cont.matrix_vecMul (matrixPart_continuous.pow _))
theorem Cm_cont : Continuous (ColumnKrylovMatrix : X (Fv K v) j → _) := continuous_matrix fun i k =>
  (continuous_apply k).comp ((matrixPart_continuous.pow _).matrix_mulVec cl_cont)
theorem supp_orbit {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) {p : X (Fv K v) j} (hp : Reg p) :
    HasCompactSupport fun x : GLv (Fin j) v => g (act x p) := by
  have u1 : IsUnit (RowKrylovMatrix p).det := hp.1
  have u2 : IsUnit (ColumnKrylovMatrix p).det := hp.2
  let φ₁ : X (Fv K v) j → Matrix (Fin j) (Fin j) (Fv K v) := fun q => (RowKrylovMatrix p)⁻¹ * RowKrylovMatrix q
  let φ₂ : X (Fv K v) j → Matrix (Fin j) (Fin j) (Fv K v) := fun q => ((ColumnKrylovMatrix p)⁻¹ * ColumnKrylovMatrix q)ᵀ
  have c1 : Continuous φ₁ := continuous_const.matrix_mul continuous_rowMatrix₂
  have c2 : Continuous φ₂ := (continuous_const.matrix_mul Cm_cont).matrix_transpose
  have hS : IsCompact (tsupport g) := hg.2
  have hQ : IsCompact ((φ₁ '' tsupport g) ×ˢ (MulOpposite.op '' (φ₂ '' tsupport g))) :=
    (hS.image c1).prod ((hS.image c2).image MulOpposite.continuous_op)
  have hW := Units.isClosedEmbedding_embedProduct.isCompact_preimage hQ
  refine @cs_gen _ _ hasCompactOpenSubgroupBasis_local.toT2Space _ _ hW fun x hx => ?_
  by_contra c
  have hm : act x p ∈ tsupport g := subset_tsupport _ c
  refine hx ⟨⟨act x p, hm, ?_⟩, ⟨φ₂ (act x p), ⟨act x p, hm, rfl⟩, ?_⟩⟩
  · show (RowKrylovMatrix p)⁻¹ * RowKrylovMatrix (act x p) = x.val
    rw [rowMatrix_act₂, ← Matrix.mul_assoc, nonsing_inv_mul _ u1, Matrix.one_mul]
  · show MulOpposite.op (((ColumnKrylovMatrix p)⁻¹ * ColumnKrylovMatrix (act x p))ᵀ) = MulOpposite.op (x⁻¹).val
    rw [Cm_act, ← Matrix.mul_assoc, nonsing_inv_mul _ u2, Matrix.one_mul, transpose_transpose]
theorem continuous_muv (C : UnitaryIdeleCharacterPair K) : Continuous (localDetCharacterRatio C : GLv (Fin j) v → ℂ) := by
  have c : Continuous (GeneralLinearGroup.det : GLv (Fin j) v → _) := by
    have := Continuous.units_map (detMonoidHom : Matrix (Fin j) (Fin j) (Fv K v) →* _) (show Continuous fun x : Matrix (Fin j) (Fin j) (Fv K v) => x.det from continuous_id.matrix_det)
    exact this
  exact (Units.continuous_val.comp (C.c₁.comp ((continuous_localIdeleInclusion v).comp c))).div (Units.continuous_val.comp (C.c₂.comp ((continuous_localIdeleInclusion v).comp c)))
    fun x => Units.ne_zero _
def fI (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) j → ℂ) (p : X (Fv K v) j) (x : GLv (Fin j) v) : ℂ := g (act x p) * localDetCharacterRatio C x
theorem continuous_localOrbitalIntegrand (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (p) : Continuous (fI C g p) :=
  (hg.1.continuous.comp (act_cont' p)).mul (continuous_muv C)
theorem hasCompactSupport_fI (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) {p} (hp : Reg p) : HasCompactSupport (fI C g p) :=
  (supp_orbit hg hp).mul_right
theorem localOrbitalIntegral_eq_integral (C : UnitaryIdeleCharacterPair K) (μ : Measure (GLv (Fin j) v)) (g : X (Fv K v) j → ℂ) (p) : localOrbitalIntegral C μ g p = ∫ x, fI C g p x ∂μ := rfl
theorem localOrbitalIntegral_act (C : UnitaryIdeleCharacterPair K) (μ : Measure (GLv (Fin j) v)) [μ.IsHaarMeasure] (g : X (Fv K v) j → ℂ) (x) (p) :
    localOrbitalIntegral C μ g (act x p) = (localDetCharacterRatio C x)⁻¹ * localOrbitalIntegral C μ g p := by
  have h := integral_mul_left_eq_self (μ := μ) (fI C g p) x
  have e : ∀ y, fI C g p (x * y) = localDetCharacterRatio C x * fI C g (act x p) y := fun y => by
    rw [fI, fI, act_act, muv_map_mul]; ring
  simp only [e, integral_const_mul] at h
  rw [localOrbitalIntegral_eq_integral, localOrbitalIntegral_eq_integral, ← h, inv_mul_cancel_left₀ (muv_ne_zero C x)]
theorem emb_cont : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ : GLv (Fin j) v → GLv (Fin (j + 1)) v) := by
  refine Continuous.units_map _ ?_
  show Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (j + 1))
  unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix
  exact continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const)
theorem sec_gen {H G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [SimpleTraceFormula.LG G']
    {i : H → G'} (hi : Continuous i) {ν : Measure G'} [SFinite ν] {μ' : Measure G'} {μ : Measure H} [μ'.IsHaarMeasure] [μ.IsHaarMeasure]
    (hs : ∀ f : G' → ENNReal, Measurable f → ∫⁻ x, f x ∂μ' = ∫⁻ h, ∫⁻ s, f (i h * s) ∂ν ∂μ)
    {f : G' → ℂ} (hc : Continuous f) (hcs : HasCompactSupport f) :
    ∫ x, f x ∂μ' = ∫ h, ∫ s, f (i h * s) ∂ν ∂μ := by
  let m : H × G' → G' := fun z => i z.1 * z.2
  have hm : Continuous m := (hi.comp continuous_fst).mul continuous_snd
  have hmm : Measurable m := hm.measurable
  have hmap : (μ.prod ν).map m = μ' := Measure.ext_of_lintegral _ fun φ hφ => by
    rw [lintegral_map hφ hmm, lintegral_prod (fun a => φ (m a)) (hφ.comp hmm).aemeasurable, ← hs φ hφ]
  have hI : Integrable f μ' := hc.integrable_of_hasCompactSupport hcs
  have hI2 : Integrable (f ∘ m) (μ.prod ν) := by
    rw [← hmap] at hI
    exact (integrable_map_measure hc.aestronglyMeasurable hmm.aemeasurable).1 hI
  calc ∫ x, f x ∂μ' = ∫ x, f x ∂((μ.prod ν).map m) := by rw [hmap]
    _ = ∫ z, f (m z) ∂(μ.prod ν) := integral_map hmm.aemeasurable hc.aestronglyMeasurable
    _ = _ := integral_prod _ hI2
theorem smul_gen {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ μ₀ : Measure H) [μ.IsHaarMeasure] [μ₀.IsHaarMeasure] :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ f : H → ℂ, ∫ x, f x ∂μ = c * ∫ x, f x ∂μ₀ := by
  have h := Measure.isMulLeftInvariant_eq_smul μ μ₀
  have hp := Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀
  refine ⟨(Measure.haarScalarFactor μ μ₀ : ℝ), by exact_mod_cast hp.ne', fun f => ?_⟩
  conv_lhs => rw [h]
  rw [integral_smul_nnreal_measure]
  simp [NNReal.smul_def]
theorem orbitalIntegral_localDescent (ν : Measure (GLv (Fin (j + 1)) v)) (hν : IsLocalSectionMeasure ν) : ∃ r : ℂ, ∀ (C : UnitaryIdeleCharacterPair K) (d e : (Fv K v)ˣ) (g : X (Fv K v) (j + 1) → ℂ) (q : X (Fv K v) j),
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → Reg q → localOrbitalIntegral C (hK v j) (localDescent C ν d e g) q = r * localOrbitalIntegral C (hK v (j + 1)) g (yd d e q) := by
  obtain ⟨sf, ⟨μ', μ, h1, h2, hs⟩, -⟩ := hν
  obtain ⟨c', n', e'⟩ := smul_gen μ' (hK v (j + 1))
  obtain ⟨c, n, e⟩ := smul_gen μ (hK v j)
  refine ⟨c' / c, fun C d e₀ g q hg hq => ?_⟩
  have hy : Reg (yd d e₀ q) := (regular_borderedPoint_iff _ _ _).2 hq
  have hI := sec_gen emb_cont hs (continuous_localOrbitalIntegrand C hg (yd d e₀ q)) (hasCompactSupport_fI C hg hy)
  have ex : ∀ h : GLv (Fin j) v, ∫ s, fI C g (yd d e₀ q) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h * s) ∂ν = fI C (localDescent C ν d e₀ g) q h := fun h => by
    have : ∀ s, fI C g (yd d e₀ q) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h * s) = localDetCharacterRatio C h * (g (act s (yd d e₀ (act h q))) * localDetCharacterRatio C s) := fun s => by
      rw [fI, ← act_act, act_embed_borderedPoint, muv_map_mul, muv_emb_eq]; ring
    simp only [this, integral_const_mul]
    rw [fI, localDescent, mul_comm]
  simp only [ex] at hI
  rw [e', e] at hI
  rw [localOrbitalIntegral_eq_integral, localOrbitalIntegral_eq_integral]
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast n
  field_simp
  simpa [mul_comm] using hI.symm
end CyclicBaseChange.E.ShellPointAlgebra
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.ShellPointAlgebra
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act d1_act d2_act D1_act D2_act D1_borderedPoint₂ D2_borderedPoint₂ d1_borderedPoint d2_borderedPoint mt_yd_eq_Bk row_borderedPoint column_borderedPoint
  act_embed_borderedPoint stab eq_of_yd_eq reg_iff regular_borderedPoint_iff reg_act AppendLast v_ext emb_eq det_ne)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}

theorem exists_ne_zero_of_localDescent_ne_zero {C : UnitaryIdeleCharacterPair K} {ν : Measure (GLv (Fin (j + 1)) v)} {d e : (Fv K v)ˣ} {g : X (Fv K v) (j + 1) → ℂ} {p : X (Fv K v) j}
    (h : localDescent C ν d e g p ≠ 0) : ∃ s, g (act s (yd d e p)) ≠ 0 := by
  by_contra c
  apply h
  have : ∀ s, g (act s (yd d e p)) * localDetCharacterRatio C s = 0 := fun s => by
    rw [not_not.1 (not_exists.1 c s), zero_mul]
  simp [localDescent, this]
theorem exists_normShell_of_localDescent_ne_zero {C : UnitaryIdeleCharacterPair K} {ν : Measure (GLv (Fin (j + 1)) v)} {d e : (Fv K v)ˣ} {g : X (Fv K v) (j + 1) → ℂ} {p : X (Fv K v) j}
    {L A : Fin (j + 1) → ℝ} (hs : ∀ p, g p ≠ 0 → ∃ l a x, IsInNormShell L A l a ∧ p = act x (nrm l a)) (h : localDescent C ν d e g p ≠ 0) :
    ∃ l a x, IsInNormShell L A l a ∧ act x (nrm l a) = yd d e p ∧ d.val = d1 (nrm l a) ∧ e.val = d2 (nrm l a) := by
  obtain ⟨s, hs'⟩ := exists_ne_zero_of_localDescent_ne_zero h
  obtain ⟨l, a, x, hl, hx⟩ := hs _ hs'
  have e1 : act (x * s⁻¹) (nrm l a) = yd d e p := by
    rw [← act_act, ← hx, act_act, mul_inv_cancel, act_one]
  refine ⟨l, a, x * s⁻¹, hl, e1, ?_, ?_⟩
  · rw [← d1_borderedPoint d e p, ← e1, d1_act]
  · rw [← d2_borderedPoint d e p, ← e1, d2_act]
theorem norm_one' {x : Fv K v} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖x - 1‖ < ‖(1 : Fv K v)‖ := by rwa [norm_one]
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rwa [sub_add_cancel, max_eq_right h1.le, norm_one] at this
theorem norm_a' {ε : ℝ} (h1 : ε < 1) {a' a d : (Fv K v)ˣ} {Ai D : ℝ} (hA : ‖a.val‖ = Ai) (hd : ‖d.val‖ = D)
    (h : ‖(a' * a / d ^ 2).val - 1‖ ≤ ε) : ‖a'.val‖ = D ^ 2 / Ai := by
  have n := norm_one' (h.trans_lt h1)
  have p : ‖a.val‖ ≠ 0 := norm_ne_zero_iff.2 a.ne_zero
  have q : ‖d.val‖ ≠ 0 := norm_ne_zero_iff.2 d.ne_zero
  rw [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, norm_div, norm_mul, norm_pow] at n
  rw [← hA, ← hd]
  field_simp at n ⊢
  linarith
theorem exists_normShell_succ_act (hD : ShD) {C : UnitaryIdeleCharacterPair K} {ν : Measure (GLv (Fin (j + 1)) v)} {d e : (Fv K v)ˣ} {g : X (Fv K v) (j + 1) → ℂ}
    {ε : ℝ} {L A : Fin (j + 1) → ℝ} (hC : IsRapidChain ε L A) (hs : ∀ p, g p ≠ 0 → ∃ l a x, IsInNormShell L A l a ∧ p = act x (nrm l a))
    {p : X (Fv K v) j} (h : localDescent C ν d e g p ≠ 0) :
    ∃ l' a' x, IsInNormShell (fun i : Fin j => L i.succ * A i.succ / A i.castSucc) (fun i => (L 0 * A 0) ^ 2 / A i.castSucc) l' a' ∧ p = act x (nrm l' a') := by
  obtain ⟨l, a, x, hl, hx, h1, h2⟩ := exists_normShell_of_localDescent_ne_zero hs h
  obtain ⟨l', a', hl', ⟨x', hx'⟩, hr1, hr2, hr3⟩ := hD K v j ε L A l a d e hC hl h1 h2
  have hz : act (x'⁻¹ * x) (yd d e (nrm l' a')) = yd d e p := by
    rw [← hx', act_act, mul_inv_cancel_left, hx]
  obtain ⟨h', rfl⟩ := exists_act_of_act_descentPoint_eq d e hz
  refine ⟨l', a', h', fun i => ⟨hl' i, ?_⟩, rfl⟩
  refine norm_a' hC.2.1 (hl i.castSucc).2 ?_ (hr1 i)
  rw [hr3, norm_mul, (hl 0).1, (hl 0).2]
theorem prod_eta {η : (Fv K v)ˣ →* ℂˣ} {ε : ℝ} (hT : IsTrivialNearOne η ε) {a : Fin (j + 1) → (Fv K v)ˣ} {a' : Fin j → (Fv K v)ˣ} {d e : (Fv K v)ˣ}
    (h1 : ∀ i, ‖(a' i * a i.castSucc / d ^ 2).val - 1‖ ≤ ε) (h2 : ‖(e / a (Fin.last j)).val - 1‖ ≤ ε) :
    ∏ i, (η (a i) : ℂ) = (η e : ℂ) * (η d : ℂ) ^ (2 * j) * ∏ i, ((η⁻¹ (a' i) : ℂˣ) : ℂ) := by
  have e1 : η (a (Fin.last j)) = η e := by
    have := hT _ h2
    rw [map_div, div_eq_one] at this
    exact this.symm
  have e2 : ∀ i : Fin j, η (a i.castSucc) = η d ^ 2 * η⁻¹ (a' i) := fun i => by
    have := hT _ (h1 i)
    rw [map_div, map_mul, map_pow, div_eq_one] at this
    rw [MonoidHom.inv_apply, ← this, mul_comm (η (a' i)), mul_inv_cancel_right]
  have e3 : ∏ i, η (a i) = η e * η d ^ (2 * j) * ∏ i, η⁻¹ (a' i) := by
    rw [Fin.prod_univ_castSucc, e1]
    simp only [e2]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    exact mul_comm _ _ |>.trans (by rw [mul_assoc])
  rw [← Units.coe_prod, e3]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod]
theorem localOrbitalIntegral_descent_eq_prod (hU : ShU) {C : UnitaryIdeleCharacterPair K} {η : (Fv K v)ˣ →* ℂˣ} {ε : ℝ} {L A : Fin (j + 1) → ℝ} {κ r : ℂ} {g : X (Fv K v) (j + 1) → ℂ}
    {G' : X (Fv K v) j → ℂ} {d e : (Fv K v)ˣ} (hC : IsRapidChain ε L A) (hT : IsTrivialNearOne η ε)
    (hv : ∀ l a, IsInNormShell L A l a → localOrbitalIntegral C (hK v (j + 1)) g (nrm l a) = κ * ∏ i, (η (a i) : ℂ))
    (hr : ∀ q, Reg q → localOrbitalIntegral C (hK v j) G' q = r * localOrbitalIntegral C (hK v (j + 1)) g (yd d e q))
    (hd : ‖d.val‖ = L 0 * A 0) (he : ‖e.val‖ = A (Fin.last j)) :
    ∃ κ' : ℂ, ∀ l' a', IsInNormShell (fun i : Fin j => L i.succ * A i.succ / A i.castSucc) (fun i => (L 0 * A 0) ^ 2 / A i.castSucc) l' a' →
      localOrbitalIntegral C (hK v j) G' (nrm l' a') = κ' * ∏ i, ((η⁻¹ (a' i) : ℂˣ) : ℂ) := by
  set L' : Fin j → ℝ := fun i => L i.succ * A i.succ / A i.castSucc with hL'
  set A' : Fin j → ℝ := fun i => (L 0 * A 0) ^ 2 / A i.castSucc with hA'
  let R : ℝ := ScaledVandermondeNorm L' A' / ScaledVandermondeNorm L A
  let m : ℂ := if h : ∃ x : GLv (Fin (j + 1)) v, ‖x.val.det‖ = R then (localDetCharacterRatio C h.choose)⁻¹ else 0
  refine ⟨r * m * κ * (η e : ℂ) * (η d : ℂ) ^ (2 * j), fun l' a' hs => ?_⟩
  obtain ⟨l, a, hl, ⟨⟨x, hx⟩, hr1, hr2, hr3⟩⟩ := hU K v j ε L A d e l' a' hC hd he hs
  have hinj : Function.Injective L' := L'_inj hC
  have hy : Reg (nrm l' a') := reg_nrm hinj hs
  have e1 : localOrbitalIntegral C (hK v (j + 1)) g (yd d e (nrm l' a')) = (localDetCharacterRatio C x)⁻¹ * (κ * ∏ i, (η (a i) : ℂ)) := by
    rw [← hx, localOrbitalIntegral_act, hv l a hl]
  have n0 : ScaledVandermondeNorm L A ≠ 0 := by
    rw [← norm_D1 (L_inj hC) hl]
    exact norm_ne_zero_iff.2 (reg_iff.1 (reg_nrm (L_inj hC) hl)).1
  have hdet : ‖x.val.det‖ = R := by
    have h : ‖D1 (act x (nrm l a))‖ = ‖D1 (nrm l a) * x.val.det‖ := by rw [D1_act]
    rw [hx, D1_borderedPoint₂, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_D1 hinj hs, norm_D1 (L_inj hC) hl] at h
    show ‖x.val.det‖ = ScaledVandermondeNorm L' A' / ScaledVandermondeNorm L A
    rw [h, mul_div_cancel_left₀ _ n0]
  have hm : m = (localDetCharacterRatio C x)⁻¹ := by
    have h : ∃ x : GLv (Fin (j + 1)) v, ‖x.val.det‖ = R := ⟨x, hdet⟩
    simp only [m, dif_pos h]
    exact congrArg _ (muv_eq_of_norm_det_eq C (h.choose_spec.trans hdet.symm))
  rw [hr _ hy, e1, prod_eta hT hr1 hr2, ← hm]
  ring
end CyclicBaseChange.E.ShellPointAlgebra
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open ShellPointAlgebra
theorem monomialDescent_of_inputs (hD : ShD) (hU : ShU) (hN : ShN) : MonomialDescent := by
  intro K _ _ v j C η ε L A κ g ν d e hT hC hM hS
  obtain ⟨hg, hs, hv⟩ := hM
  have part1 : localDescent C ν d e g ≠ 0 → ‖d.val‖ = L 0 * A 0 ∧ ‖e.val‖ = A (Fin.last j) := fun h => by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    obtain ⟨l, a, x, hl, hx, h1, h2⟩ := exists_normShell_of_localDescent_ne_zero hs hp
    obtain ⟨n1, n2⟩ := hN K v j ε L A l a hC hl
    exact ⟨by rw [h1, n1], by rw [h2, n2]⟩
  refine ⟨part1, ?_⟩
  have hL := (hS.2.2 C d e g hg).1
  by_cases h0 : localDescent C ν d e g = 0
  · refine ⟨0, hL, fun p hp => ?_, fun l a _ => ?_⟩
    · rw [h0] at hp; exact absurd rfl hp
    · rw [h0, zero_mul]; simp [localOrbitalIntegral]
  · obtain ⟨hd, he⟩ := part1 h0
    obtain ⟨r, hr⟩ := orbitalIntegral_localDescent ν hS
    obtain ⟨κ', hκ⟩ := localOrbitalIntegral_descent_eq_prod hU hC hT hv (fun q hq => hr C d e g q hg hq) hd he
    exact ⟨κ', hL, fun p hp => exists_normShell_succ_act hD hC hs hp, hκ⟩
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace MonomialDataInduction
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem nrm_rigid {L : Fin j → ℝ} (d : IsDistinctPositive L) {l l' : Fin j → Fv K v} {a a'} (h : ∀ i, ‖l i‖ = L i) (h' : ∀ i, ‖l' i‖ = L i)
    {y : GL (Fin j) (Fv K v)} (e : act y (nrm l' a') = nrm l a) : a' = a := by
  have yi : y.val * (y⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e1 : (y⁻¹).val * diagonal l' * y.val = diagonal l := congrArg mt e
  have e2 : (fun i => (a' i).val) ᵥ* y.val = fun i => (a i).val := congrArg rw e
  have e3 : (y⁻¹).val *ᵥ (1 : Fin j → Fv K v) = 1 := congrArg cl e
  have f1 : diagonal l' * y.val = y.val * diagonal l := by
    rw [← e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, yi, Matrix.one_mul]
  have z : ∀ i k, i ≠ k → y.val i k = 0 := fun i k n => by
    have := congrFun (congrFun f1 i) k
    rw [diagonal_mul, mul_diagonal, mul_comm (l' i)] at this
    by_contra c
    exact n (d.1 (by rw [← h' i, ← h k, mul_left_cancel₀ c this]))
  have f3 : y.val *ᵥ (1 : Fin j → Fv K v) = 1 := by
    conv_lhs => rw [← e3, mulVec_mulVec, yi, one_mulVec]
  funext k
  have u : y.val k k = 1 := by
    have := congrFun f3 k
    rw [mulVec, dotProduct, Finset.sum_eq_single k (fun b _ n => by simp [z k b n.symm]) (by simp)] at this
    simpa using this
  have := congrFun e2 k
  rw [vecMul, dotProduct, Finset.sum_eq_single k (fun b _ n => by simp [z b k n]) (by simp), u, mul_one] at this
  exact Units.ext this
theorem exU (hS : StandardModelProperties) (C : UnitaryIdeleCharacterPair K) {η : (Fv K v)ˣ →* ℂˣ} (r : Ram η) (k : ℕ) : ∃ g : X (Fv K v) k → ℂ, IsChainMonomial C η g ∧ IsRegularSplitEquivariant η g ∧
    ∃ O : Set (Fin k → Fv K v), IsOpen O ∧ O.Nonempty ∧ ∀ l ∈ O, Function.Injective l ∧ ∃ r : Fin k → (Fv K v)ˣ,
      ∀ μ : Measure (GLv (Fin k) v), μ.IsHaarMeasure → ∃ c ≠ 0, ∀ a : Fin k → (Fv K v)ˣ,
        localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) = if ∀ i, ‖(a i).val‖ = ‖(r i).val‖ then c * ∏ i, (η (a i / r i) : ℂ) else 0 := by
  obtain ⟨m, m0, hm⟩ := StandardMonomialFunction.ker_small η r.1
  set ε := (SymplecticTransfer.qv v)⁻¹ ^ m with hε
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have e0 : 0 < ε := by positivity
  have e1 : ε < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ q1) m0.ne'
  let x : (Fv K v)ˣ := SymplecticTransfer.unif v ^ m
  have hx : ‖x.val‖ = ε := by simp [x, SymplecticTransfer.norm_unif, hε]
  let L : Fin k → ℝ := fun i => ε ^ (2 * i.val)
  let A : Fin k → ℝ := fun i => (ε ^ i.val)⁻¹
  have pw : ∀ i i' : Fin k, i < i' → ε ^ i'.val ≤ ε * ε ^ i.val := fun i i' h => by
    rw [← pow_succ']; exact pow_le_pow_of_le_one e0.le e1.le h
  have c : IsRapidChain ε L A := ⟨e0, e1, fun i => ⟨by positivity, by positivity⟩, fun i i' h => by
    have la : ∀ i, L i * A i = ε ^ i.val := fun i => by simp only [L, A, two_mul, pow_add]; field_simp
    rw [la, la]
    refine ⟨?_, pw i i' h⟩
    simp only [A]
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact pw i i' h⟩
  have d := dis c
  have S := hS K v k C η L A 1 r.1 d
  have nr : ∀ i : Fin k, ‖((x ^ i.val)⁻¹).val‖ = A i := fun i => by simp [A, hx]
  obtain ⟨κ, κ0, M⟩ := S.2.2.1 fun i => ⟨_, nr i⟩
  rw [mul_one] at M
  refine ⟨_, ⟨ε, L, A, κ, hm, c, M⟩, S.2.1, {l | ∀ i, ‖l i‖ = L i}, ?_, ⟨fun i => (x ^ (2 * i.val)).val, fun i => by simp [L, hx]⟩,
    fun l hl => ⟨fun a b e => d.1 (by rw [← hl a, ← hl b, e]), fun i => (x ^ i.val)⁻¹, fun μ hμ => ?_⟩⟩
  · rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    have : {l : Fin k → Fv K v | ‖l i‖ = L i} = (fun l => l i) ⁻¹' Metric.sphere (0 : Fv K v) (L i) := by ext l; simp
    rw [this]
    exact (continuous_apply i).isOpen_preimage _ (IsUltrametricDist.isOpen_sphere _ (d.2 i).ne')
  obtain ⟨t, t0, ht⟩ := ShellPointAlgebra.smul_gen μ (hK v k)
  refine ⟨t * κ * ∏ i : Fin k, (η (x ^ i.val)⁻¹ : ℂ), mul_ne_zero (mul_ne_zero (by exact_mod_cast t0) κ0)
    (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _), fun a => ?_⟩
  have ps : localOrbitalIntegral C μ (std η L A 1) (nrm l a) = t * localOrbitalIntegral C (hK v k) (std η L A 1) (nrm l a) := ht _
  change localOrbitalIntegral C μ _ (nrm l a) = _
  rw [ps]
  split_ifs with h
  · rw [M.2.2 l a fun i => ⟨hl i, (h i).trans (nr i)⟩, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
    congr 2
    exact Finset.prod_congr rfl fun i _ => by rw [← Units.val_mul, ← map_mul, mul_div_cancel]
  · have : ∀ y, std η L A 1 (act y (nrm l a)) = 0 := fun y => by
      by_contra n
      obtain ⟨l', a', z, s, e⟩ := M.2.1 _ n
      have : act (z * y⁻¹) (nrm l' a') = nrm l a := by
        rw [← RegularOrbitalIntegrals.act_act, ← e, RegularOrbitalIntegrals.act_act, mul_inv_cancel, RegularOrbitalIntegrals.act_one]
      obtain rfl := nrm_rigid d hl (fun i => (s i).1) this
      exact h fun i => (s i).2.trans (nr i).symm
    simp [localOrbitalIntegral, this]
theorem jf0 (C : UnitaryIdeleCharacterPair K) (Δ r) : DeterminantShellIntegral C Δ r (lift (0 : X (Fv K v) j → ℂ)) = 0 := by
  have : lift (0 : X (Fv K v) j → ℂ) = 0 := by funext x; simp [lift]
  have z : ∀ x y : GLv (Fin j) v, Δ (fun a => (0 : YL v j → ℂ) (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ j ᵥ* x.val,
    eL _ j ᵥ* y.val)) = 0 := fun _ _ => map_zero Δ
  simp only [DeterminantShellIntegral, this, z, mul_zero, ite_self, intN, integral_zero, tsum_zero]
theorem step (hM : MonomialEquality) (hS : StandardModelProperties) (hG : StandardModelFourierGaussSum) (hF : FlE) (hD : MonomialDescent) {η : (Fv K v)ˣ →* ℂˣ} (r : Ram η) (j : ℕ) : ∃ R : ℝ, 0 < R ∧
    ∀ (C : UnitaryIdeleCharacterPair K) ε (L A : Fin (j + 1) → ℝ) κ g ν d e, IsTrivialNearOne η ε → IsRapidChain ε L A → IsMonomialOnShell C η L A κ g → IsLocalSectionMeasure ν → ∃ g',
      EqL C (localDescent C ν d e g) g' ∧ IsRegularSplitEquivariant η⁻¹ g' ∧ Inv g' ∧ ∀ c : (Fv K v)ˣ, ∃ κ', IsMonomialOnShell C η (fun i : Fin j => L i.succ * A i.succ / A i.castSucc)
        (fun i => R ^ 2 / (‖c.val‖ ^ 2 * ((L 0 * A 0) ^ 2 / A i.castSucc))) κ' (LocalPartialFourier c.val g') := by
  obtain ⟨R, R0, h⟩ := fourier_monomial_data hM hS hG hF (ram_inv r) j
  refine ⟨R, R0, fun C ε L A κ g ν d e t c m s => ?_⟩
  obtain ⟨κ', m'⟩ := (hD K v j C η ε L A κ g ν d e t c m s).2
  obtain ⟨g', a, b, i, f⟩ := h C _ _ _ _ (dis (isRapidChain_step c one_pos one_pos)) m'
  exact ⟨g', a, b, i, fun c => by
    have e : η⁻¹⁻¹ = η := by ext x; simp
    exact e ▸ (f c).1⟩
theorem mono (hM : MonomialEquality) (hS : StandardModelProperties) (hG : StandardModelFourierGaussSum) (hF : FlE) (hD : MonomialDescent) (hE : JEq) (hR : LocalRecursion) (hN : ShN) (C : UnitaryIdeleCharacterPair K)
    {η : (Fv K v)ˣ →* ℂˣ} (r : Ram η) (j : ℕ) : ∀ L A : Fin j → ℝ, ∃ r₀ : ℝ, ∀ ε κ (g : X (Fv K v) j → ℂ) b Δ, IsTrivialNearOne η ε → IsRapidChain ε L A →
      IsMonomialOnShell C η L A κ g → IsFourfoldUnipotentEquivariant b Δ → ∀ x ≠ r₀, DeterminantShellIntegral C Δ x (lift g) = 0 := by
  induction j with
  | zero =>
    refine fun L A => ⟨1, fun ε κ g b Δ _ _ _ _ x hx => ?_⟩
    simp [DeterminantShellIntegral, intN, hx.symm]
  | succ j ih =>
    intro L A
    obtain ⟨R, R0, st⟩ := step hM hS hG hF hD r j
    obtain ⟨r₀, h⟩ := ih (fun i : Fin j => L i.succ * A i.succ / A i.castSucc)
      fun i => R ^ 2 / ((L 0 * A 0)⁻¹ ^ 2 * ((L 0 * A 0) ^ 2 / A i.castSucc))
    refine ⟨r₀ * A (Fin.last j), fun ε κ g b Δ t c m q x hx => ?_⟩
    obtain ⟨ν, sν, rc⟩ := hR K v j
    have p := c.2.2.1
    have nz : ∀ y, g y ≠ 0 → d1 y ≠ 0 ∧ d2 y ≠ 0 := fun y hy => by
      obtain ⟨l, a, z, s, rfl⟩ := m.2.1 y hy
      obtain ⟨n1, n2⟩ := hN K v j ε L A l a c s
      rw [(d_act _ _).1, (d_act _ _).2, ← norm_pos_iff, ← norm_pos_iff, n1, n2]
      exact ⟨mul_pos (p 0).1 (p 0).2, (p _).2⟩
    obtain ⟨s, σ, Δ', σ1, q', iv, e⟩ := rc C g b Δ m.1 (invertibleSupport_of_isMonomialOnShell (dis c) m) nz q
    rw [e]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases z : localDescent C ν d.1 d.2 g = 0
    · have f0 : LocalPartialFourier (σ * d.1⁻¹).val (0 : X (Fv K v) j → ℂ) = 0 := by simpa using (((hF K v j C 0 0).1 locallyConstantCompactSupport_zero₃).2 (σ * d.1⁻¹)).2.2 0
      rw [z, f0, jf0]
    obtain ⟨n1, n2⟩ := (hD K v j C η ε L A κ g ν d.1 d.2 t c m sν).1 z
    obtain ⟨g', a, -, i, f⟩ := st C ε L A κ g ν d.1 d.2 t c m sν
    obtain ⟨κ', m'⟩ := f (σ * d.1⁻¹)
    have nc : ‖(σ * d.1⁻¹).val‖ = (L 0 * A 0)⁻¹ := by simp [σ1, n1]
    rw [nc] at m'
    rw [(hE K v j C b (Δ' d) _ (q' d)).2 _ _ ((((hF K v j C _ 0).1 a.1).2 _).2.1 (iv _ _)) ((((hF K v j C _ 0).1 a.2.1).2 _).2.1 i)
      (((hF K v j C _ _).2 a).2.2.2.1 _)]
    refine h ε κ' _ b _ t (isRapidChain_step c R0 (inv_pos.2 (mul_pos (p 0).1 (p 0).2))) m' (q' d) _ fun e => hx ?_
    rw [← e, n2, div_mul_cancel₀ _ (p _).2.ne']
end MonomialDataInduction
open MonomialDataInduction in
theorem uLoc_of (hN : ShN) (hM : MonomialEquality) (hS : StandardModelProperties) (hG : StandardModelFourierGaussSum) (hF : FlE) (hU : LocalLiftDuality) (hD : MonomialDescent) (hE : JEq) (hR : LocalRecursion) : ExistsMonomialDataClass := by
  refine ⟨fun K _ _ C v η k g => IsChainMonomial C η g, fun K _ _ C v η r => ⟨fun k _ => exU hS C r k, ?_, ?_, ?_⟩⟩
  · rintro k g ⟨ε, L, A, κ, t, c, m⟩
    refine ⟨m.1, fun y hy => ⟨invertibleSupport_of_isMonomialOnShell (dis c) m y hy, fun k0 => ?_⟩⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0.ne'
    obtain ⟨l, a, z, s, rfl⟩ := m.2.1 y hy
    obtain ⟨n1, n2⟩ := hN K v j ε L A l a c s
    have p := c.2.2.1
    rw [(d_act _ _).1, (d_act _ _).2, ← norm_pos_iff, ← norm_pos_iff, n1, n2]
    exact ⟨mul_pos (p 0).1 (p 0).2, (p _).2⟩
  · rintro j g ν a b ⟨ε, L, A, κ, t, c, m⟩ s
    obtain ⟨R, R0, st⟩ := step hM hS hG hF hD r j
    obtain ⟨g', e, sl, i, f⟩ := st C ε L A κ g ν a b t c m s
    obtain ⟨κ', m'⟩ := f a⁻¹
    exact ⟨g', _, e, sl, ((hF K v j C _ _).2 e).2.2.2.1 _, ((hF K v j C _ 0).1 m'.1).1, ε, _, _, κ', t,
      isRapidChain_step c R0 (norm_pos_iff.2 (a⁻¹).ne_zero), m'⟩
  · rintro k g ⟨ε, L, A, κ, t, c, m⟩
    have iv := invertibleSupport_of_isMonomialOnShell (dis c) m
    obtain ⟨-, u1, u2, u3, u4, u5⟩ := hU K v k C g m.1 iv
    obtain ⟨R, R0, h⟩ := fourier_monomial_data hM hS hG hF r k
    obtain ⟨g', e, -, i, f⟩ := h C L A κ g (dis c) m
    obtain ⟨κ', m'⟩ := (f 1).2 rfl
    have c' := isRapidChain_dual c R0
    have e' := ((hF K v k C _ _).2 (((hF K v k C _ _).2 e).2.2.2.1 1)).2.2.2.2 ((((hF K v k C _ 0).1 e.1).2 1).2.1 iv)
      ((((hF K v k C _ 0).1 e.2.1).2 1).2.1 i)
    have e'' := ((hF K v k C.dual _ _).2 u5).2.1 _ e'
    refine ⟨u1, ⟨_, e'', ε, _, _, κ', isTrivialNearOne_inv t, c', m'⟩, fun _ => ⟨?_, ?_⟩⟩
    · obtain ⟨r₀, h⟩ := mono hM hS hG hF hD hE hR hN C r k L A
      exact ⟨r₀, fun b Δ q x hx => h ε κ g b Δ t c m q x hx⟩
    · obtain ⟨r₀, h⟩ := mono hM hS hG hF hD hE hR hN C.dual (ram_inv r) k _ _
      refine ⟨r₀, fun b Δ q x hx => ?_⟩
      change DeterminantShellIntegral C.dual Δ x _ = 0
      rw [(hE K v k C.dual b Δ x q).1 _ u2 u3, (hE K v k C.dual b Δ x q).2 _ _ u4 (invertibleSupport_of_isMonomialOnShell (dis c') m') e'']
      exact h ε κ' _ b Δ (isTrivialNearOne_inv t) c' m' q x hx
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
section gen
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]
theorem locConstCompactSupport_of_isCompact {f : A → ℂ} (h : IsLocallyConstant f) {W : Set A} (hW : IsCompact W) (e : ∀ x, f x ≠ 0 → x ∈ W) : IsLocallyConstantCompactSupport₂ f :=
  ⟨h, HasCompactSupport.intro hW fun x hx => by_contra fun c => hx (e x c)⟩
theorem locallyConstantCompact_comp {f : B → ℂ} (h : IsLocallyConstantCompactSupport₂ f) {e : A → B} (he : Continuous e) (r : B → A)
    (hr : ContinuousOn r (Function.support f)) (hi : ∀ x, f (e x) ≠ 0 → r (e x) = x) : IsLocallyConstantCompactSupport₂ fun x => f (e x) :=
  locConstCompactSupport_of_isCompact (h.1.comp_continuous he) ((supp_cpt h).image_of_continuousOn hr) fun x hx => ⟨e x, hx, hi x hx⟩
theorem locallyConstantCompact_mul {f g : A → ℂ} (hg : IsLocallyConstant g) (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ fun x => g x * f x :=
  ⟨hg.mul h.1, h.2.mul_left⟩
theorem lc_mul {f g : A → ℂ} (h : IsLocallyConstant f) (hg : ∀ x, f x ≠ 0 → ∀ᶠ y in 𝓝 x, g y = g x) :
    IsLocallyConstant fun x => g x * f x := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  by_cases c : f x = 0
  · filter_upwards [h.eventually_eq x] with y hy; rw [hy, c, mul_zero, mul_zero]
  · filter_upwards [h.eventually_eq x, hg x c] with y hy hy'; rw [hy, hy']
theorem fam_lc {f : B × A → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstant fun b a => f (b, a) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun b => (slice h b).mono fun _ e => funext e
variable [MeasurableSpace B] [OpensMeasurableSpace B] (ν : Measure B) [IsFiniteMeasureOnCompacts ν]
theorem swap_int {f : B × A → ℂ} (h : IsLocallyConstantCompactSupport₂ f) (l : (A → ℂ) →ₗ[ℂ] ℂ) :
    l (fun a => ∫ b, f (b, a) ∂ν) = ∫ b, l (fun a => f (b, a)) ∂ν := by
  obtain ⟨z, hz⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ex_int' (fam_lc h) (HasCompactSupport.intro ((supp_cpt h).image continuous_fst)
    fun b hb => funext fun a => by_contra fun c => hb ⟨(b, a), c, rfl⟩) ν
  rw [← hz]; congr 1; funext a; exact (hz (LinearMap.proj a)).symm
theorem locallyConstantCompact_integral {f : B × A → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ fun a => ∫ b, f (b, a) ∂ν := by
  have h' : IsLocallyConstantCompactSupport₂ fun p : A × B => f p.swap := locallyConstantCompact_comp h continuous_swap Prod.swap continuous_swap.continuousOn fun _ _ => rfl
  refine locConstCompactSupport_of_isCompact ((fam_lc h').comp fun g => ∫ b, g b ∂ν) ((supp_cpt h).image continuous_snd) fun a ha => ?_
  by_contra c
  exact ha (by rw [show (fun b => f (b, a)) = fun _ => 0 from funext fun b => by_contra fun d => c ⟨(b, a), d, rfl⟩]; simp)
theorem span_int {f : B × A → ℂ} (h : IsLocallyConstantCompactSupport₂ f) (M : Submodule ℂ (A → ℂ)) (e : ∀ b, (fun a => f (b, a)) ∈ M) :
    (fun a => ∫ b, f (b, a) ∂ν) ∈ M := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  rw [swap_int ν h l]
  simp only [(Submodule.mem_dualAnnihilator l).1 hl _ (e _), integral_zero]
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def cO (b : LocalCoordinateSpace v n) : ℂ := if ‖b‖ ≤ 1 then 1 else 0
theorem isLocallyConstant_unitBallIndicator : IsLocallyConstant (cO : LocalCoordinateSpace v n → ℂ) := by
  have : IsClopen (Metric.closedBall (0 : LocalCoordinateSpace v n) 1) := IsUltrametricDist.isClopen_closedBall _ one_ne_zero
  have h := (LocallyConstant.charFn ℂ this).isLocallyConstant
  convert h using 1
  funext b; simp [cO, LocallyConstant.coe_charFn, Set.indicator]
theorem norm_le_one_of_unitBallIndicator_ne_zero {b : LocalCoordinateSpace v n} (h : cO b ≠ 0) : ‖b‖ ≤ 1 := by_contra fun c => h (if_neg c)
theorem integral_unitBallIndicator : ∫ b, cO b ∂SymplecticTransfer.integralVectorHaar n v = 1 := by
  have := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_ball (v := v) (n := n) 0
  rw [← integral_indicator (isClosed_le continuous_norm continuous_const).measurableSet] at this
  simpa [cO, Set.indicator] using this
structure StabiliserCharacterData (A : Type) [TopologicalSpace A] (v : Pl K) (n : ℕ) where
  β : A → LocalCoordinateSpace v n
  s : A → LocalCoordinateSpace v n → A
  χ : LocalCoordinateSpace v n → ℂ
  cβ : Continuous β
  cs : Continuous fun p : A × LocalCoordinateSpace v n => s p.1 p.2
  e1 : ∀ a b, β (s a b) = b
  e2 : ∀ a b b', s (s a b) b' = s a b'
  e3 : ∀ a, s a (β a) = a
  lc : IsLocallyConstant χ
  ad : ∀ a b, χ (a + b) = χ a * χ b
variable {A : Type} [TopologicalSpace A] [T2Space A] (c : StabiliserCharacterData A v n)
def StabiliserCharacterData.R (f : A → ℂ) (a : A) : ℂ := cO (c.β a) * c.χ (-c.β a) * ∫ b, c.χ b * f (c.s a b) ∂SymplecticTransfer.integralVectorHaar n v
theorem StabiliserCharacterData.fac (Λ : (A → ℂ) →ₗ[ℂ] ℂ) (h : ∀ f, IsLocallyConstantCompactSupport₂ f → ∀ b, Λ (fun a => f (c.s a (c.β a - b))) = c.χ b * Λ f)
    {f : A → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (c.R f) ∧ Λ f = Λ (c.R f) := by
  have cβ := c.cβ
  have h1 : IsLocallyConstantCompactSupport₂ fun p : LocalCoordinateSpace v n × A => cO (c.β p.2 - p.1) * f p.2 := by
    refine locConstCompactSupport_of_isCompact ((isLocallyConstant_unitBallIndicator.comp_continuous (by fun_prop)).mul (hf.1.comp_continuous continuous_snd))
      (((isCompact_closedBall (0 : LocalCoordinateSpace v n) 1).prod (supp_cpt hf)).image
        (f := fun p => (c.β p.2 - p.1, p.2)) (by fun_prop)) fun p hp => ⟨(c.β p.2 - p.1, p.2), ⟨?_, right_ne_zero_of_mul hp⟩, by simp⟩
    simpa using norm_le_one_of_unitBallIndicator_ne_zero (left_ne_zero_of_mul hp)
  have cs : ∀ {g : LocalCoordinateSpace v n × A → LocalCoordinateSpace v n}, Continuous g → Continuous fun p : LocalCoordinateSpace v n × A => (p.1, c.s p.2 (g p)) :=
    fun hg => continuous_fst.prodMk (c.cs.comp (continuous_snd.prodMk hg))
  have h2 := locallyConstantCompact_comp h1 (cs (g := fun p => c.β p.2 + p.1) (by fun_prop)) _
    (cs (g := fun p => c.β p.2 - p.1) (by fun_prop)).continuousOn (fun p _ => by simp [c.e1, c.e2, c.e3])
  simp only [c.e1, add_sub_cancel_right] at h2
  have h3 := locallyConstantCompact_mul (c.lc.comp_continuous continuous_fst) h2
  have e : c.R f = fun a => ∫ b, c.χ b * (cO (c.β a) * f (c.s a (c.β a + b))) ∂SymplecticTransfer.integralVectorHaar n v := funext fun a => by
    rw [StabiliserCharacterData.R, ← integral_add_left_eq_self _ (c.β a), ← integral_const_mul]
    congr 1; funext b
    have := c.ad (-c.β a) (c.β a + b)
    rw [neg_add_cancel_left] at this
    rw [this]; ring
  refine ⟨e ▸ locallyConstantCompact_integral _ h3, ?_⟩
  have e0 : f = fun a => ∫ b, cO (c.β a - b) * f a ∂SymplecticTransfer.integralVectorHaar n v := funext fun a => by
    rw [integral_mul_const, integral_sub_left_eq_self cO, integral_unitBallIndicator, one_mul]
  rw [e]
  refine (congrArg Λ e0).trans ((swap_int _ h1 Λ).trans (Eq.trans ?_ (swap_int _ h3 Λ).symm))
  congr 1; funext b
  have := h _ (sl h2 b) b
  simp only [c.e1, c.e2, sub_add_cancel, c.e3] at this
  rw [this, ← smul_eq_mul, ← map_smul]; rfl
end CyclicBaseChange.E.DescendedLocalForm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescentStabiliserContinuity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection RegularOrbitalIntegrals DescendedLocalForm
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
instance scG (n : ℕ) : SecondCountableTopology (GLv (Fin n) v) := (ShellPointAlgebra.hasCompactOpenSubgroupBasis_local (n := n) (v := v)).toSecondCountableTopology
instance lcG (n : ℕ) : LocallyCompactSpace (GLv (Fin n) v) := (ShellPointAlgebra.hasCompactOpenSubgroupBasis_local (n := n) (v := v)).toLocallyCompactSpace
set_option synthInstance.maxHeartbeats 400000 in
instance omG (m n : ℕ) : OpensMeasurableSpace (GLv (Fin m) v × GLv (Fin n) v) := Prod.opensMeasurableSpace
set_option synthInstance.maxHeartbeats 400000 in
instance sfK (n : ℕ) : SFinite (hK v n) := by
  haveI : SigmaCompactSpace (GLv (Fin n) v) := inferInstance
  haveI : SigmaFinite (hK v n) := Measure.IsHaarMeasure.sigmaFinite _
  infer_instance
abbrev em (h : GLv (Fin j) v) : GLv (Fin (j + 1)) v := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h
theorem det_B {A : Type} [CommRing A] (T : Matrix (Fin j) (Fin j) A) (c d) : (BorderedMatrix₄ T c 0 d).det = d * T.det := by
  rw [← det_transpose, transpose_Bk, det_Bk_zero_column, det_transpose]
def PS (y : GLv (Fin (j + 1)) v) : Prop := ∃ c d, y.val = BorderedMatrix₄ 1 c 0 d
def S (v : Pl K) (j : ℕ) : Set (GLv (Fin (j + 1)) v) := {x | ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)), PS (x * k)}
theorem corner_ne_zero_of_eq_block {y : GLv (Fin (j + 1)) v} {c d} (h : y.val = BorderedMatrix₄ 1 c 0 d) : d ≠ 0 := fun e => by
  have := det_ne y
  rw [h, det_B, e, zero_mul] at this
  exact this rfl
theorem integral_block_of_integral {T : Matrix (Fin j) (Fin j) (Fv K v)} (h : SymplecticTransfer.IsIntegralMatrix₃ v T) : SymplecticTransfer.IsIntegralMatrix₃ v (BorderedMatrix₄ T 0 0 1) := fun a b => by
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => simp
    | cast b => simp
  | cast a => induction b using Fin.lastCases with
    | last => simp
    | cast b => simpa using h a b
theorem em_K {h : GLv (Fin j) v} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) : em h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) := by
  obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hh
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨by rw [emb_eq]; exact integral_block_of_integral a, by rw [emb_inv]; exact integral_block_of_integral b⟩
theorem S_right {x k} (hx : x ∈ S v j) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))) : x * k ∈ S v j := by
  obtain ⟨k', hk', e⟩ := hx
  exact ⟨k⁻¹ * k', mul_mem (inv_mem hk) hk', by simpa [mul_assoc] using e⟩
theorem S_open : IsOpen (S v j) := isOpen_iff_mem_nhds.2 fun x hx => by
  have : {y | x⁻¹ * y ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))} ∈ 𝓝 x :=
    (SymplecticTransfer.integralGLSubgroup_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [one_mem])
  filter_upwards [this] with y hy
  simpa using S_right hx hy
theorem S_left {h : GLv (Fin j) v} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) {s} (hs : s ∈ S v j) : em h * s ∈ S v j := by
  obtain ⟨k, hk, c, d, e⟩ := hs
  refine ⟨k * (em h)⁻¹, mul_mem hk (inv_mem (em_K hh)), h.val *ᵥ c, d, ?_⟩
  have : em h * s * (k * (em h)⁻¹) = em h * (s * k) * (em h)⁻¹ := by group
  rw [this, Units.val_mul, Units.val_mul, e, emb_eq, emb_inv, borderedMatrix_mul₂, borderedMatrix_mul₂]
  have h1 : h.val * (h⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp [h1]
theorem aux {y y' m : GLv (Fin (j + 1)) v} {h : GLv (Fin j) v} (hy : PS y) (hy' : PS y') (hm : m ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)))
    (e : y' * m = em h * y) : SymplecticTransfer.IsIntegralMatrix₃ v h.val := by
  obtain ⟨c, d, ey⟩ := hy
  obtain ⟨c', d', ey'⟩ := hy'
  have hd := corner_ne_zero_of_eq_block ey'
  have E := congrArg Units.val e
  rw [Units.val_mul, Units.val_mul, ey, ey', emb_eq, eq_Bk_of_blocks m.val, borderedMatrix_mul₂, borderedMatrix_mul₂] at E
  have r0 : ∀ b : Fin j, m.val (Fin.last j) b.castSucc = 0 := fun b => by
    have := congrFun (congrFun E (Fin.last j)) b.castSucc
    simpa [hd] using this
  have : ∀ a b : Fin j, h.val a b = m.val a.castSucc b.castSucc := fun a b => by
    have := congrFun (congrFun E a.castSucc) b.castSucc
    simpa [vecMulVec_apply, r0] using this.symm
  intro a b
  rw [this]
  exact (SymplecticTransfer.mem_integralGLSubgroup.1 hm).1 _ _
theorem S_uniq {h : GLv (Fin j) v} {s} (hs : s ∈ S v j) (hs' : em h * s ∈ S v j) : h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j) := by
  obtain ⟨k, hk, e⟩ := hs
  obtain ⟨k', hk', e'⟩ := hs'
  have m1 : (em h * s * k') * (k'⁻¹ * k) = em h * (s * k) := by group
  have m2 : (s * k) * (k⁻¹ * k') = em h⁻¹ * (em h * s * k') := by
    rw [show em h⁻¹ = (em h)⁻¹ from map_inv _ _]; group
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨aux e e' (mul_mem (inv_mem hk') hk) m1, aux e' e (mul_mem (inv_mem hk) hk') m2⟩
theorem one_S : (1 : GLv (Fin (j + 1)) v) ∈ S v j := ⟨1, one_mem _, 0, 1, by simp [one_eq_borderedMatrix]⟩
theorem em_K' {h : GLv (Fin j) v} (hh : em h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))) : h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j) :=
  S_uniq one_S (by simpa using S_right one_S hh)
theorem S_all (x : GLv (Fin (j + 1)) v) : ∃ h, ∃ s ∈ S v j, x = em h * s := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL x
  set b := u * SymplecticTransfer.tμ _ v μ with hb
  have row : ∀ y : Fin j, b.val (Fin.last j) y.castSucc = 0 := fun y => by
    have e0 : y.castSucc ≠ Fin.last j := (Fin.castSucc_lt_last y).ne
    rw [hb, Units.val_mul]
    show (u.val * diagonal _ : Matrix _ _ _) _ _ = 0
    rw [Matrix.mul_diagonal, hu _ _ (Fin.le_last _), one_apply_ne e0.symm, zero_mul]
  obtain ⟨A, c, dd, eb⟩ : ∃ A c dd, b.val = BorderedMatrix₄ A c 0 dd := ⟨_, _, _, (eq_Bk_of_blocks b.val).trans (by congr 1; funext y; exact row y)⟩
  have hA : A.det ≠ 0 := fun z => det_ne b (by rw [eb, det_B, z, mul_zero])
  let h : GLv (Fin j) v := GeneralLinearGroup.mkOfDetNeZero A hA
  have hv : h.val = A := rfl
  refine ⟨h, (em h)⁻¹ * x, ⟨k⁻¹, inv_mem hk, (h⁻¹).val *ᵥ c, dd, ?_⟩, by group⟩
  have h2 : (h⁻¹).val * h.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have : (em h)⁻¹ * x * k⁻¹ = (em h)⁻¹ * b := by rw [e]; group
  rw [this, Units.val_mul, eb, emb_inv, borderedMatrix_mul₂]
  rw [hv] at h2
  rw [h2]; simp
theorem S_clopen : IsClopen (S v j) := by
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, S_open⟩
  obtain ⟨h, s, hs, e⟩ := S_all x
  have hh : h ∉ SymplecticTransfer.IntegralGLSubgroup v (Fin j) := fun c => hx (e ▸ S_left c hs)
  have : {y | (em h)⁻¹ * y ∈ S v j} ∈ 𝓝 x :=
    (S_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa [e] using hs)
  filter_upwards [this] with y hy c
  exact hh (S_uniq hy (by simpa using c))
abbrev nu (v : Pl K) (j : ℕ) : Measure (GLv (Fin (j + 1)) v) := (hK v (j + 1)).restrict (S v j)
theorem meas_E (x : GLv (Fin (j + 1)) v) : hK v j {h | (em h)⁻¹ * x ∈ S v j} = 1 := by
  obtain ⟨h₀, s, hs, e⟩ := S_all x
  have key : ∀ h : GLv (Fin j) v, (em h)⁻¹ * x = em (h⁻¹ * h₀) * s := fun h => by
    rw [e, show em (h⁻¹ * h₀) = (em h)⁻¹ * em h₀ from by rw [← map_inv, ← map_mul], mul_assoc]
  have : {h | (em h)⁻¹ * x ∈ S v j} = (fun h => h₀⁻¹ * h) ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set _) := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_preimage, key, SetLike.mem_coe]
    constructor
    · intro c
      simpa using inv_mem (S_uniq hs c)
    · intro c
      exact S_left (by simpa using inv_mem c) hs
  rw [this, measure_preimage_mul, SymplecticTransfer.haarGL_K]
theorem sec (f : GLv (Fin (j + 1)) v → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂hK v (j + 1) = ∫⁻ h, ∫⁻ s, f (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h * s) ∂nu v j ∂hK v j := by
  let O : Set (GLv (Fin j) v × GLv (Fin (j + 1)) v) := {z | (em z.1)⁻¹ * z.2 ∈ S v j}
  have hO : IsOpen O := S_open.preimage (((ShellPointAlgebra.emb_cont.comp continuous_fst).inv).mul continuous_snd)
  let φ : GLv (Fin j) v → GLv (Fin (j + 1)) v → ℝ≥0∞ := fun h x => O.indicator (fun z => f z.2) (h, x)
  have hφ : Measurable (Function.uncurry φ) := (hf.comp measurable_snd).indicator hO.measurableSet
  have h1 : ∀ h, ∫⁻ s, f (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h * s) ∂nu v j = ∫⁻ x, φ h x ∂hK v (j + 1) := fun h => by
    rw [← lintegral_indicator S_open.measurableSet, ← lintegral_mul_left_eq_self (φ h) (em h)]
    congr 1; funext s
    simp [φ, O, Set.indicator]
  have h2 : ∀ x, ∫⁻ h, φ h x ∂hK v j = f x := fun x => by
    have hE : MeasurableSet {h | (em h)⁻¹ * x ∈ S v j} :=
      (S_open.preimage (((ShellPointAlgebra.emb_cont).inv).mul continuous_const)).measurableSet
    have : (fun h => φ h x) = {h | (em h)⁻¹ * x ∈ S v j}.indicator fun _ => f x := by
      funext h; simp [φ, O, Set.indicator]
    rw [this, lintegral_indicator_const hE, meas_E, mul_one]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hφ.aemeasurable]
  simp_rw [h2]
end CyclicBaseChange.E.DescentStabiliserContinuity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescentStabiliserContinuity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection RegularOrbitalIntegrals DescendedLocalForm
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
def IsNormalFormPoint (p : X (Fv K v) (j + 1)) : Prop := rw p = AppendLast 0 1 ∧ ∃ d, cl p = AppendLast 0 d
def T (p : X (Fv K v) (j + 1)) : Set (GLv (Fin (j + 1)) v) := {s | s ∈ S v j ∧ IsNormalFormPoint (act s⁻¹ p)}
def R (p : X (Fv K v) (j + 1)) : Set (GLv (Fin (j + 1)) v) := {s | ∃ t ∈ T p, s * t⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))}
theorem lastVector_eq_smul (d : Fv K v) : (AppendLast 0 d : Fin (j + 1) → Fv K v) = d • AppendLast 0 1 := v_ext (by simp) (by simp)
theorem secondInvariant_of_row_col_eq {q : X (Fv K v) (j + 1)} {d} (h1 : rw q = AppendLast 0 1) (h2 : cl q = AppendLast 0 d) : d2 q = d := by
  rw [d2, h1, h2, dot_Vc]; simp
theorem Np_act_em (h : GLv (Fin j) v) {q : X (Fv K v) (j + 1)} (hq : IsNormalFormPoint q) : IsNormalFormPoint (act (em h) q) := by
  obtain ⟨r, d, e⟩ := hq
  refine ⟨?_, d, ?_⟩
  · rw [act, rw_mk, r, emb_eq, appendLast_vecMul_borderedMatrix]; simp
  · rw [act, cl_mk, e, emb_inv, Bk_mulVec_Vc]; simp
theorem exists_eq_em_of_Np_act {q : X (Fv K v) (j + 1)} {y : GLv (Fin (j + 1)) v} (hq : IsNormalFormPoint q) (hd : d2 q ≠ 0) (hy : IsNormalFormPoint (act y q)) :
    ∃ h, y = em h := by
  obtain ⟨r, d, e⟩ := hq
  obtain ⟨r', d', e'⟩ := hy
  have x1 : d2 q = d := secondInvariant_of_row_col_eq r e
  have x2 : d2 q = d' := by rw [← d2_act y]; exact secondInvariant_of_row_col_eq r' e'
  have hd0 : d ≠ 0 := x1 ▸ hd
  have hr : AppendLast 0 1 ᵥ* y.val = AppendLast 0 1 := by
    have h0 : rw q ᵥ* y.val = AppendLast 0 1 := r'
    rwa [r] at h0
  have e2 : (y⁻¹).val *ᵥ AppendLast 0 d = AppendLast 0 d := by
    have : (y⁻¹).val *ᵥ cl q = AppendLast 0 d' := e'
    rw [e, ← x2, x1] at this; exact this
  have hc : y.val *ᵥ AppendLast 0 1 = AppendLast 0 1 := by
    have h3 : y.val * (y⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have : y.val *ᵥ AppendLast 0 d = AppendLast 0 d := by
      conv_lhs => rw [← e2, mulVec_mulVec, h3, one_mulVec]
    rw [lastVector_eq_smul d, mulVec_smul] at this
    exact smul_right_injective _ hd0 this
  exact stab y hr hc
theorem T_ne {p : X (Fv K v) (j + 1)} (h : d2 p ≠ 0) : (T p).Nonempty := by
  obtain ⟨x, h1, h2⟩ := exists_x (v := rw p) (w := cl p) h rfl
  obtain ⟨a, s, hs, e⟩ := S_all x⁻¹
  refine ⟨s, hs, ?_⟩
  have : s⁻¹ = x * em a := by
    have e2 : s = (em a)⁻¹ * x⁻¹ := by rw [e]; group
    rw [e2]; group
  rw [this, ← act_act]
  exact Np_act_em a ⟨h1, _, h2⟩
theorem T_uniq {p : X (Fv K v) (j + 1)} {t t'} (hd : d2 p ≠ 0) (ht : t ∈ T p) (ht' : t' ∈ T p) :
    t * t'⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) := by
  have e0 : act (t * t'⁻¹) (act t⁻¹ p) = act t'⁻¹ p := by rw [act_act]; simp
  obtain ⟨h, e⟩ := exists_eq_em_of_Np_act ht.2 (by rwa [d2_act]) (e0 ▸ ht'.2)
  have : t = em h * t' := by rw [← e]; group
  rw [e]
  exact em_K (S_uniq ht'.1 (this ▸ ht.1))
theorem R_iff {p : X (Fv K v) (j + 1)} {t} (hd : d2 p ≠ 0) (ht : t ∈ T p) (s) : s ∈ R p ↔ s * t⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) := by
  constructor
  · rintro ⟨t', ht', e⟩
    have : s * t⁻¹ = (s * t'⁻¹) * (t' * t⁻¹) := by group
    rw [this]; exact mul_mem e (T_uniq hd ht' ht)
  · exact fun e => ⟨t, ht, e⟩
def km (q : X (Fv K v) (j + 1)) : Matrix (Fin (j + 1)) (Fin (j + 1)) (Fv K v) :=
  BorderedMatrix₄ 1 (fun i => -(cl q i.castSucc / cl q (Fin.last j))) (fun i => rw q i.castSucc) (rw q (Fin.last j))
def kp (q : X (Fv K v) (j + 1)) : GLv (Fin (j + 1)) v := if h : (km q).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1
theorem kp_val_eq_km {q : X (Fv K v) (j + 1)} (h : (km q).det ≠ 0) : (kp q).val = km q := by rw [kp, dif_pos h]; rfl
theorem Np_act_kp_inv {q : X (Fv K v) (j + 1)} (hl : cl q (Fin.last j) ≠ 0) (hd : (km q).det ≠ 0) : IsNormalFormPoint (act (kp q)⁻¹ q) := by
  have hv := kp_val_eq_km hd
  have h3 : (kp q).val * ((kp q)⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hr : rw q = AppendLast 0 1 ᵥ* (kp q).val := by
    rw [hv, km, appendLast_vecMul_borderedMatrix]
    refine v_ext (fun x => ?_) ?_ <;> simp
  refine ⟨?_, rw q ⬝ᵥ cl q, ?_⟩
  · show rw q ᵥ* ((kp q)⁻¹).val = _
    rw [hr, vecMul_vecMul, h3, vecMul_one]
  · show (((kp q)⁻¹)⁻¹).val *ᵥ cl q = AppendLast 0 (rw q ⬝ᵥ cl q)
    rw [inv_inv, hv]
    conv_lhs => rw [Vc_eta (cl q)]
    rw [km, Bk_mulVec_Vc]
    refine v_ext (fun x => ?_) ?_
    · simp; field_simp; ring
    · simp [dotProduct, Fin.sum_univ_castSucc]
theorem continuousOn_km : ContinuousOn (km (v := v) (j := j)) {q | cl q (Fin.last j) ≠ 0} := by
  have c1 : ∀ i, Continuous fun q : X (Fv K v) (j + 1) => cl q i := fun i => (continuous_apply i).comp ccl
  have c2 : ∀ i, Continuous fun q : X (Fv K v) (j + 1) => rw q i := fun i => (continuous_apply i).comp continuous_rowPart
  refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => simpa [km] using (c2 _).continuousOn
    | cast b => simpa [km] using (c2 _).continuousOn
  | cast a => induction b using Fin.lastCases with
    | last =>
      simp only [km, Bk_castSucc_last]
      exact (((c1 _).continuousOn).div (c1 _).continuousOn fun q hq => hq).neg
    | cast b => simp only [km, Bk_castSucc_castSucc]; exact continuousOn_const
theorem continuousAt_and_eventually_ne_zero {q₀ : X (Fv K v) (j + 1)} (h1 : cl q₀ (Fin.last j) ≠ 0) (h2 : (km q₀).det ≠ 0) :
    ContinuousAt kp q₀ ∧ ∀ᶠ q in 𝓝 q₀, cl q (Fin.last j) ≠ 0 ∧ (km q).det ≠ 0 := by
  have o1 : IsOpen {q : X (Fv K v) (j + 1) | cl q (Fin.last j) ≠ 0} :=
    isOpen_ne_fun ((continuous_apply _).comp ccl) continuous_const
  have o2 : IsOpen {M : Matrix (Fin (j + 1)) (Fin (j + 1)) (Fv K v) | M.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  have hQ := continuousOn_km.isOpen_inter_preimage o1 o2
  set Q := {q : X (Fv K v) (j + 1) | cl q (Fin.last j) ≠ 0} ∩ km ⁻¹' {M | M.det ≠ 0} with hQd
  have hm : q₀ ∈ Q := ⟨h1, h2⟩
  refine ⟨ContinuousOn.continuousAt ?_ (hQ.mem_nhds hm), Filter.mem_of_superset (hQ.mem_nhds hm) fun q h => ⟨h.1, h.2⟩⟩
  have kc : Continuous fun p : Q => km p.1 :=
    continuousOn_iff_continuous_restrict.1 (continuousOn_km.mono Set.inter_subset_left)
  rw [continuousOn_iff_continuous_domRestrict]
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ Set.domRestrict Q (kp (v := v) (j := j))) = fun p => km p.1 := funext fun p => kp_val_eq_km p.2.2
    rw [this]; exact kc
  · have : (fun p => ((Set.domRestrict Q (kp (v := v) (j := j)) p)⁻¹).val) =
        fun p : Q => ((km p.1).det)⁻¹ • (km p.1).adjugate := funext fun p => by
      rw [Set.domRestrict_apply, Matrix.coe_units_inv, kp_val_eq_km p.2.2, Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (kc.matrix_det.inv₀ fun p => p.2.2).smul kc.matrix_adjugate
theorem near {q₀ : X (Fv K v) (j + 1)} (hq : IsNormalFormPoint q₀) (hd : d2 q₀ ≠ 0) {U : Set (GLv (Fin (j + 1)) v)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ q in 𝓝 q₀, ∃ κ ∈ U, IsNormalFormPoint (act κ⁻¹ q) := by
  obtain ⟨r, d, e⟩ := hq
  have x1 : d2 q₀ = d := secondInvariant_of_row_col_eq r e
  have hd0 : d ≠ 0 := x1 ▸ hd
  have h1 : cl q₀ (Fin.last j) ≠ 0 := by rw [e]; simpa using hd0
  have hk : km q₀ = 1 := by
    rw [km, r, e, one_eq_borderedMatrix]
    congr 1 <;> (try funext i) <;> simp
  have h2 : (km q₀).det ≠ 0 := by rw [hk]; simp
  have hp : kp q₀ = 1 := Units.ext (by rw [kp_val_eq_km h2, hk]; rfl)
  obtain ⟨c, ev⟩ := continuousAt_and_eventually_ne_zero h1 h2
  have : ∀ᶠ q in 𝓝 q₀, kp q ∈ U := c.eventually_mem (hp ▸ hU)
  filter_upwards [this, ev] with q a b
  exact ⟨_, a, Np_act_kp_inv b.1 b.2⟩
theorem cd2 : Continuous (d2 : X (Fv K v) (j + 1) → _) := continuous_rowPart.dotProduct ccl
theorem Rev {p₀ : X (Fv K v) (j + 1)} (hd : d2 p₀ ≠ 0) : ∃ t₀, ∀ᶠ p in 𝓝 p₀, ∀ s, s ∈ R p ↔ s * t₀⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) := by
  obtain ⟨t₀, ht⟩ := T_ne hd
  refine ⟨t₀, ?_⟩
  have hU : (SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) : Set (GLv (Fin (j + 1)) v)) ∩ {κ | t₀⁻¹ * κ * t₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))} ∈ 𝓝 1 :=
    (SymplecticTransfer.integralGLSubgroup_open.inter (SymplecticTransfer.integralGLSubgroup_open.preimage ((continuous_const.mul continuous_id).mul continuous_const))).mem_nhds
      ⟨one_mem _, by simp [one_mem]⟩
  have e1 := near ht.2 (by rwa [d2_act]) hU
  have c0 : Tendsto (fun p => act t₀⁻¹ p) (𝓝 p₀) (𝓝 (act t₀⁻¹ p₀)) :=
    ((LocalGLActionOnTriples.ct.comp (continuous_const.prodMk continuous_id)).continuousAt : ContinuousAt (fun p => act t₀⁻¹ p) p₀)
  have e2 : ∀ᶠ p in 𝓝 p₀, d2 p ≠ 0 := (isOpen_ne_fun cd2 continuous_const).mem_nhds hd
  filter_upwards [c0.eventually e1, e2] with p ⟨κ, ⟨k1, k2⟩, hN⟩ hp s
  have hT : κ * t₀ ∈ T p := by
    refine ⟨?_, ?_⟩
    · have := S_right ht.1 k2
      simpa [mul_assoc] using this
    · rw [act_act] at hN
      simpa using hN
  rw [R_iff hp hT]
  have : s * (κ * t₀)⁻¹ = s * t₀⁻¹ * κ⁻¹ := by group
  rw [this]
  exact (Subgroup.mul_mem_cancel_right _ (inv_mem k1))
theorem R_cpt {Ω : Set (X (Fv K v) (j + 1))} (hΩ : IsCompact Ω) (h : ∀ p ∈ Ω, d2 p ≠ 0) :
    ∃ W, IsCompact W ∧ ∀ p ∈ Ω, R p ⊆ W := by
  refine hΩ.induction_on (p := fun A => ∃ W, IsCompact W ∧ ∀ p ∈ A, R p ⊆ W) ⟨∅, isCompact_empty, by simp⟩
    (fun A B hs ⟨W, a, b⟩ => ⟨W, a, fun p hp => b p (hs hp)⟩)
    (fun A B ⟨W, a, b⟩ ⟨W', a', b'⟩ => ⟨W ∪ W', a.union a', fun p hp => hp.elim
      (fun c => (b p c).trans Set.subset_union_left) fun c => (b' p c).trans Set.subset_union_right⟩) fun x hx => ?_
  obtain ⟨t₀, ev⟩ := Rev (h x hx)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ev, (fun k => k * t₀) '' (SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) : Set _),
    SymplecticTransfer.integralGLSubgroup_compact.image (continuous_id.mul continuous_const), fun p hp s hs => ⟨s * t₀⁻¹, (hp s).1 hs, by simp⟩⟩
theorem R_meas {p : X (Fv K v) (j + 1)} (hd : d2 p ≠ 0) : hK v (j + 1) (R p) = 1 := by
  obtain ⟨t, ht⟩ := T_ne hd
  have : R p = (fun s => s * t⁻¹) ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) : Set _) := Set.ext (R_iff hd ht)
  rw [this, measure_preimage_mul_right, SymplecticTransfer.haarGL_K]
theorem Np_of_yd (a b : (Fv K v)ˣ) (q : X (Fv K v) j) : IsNormalFormPoint (yd a b q) := ⟨row_borderedPoint _ _ _, _, column_borderedPoint _ _ _⟩
theorem exists_eq_yd_of_Np {q : X (Fv K v) (j + 1)} {a b : (Fv K v)ˣ} (hq : IsNormalFormPoint q) (h1 : d1 q = a.val) (h2 : d2 q = b.val) : ∃ q', q = yd a b q' := by
  obtain ⟨x, q', e⟩ := surj q a b h1 h2
  obtain ⟨h, rfl⟩ := exists_eq_em_of_Np_act hq (by rw [h2]; exact b.ne_zero) (e ▸ Np_of_yd a b q')
  refine ⟨act h⁻¹ q', ?_⟩
  rw [← act_embed_borderedPoint, ← e, act_act, ← map_mul, mul_inv_cancel, map_one, act_one]
end CyclicBaseChange.E.DescentStabiliserContinuity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescentStabiliserContinuity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection RegularOrbitalIntegrals DescendedLocalForm
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem ev_iff {A : Type} [TopologicalSpace A] {U : Set A} (h : IsClopen U) (a : A) : ∀ᶠ y in 𝓝 a, (y ∈ U ↔ a ∈ U) := by
  by_cases c : a ∈ U
  · filter_upwards [h.isOpen.mem_nhds c] with y hy
    simp [hy, c]
  · filter_upwards [h.isClosed.isOpen_compl.mem_nhds c] with y hy
    simp [c, show y ∉ U from hy]
theorem K_clopen {n : ℕ} : IsClopen (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)) :=
  ⟨Subgroup.isClosed_of_isOpen _ SymplecticTransfer.integralGLSubgroup_open, SymplecticTransfer.integralGLSubgroup_open⟩
theorem isLocallyConstant_muv (C : UnitaryIdeleCharacterPair K) {n : ℕ} : IsLocallyConstant (localDetCharacterRatio C : GLv (Fin n) v → ℂ) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have : {y | x⁻¹ * y ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)} ∈ 𝓝 x :=
      (SymplecticTransfer.integralGLSubgroup_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [one_mem])
    filter_upwards [this] with y hy
    have e := ShellPointAlgebra.muv_map_mul C x (x⁻¹ * y)
    have k1 : localDetCharacterRatio C (x⁻¹ * y) = 1 := muHom_eq_one_of_mem_integralGL C hy
    rw [mul_inv_cancel_left, k1, mul_one] at e
    exact e
theorem localCharacter_eq_one_of_mem_maximalCompact (C : UnitaryIdeleCharacterPair K) {n : ℕ} {k : GLv (Fin n) v} (h : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) : localDetCharacterRatio C k = 1 := muHom_eq_one_of_mem_integralGL C h
theorem continuous_act₂ : Continuous fun z : GLv (Fin (j + 1)) v × X (Fv K v) (j + 1) => act z.1 z.2 := LocalGLActionOnTriples.ct
theorem int_sl {A : Type} [TopologicalSpace A] [T2Space A] {w : GLv (Fin (j + 1)) v × A → ℂ} (h : IsLocallyConstantCompactSupport₂ w) (a : A) :
    Integrable (fun b => w (b, a)) (hK v (j + 1)) :=
  (h.1.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro ((supp_cpt h).image continuous_fst) fun b hb => by_contra fun c => hb ⟨(b, a), c, rfl⟩)
theorem comp_act {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TopologicalSpace Y] [T2Space Y]
    (A : FreeActionSection.Act G Y) {f : G × Y → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ fun z : G × Y => f (z.1, A.a z.1 z.2) :=
  locallyConstantCompact_comp h (e := fun z : G × Y => (z.1, A.a z.1 z.2)) (continuous_fst.prodMk A.ct) (fun z => (z.1, A.a z.1⁻¹ z.2))
    (continuous_fst.prodMk (A.ct.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))).continuousOn fun z _ =>
      Prod.ext rfl (by show A.a z.1⁻¹ (A.a z.1 z.2) = z.2; rw [A.am, mul_inv_cancel, A.a1])
def fR (g : X (Fv K v) (j + 1) → ℂ) (z : GLv (Fin (j + 1)) v × X (Fv K v) (j + 1)) : ℂ :=
  (if z.1 ∈ R z.2 then 1 else 0) * g z.2
theorem fR_ne {g : X (Fv K v) (j + 1) → ℂ} {z} (h : fR g z ≠ 0) : z.1 ∈ R z.2 ∧ g z.2 ≠ 0 := by
  by_cases c : z.1 ∈ R z.2
  · exact ⟨c, right_ne_zero_of_mul h⟩
  · exact absurd (by simp [fR, c]) h
theorem lcc_fR {g : X (Fv K v) (j + 1) → ℂ} (hg : IsLocallyConstantCompactSupport₂ g) (h2 : ∀ p, g p ≠ 0 → d2 p ≠ 0) : IsLocallyConstantCompactSupport₂ (fR g) := by
  have hc := supp_cpt hg
  obtain ⟨W, hW, e⟩ := R_cpt hc fun p hp => h2 p hp
  refine locConstCompactSupport_of_isCompact ?_ (hW.prod hc) fun z hz => ?_
  · refine lc_mul (hg.1.comp_continuous continuous_snd) fun z hz => ?_
    obtain ⟨t₀, ev⟩ := Rev (h2 _ hz)
    have a1 := (continuous_snd.tendsto z).eventually ev
    have hC : IsClopen {s : GLv (Fin (j + 1)) v | s * t₀⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))} :=
      K_clopen.preimage (continuous_id.mul continuous_const)
    have a2 := (continuous_fst.tendsto z).eventually (ev_iff hC z.1)
    filter_upwards [a1, a2] with y b1 b2
    have b0 := ev.self_of_nhds z.1
    have : y.1 ∈ R y.2 ↔ z.1 ∈ R z.2 := ((b1 _).trans b2).trans b0.symm
    simp only [this]
  · obtain ⟨a, b⟩ := fR_ne hz
    exact ⟨e _ b a, b⟩
def wF (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) (j + 1) → ℂ) (z : GLv (Fin (j + 1)) v × X (Fv K v) (j + 1)) : ℂ :=
  localDetCharacterRatio C z.1 * fR g (z.1, act z.1 z.2)
theorem lcc_wF (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) (j + 1) → ℂ} (hg : IsLocallyConstantCompactSupport₂ g) (h2 : ∀ p, g p ≠ 0 → d2 p ≠ 0) : IsLocallyConstantCompactSupport₂ (wF C g) := by
  have h3 : IsLocallyConstantCompactSupport₂ fun z : GLv (Fin (j + 1)) v × X (Fv K v) (j + 1) => fR g (z.1, act z.1 z.2) :=
    comp_act LocalGLActionOnTriples (lcc_fR hg h2)
  exact locallyConstantCompact_mul ((isLocallyConstant_muv C).comp_continuous continuous_fst) h3
def hF (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) (j + 1) → ℂ) (p : X (Fv K v) (j + 1)) : ℂ := ∫ s, wF C g (s, p) ∂hK v (j + 1)
theorem lcc_hF (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) (j + 1) → ℂ} (hg : IsLocallyConstantCompactSupport₂ g) (h2 : ∀ p, g p ≠ 0 → d2 p ≠ 0) : IsLocallyConstantCompactSupport₂ (hF C g) :=
  locallyConstantCompact_integral _ (lcc_wF C hg h2)
theorem R_open {p : X (Fv K v) (j + 1)} (hd : d2 p ≠ 0) : IsOpen (R p) := by
  obtain ⟨t, ht⟩ := T_ne hd
  have : R p = (fun s => s * t⁻¹) ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)) : Set _) := Set.ext (R_iff hd ht)
  rw [this]
  exact SymplecticTransfer.integralGLSubgroup_open.preimage (continuous_id.mul continuous_const)
theorem g_eq {g : X (Fv K v) (j + 1) → ℂ} (h2 : ∀ p, g p ≠ 0 → d2 p ≠ 0) (p) : ∫ s, fR g (s, p) ∂hK v (j + 1) = g p := by
  by_cases c : g p = 0
  · simp [fR, c]
  have hd := h2 p c
  have : (fun s => fR g (s, p)) = (R p).indicator fun _ => g p := funext fun s => by
    simp [fR, Set.indicator]
  rw [this, integral_indicator (R_open hd).measurableSet, setIntegral_const]
  simp [Measure.real, R_meas hd]
theorem eq_span (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) (j + 1) → ℂ} (hg : IsLocallyConstantCompactSupport₂ g) (h2 : ∀ p, g p ≠ 0 → d2 p ≠ 0) :
    g - hF C g ∈ Submodule.span ℂ {f | ∃ x q, IsLocallyConstantCompactSupport₂ q ∧ f = fun p => localDetCharacterRatio C x * q (act x p) - q p} := by
  have hf := lcc_fR hg h2
  have hw := lcc_wF C hg h2
  have hZ : IsLocallyConstantCompactSupport₂ (fR g - wF C g) := locallyConstantCompact_sub hf hw
  have := span_int (hK v (j + 1)) hZ (Submodule.span ℂ {f | ∃ x q, IsLocallyConstantCompactSupport₂ q ∧ f = fun p => localDetCharacterRatio C x * q (act x p) - q p}) fun s => by
    have e : (fun p => (fR g - wF C g) (s, p)) = -fun p => localDetCharacterRatio C s * fR g (s, act s p) - fR g (s, p) := funext fun p => by
      simp [wF]
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨s, _, sl hf s, rfl⟩)
  convert this using 1
  funext p
  have := integral_sub (int_sl hf p) (int_sl hw p)
  simp only [Pi.sub_apply]
  rw [this, g_eq h2]; rfl
theorem R_left {k s} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))) (p : X (Fv K v) (j + 1)) : k * s ∈ R p ↔ s ∈ R p := by
  constructor <;> rintro ⟨t, ht, e⟩ <;> refine ⟨t, ht, ?_⟩
  · rw [mul_assoc] at e; exact (Subgroup.mul_mem_cancel_left _ hk).1 e
  · rw [mul_assoc]; exact (Subgroup.mul_mem_cancel_left _ hk).2 e
theorem hF_K (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) (j + 1) → ℂ) {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))) (p) : hF C g (act k p) = hF C g p := by
  have e := integral_mul_left_eq_self (μ := hK v (j + 1)) (fun x => localDetCharacterRatio C x * fR g (k⁻¹ * x, act x p)) k
  simp only [hF, wF]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) (e.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)))
  · simp only [act_act, inv_mul_cancel_left, ShellPointAlgebra.muv_map_mul, localCharacter_eq_one_of_mem_maximalCompact C hk, one_mul]
  · simp only [fR, R_left (inv_mem hk)]
theorem hF_supp (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) (j + 1) → ℂ} (h12 : ∀ p, g p ≠ 0 → d1 p ≠ 0 ∧ d2 p ≠ 0) {p} (hp : hF C g p ≠ 0) :
    ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)), ∃ d ∈ (Set.univ : Set ((Fv K v)ˣ × (Fv K v)ˣ)), ∃ q, p = act k (yd d.1 d.2 q) := by
  have : ∃ s, wF C g (s, p) ≠ 0 := by_contra fun c => hp (by
    push Not at c
    simp [hF, c])
  obtain ⟨s, hs⟩ := this
  obtain ⟨⟨t, ht, hk⟩, hgp⟩ := fR_ne (right_ne_zero_of_mul hs)
  obtain ⟨ha, hb⟩ := h12 _ hgp
  have hN : IsNormalFormPoint (act (s * t⁻¹) p) := by have := ht.2; rwa [act_act] at this
  obtain ⟨q, e⟩ := exists_eq_yd_of_Np (a := Units.mk0 _ ha) (b := Units.mk0 _ hb) hN (by simp [d1_act]) (by simp [d2_act])
  exact ⟨(s * t⁻¹)⁻¹, inv_mem hk, (_, _), trivial, q, by rw [← e, act_act, mul_inv_cancel, act_one]⟩
theorem mem_act_descentPoint_iff (a b : (Fv K v)ˣ) (q : X (Fv K v) j) (s) : s ∈ R (act s (yd a b q)) ↔ s ∈ S v j := by
  constructor
  · rintro ⟨t, ht, hk⟩
    have hN : IsNormalFormPoint (act (s * t⁻¹) (yd a b q)) := by have := ht.2; rwa [act_act] at this
    obtain ⟨h, e⟩ := exists_eq_em_of_Np_act (Np_of_yd a b q) (by rw [d2_borderedPoint]; exact b.ne_zero) hN
    have : s = em h * t := by rw [← e]; group
    rw [this]
    exact S_left (em_K' (e ▸ hk)) ht.1
  · intro hs
    refine ⟨s, ⟨hs, ?_⟩, by simp [one_mem]⟩
    rw [act_act, mul_inv_cancel, act_one]
    exact Np_of_yd a b q
theorem apply_descentPoint_eq_localDescent (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) (j + 1) → ℂ) (a b : (Fv K v)ˣ) (q : X (Fv K v) j) :
    hF C g (yd a b q) = localDescent C (nu v j) a b g q := by
  rw [hF, localDescent, ← integral_indicator S_open.measurableSet]
  congr 1; funext s
  by_cases c : s ∈ S v j
  · simp [wF, fR, mem_act_descentPoint_iff, c, mul_comm]
  · simp [wF, fR, mem_act_descentPoint_iff, c]
theorem hF_inv (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) (j + 1) → ℂ} (hi : Inv g) : Inv (hF C g) := fun p hp => by
  have : ∃ s, wF C g (s, p) ≠ 0 := by_contra fun c => hp (by
    push Not at c
    simp [hF, c])
  obtain ⟨s, hs⟩ := this
  have := hi _ (fR_ne (right_ne_zero_of_mul hs)).2
  simpa only [det_act] using this
theorem invertibleSupport_localDescent (C : UnitaryIdeleCharacterPair K) {g : X (Fv K v) (j + 1) → ℂ} (hi : Inv g) (a b : (Fv K v)ˣ) : Inv (localDescent C (nu v j) a b g) := fun q hq => by
  rw [← apply_descentPoint_eq_localDescent] at hq
  have := hF_inv C hi _ hq
  rw [det_matrixPart_borderedPoint] at this
  exact right_ne_zero_of_mul this
end CyclicBaseChange.E.DescentStabiliserContinuity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace DescentStabiliserContinuity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection RegularOrbitalIntegrals DescendedLocalForm
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem a_inv {G Y : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Y] (A : FreeActionSection.Act G Y) (x : G) (p : Y) :
    A.a x⁻¹ (A.a x p) = p := by rw [A.am, mul_inv_cancel, A.a1]
theorem a_ci {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] (A : FreeActionSection.Act G Y) :
    Continuous fun z : G × Y => A.a z.1⁻¹ z.2 :=
  A.ct.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
theorem a_c2 {G Y Z : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace Z] (A : FreeActionSection.Act G Y)
    {f : Z → G} {h : Z → Y} (hf : Continuous f) (hh : Continuous h) : Continuous fun z => A.a (f z) (h z) :=
  A.ct.comp (hf.prodMk hh)
theorem csm {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] [SMul (Fv K v) W] [ContinuousConstSMul (Fv K v) W] (c : Fv K v)
    {f : Z → W} (h : Continuous f) : Continuous fun z => c • f z := h.const_smul c
theorem cBk {Z : Type} [TopologicalSpace Z] {T : Z → Matrix (Fin j) (Fin j) (Fv K v)} {c r : Z → Fin j → Fv K v} {d : Z → Fv K v}
    (hT : Continuous T) (hc : Continuous c) (hr : Continuous r) (hd : Continuous d) :
    Continuous fun z => BorderedMatrix₄ (T z) (c z) (r z) (d z) := continuous_matrix fun x y => by
  induction x using Fin.lastCases with
  | last => induction y using Fin.lastCases with
    | last => simpa using hd
    | cast y => simp only [Bk_last_castSucc]; exact (continuous_apply y).comp hr
  | cast x => induction y using Fin.lastCases with
    | last => simp only [Bk_castSucc_last]; exact (continuous_apply x).comp hc
    | cast y => simpa using hT.matrix_elem x y
theorem continuous_descentPoint (a b : (Fv K v)ˣ) : Continuous (yd a b : X (Fv K v) j → X (Fv K v) (j + 1)) := by
  have : (yd a b : X (Fv K v) j → X (Fv K v) (j + 1)) = fun p => mk (BorderedMatrix₄ (mt p + (a⁻¹).val • vecMulVec (cl p) (rw p)) ((b⁻¹).val • cl p)
      (rw p) (a.val * (b⁻¹).val)) (AppendLast 0 1) (AppendLast 0 b.val) := funext fun p => x_ext (mt_yd_eq_Bk _ _ _) (row_borderedPoint _ _ _) (column_borderedPoint _ _ _)
  rw [this]
  exact continuous_mk_triple (cBk (cmt.add (csm _ (ccl.matrix_vecMulVec continuous_rowPart))) (csm _ ccl) continuous_rowPart continuous_const)
    continuous_const continuous_const
def DescentPointInverse (a b : (Fv K v)ˣ) (p : X (Fv K v) (j + 1)) : X (Fv K v) j :=
  mk ((mt p).submatrix Fin.castSucc Fin.castSucc - (a⁻¹).val • vecMulVec (fun x => b.val * mt p x.castSucc (Fin.last j)) fun y => mt p (Fin.last j) y.castSucc)
    (fun y => mt p (Fin.last j) y.castSucc) fun x => b.val * mt p x.castSucc (Fin.last j)
theorem Qy_yd_eq_self (a b : (Fv K v)ˣ) (q : X (Fv K v) j) : DescentPointInverse a b (yd a b q) = q := by
  have h1 : (fun y : Fin j => mt (yd a b q) (Fin.last j) y.castSucc) = rw q := funext fun y => by rw [mt_yd_eq_Bk]; simp
  have h2 : (fun x : Fin j => b.val * mt (yd a b q) x.castSucc (Fin.last j)) = cl q := funext fun x => by rw [mt_yd_eq_Bk]; simp
  rw [DescentPointInverse, h1, h2]
  refine x_ext ?_ rfl rfl
  rw [matrixPart_mk, mt_yd_eq_Bk]
  ext x y
  simp
theorem cQy (a b : (Fv K v)ˣ) : Continuous (DescentPointInverse a b : X (Fv K v) (j + 1) → X (Fv K v) j) := by
  have c1 : Continuous fun p : X (Fv K v) (j + 1) => fun y : Fin j => mt p (Fin.last j) y.castSucc :=
    continuous_pi fun y => cmt.matrix_elem _ _
  have c2 : Continuous fun p : X (Fv K v) (j + 1) => fun x : Fin j => b.val * mt p x.castSucc (Fin.last j) :=
    continuous_pi fun x => continuous_const.mul (cmt.matrix_elem _ _)
  exact continuous_mk_triple ((cmt.matrix_submatrix _ _).sub (csm _ (c2.matrix_vecMulVec c1))) c1 c2
theorem lcc_localDescent_and_integrable (C : UnitaryIdeleCharacterPair K) (a b : (Fv K v)ˣ) (g : X (Fv K v) (j + 1) → ℂ) (hg : IsLocallyConstantCompactSupport₂ g) :
    IsLocallyConstantCompactSupport₂ (localDescent C (nu v j) a b g) ∧ ∀ q, Integrable (fun s => g (act s (yd a b q))) (nu v j) := by
  let Φ : GLv (Fin (j + 1)) v × X (Fv K v) j → ℂ := fun z => (if z.1 ∈ S v j then 1 else 0) * g (act z.1 (yd a b z.2))
  have hΩ : IsCompact (Function.support g ∩ {p | d2 p = b.val}) := (supp_cpt hg).inter_right (isClosed_eq cd2 continuous_const)
  obtain ⟨W, hW, e⟩ := R_cpt hΩ fun p hp => by
    have : d2 p = b.val := hp.2
    rw [this]; exact b.ne_zero
  have cE : Continuous fun z : GLv (Fin (j + 1)) v × X (Fv K v) j => act z.1 (yd a b z.2) :=
    a_c2 LocalGLActionOnTriples continuous_fst ((continuous_descentPoint a b).comp continuous_snd)
  have cI : Continuous fun z : GLv (Fin (j + 1)) v × X (Fv K v) (j + 1) => (z.1, DescentPointInverse a b (LocalGLActionOnTriples.a z.1⁻¹ z.2)) :=
    continuous_fst.prodMk ((cQy a b).comp (a_ci LocalGLActionOnTriples))
  have l1 : IsLocallyConstant fun z : GLv (Fin (j + 1)) v × X (Fv K v) j => if z.1 ∈ S v j then (1 : ℂ) else 0 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      filter_upwards [(continuous_fst.tendsto z).eventually (ev_iff S_clopen z.1)] with y hy
      simp only [hy]
  have hΦ : IsLocallyConstantCompactSupport₂ Φ := locConstCompactSupport_of_isCompact (l1.mul (hg.1.comp_continuous cE)) ((hW.prod (supp_cpt hg)).image cI) fun z hz => by
    have hs : z.1 ∈ S v j := by_contra fun c => hz (by simp [Φ, c])
    have h0 : g (act z.1 (yd a b z.2)) ≠ 0 := right_ne_zero_of_mul hz
    have h1 : d2 (act z.1 (yd a b z.2)) = b.val := by rw [d2_act, d2_borderedPoint]
    exact ⟨(z.1, act z.1 (yd a b z.2)), ⟨e _ ⟨h0, h1⟩ ((mem_act_descentPoint_iff a b z.2 z.1).2 hs), h0⟩,
      Prod.ext rfl ((congrArg (DescentPointInverse a b) (a_inv LocalGLActionOnTriples z.1 _)).trans (Qy_yd_eq_self a b z.2))⟩
  have e1 : localDescent C (nu v j) a b g = fun q => ∫ s, localDetCharacterRatio C s * Φ (s, q) ∂hK v (j + 1) := funext fun q => by
    rw [localDescent, ← integral_indicator S_open.measurableSet]
    congr 1; funext s
    by_cases c : s ∈ S v j
    · simp [Φ, c, mul_comm]
    · simp [Φ, c]
  refine ⟨e1 ▸ locallyConstantCompact_integral (hK v (j + 1)) (locallyConstantCompact_mul ((isLocallyConstant_muv C).comp_continuous continuous_fst) hΦ), fun q => ?_⟩
  exact IntegrableOn.congr_fun (int_sl hΦ q).integrableOn (fun s hs => by simp [Φ, show s ∈ S v j from hs]) S_open.measurableSet
end DescentStabiliserContinuity
open DescentStabiliserContinuity in
theorem jrA : SectionMeasureInvariantModel := fun K _ _ v j => ⟨nu v j, ⟨inferInstance, ⟨hK v (j + 1), hK v j, inferInstance, inferInstance, fun f hf => sec f hf⟩,
  fun C a b g hg => lcc_localDescent_and_integrable C a b g hg⟩, fun C g hg hi h12 =>
  have h2 : ∀ p, g p ≠ 0 → d2 p ≠ 0 := fun p hp => (h12 p hp).2
  ⟨fun d e => invertibleSupport_localDescent C hi d e, hF C g, ⟨lcc_hF C hg h2, hF_inv C hi, fun k hk p => hF_K C g hk p, fun p hp => hF_supp C h12 hp⟩,
    ⟨hg, lcc_hF C hg h2, eq_span C hg h2⟩, fun d e q => apply_descentPoint_eq_localDescent C g d e q⟩⟩
end CyclicBaseChange.E
end
end
