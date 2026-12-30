import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
section
open scoped NumberField Topology ENNReal
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
section gen
variable {H H1 H2 : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group H1] [TopologicalSpace H1] [MeasurableSpace H1] [LG H1]
  [Group H2] [TopologicalSpace H2] [MeasurableSpace H2] [LG H2]
theorem right_fst (e : H ≃ₜ* H1 × H2) (h : ∀ μ : Measure H, μ.IsHaarMeasure → μ.IsMulRightInvariant)
    (μ1 : Measure H1) [μ1.IsHaarMeasure] : μ1.IsMulRightInvariant := by
  let μ2 : Measure H2 := Measure.haar
  let ν : Measure H := (μ1.prod μ2).map e.symm
  have : ν.IsHaarMeasure := e.symm.isHaarMeasure_map _
  have hν := h ν this
  obtain ⟨B, hB, hB1⟩ := exists_compact_mem_nhds (1 : H2)
  have B0 : μ2 B ≠ 0 := (Measure.measure_pos_of_mem_nhds μ2 hB1).ne'
  have B1 : μ2 B ≠ ⊤ := hB.measure_lt_top.ne
  have Bm : MeasurableSet B := hB.isClosed.measurableSet
  refine ⟨fun g => Measure.ext fun A hA => ?_⟩
  have em : Measurable e := e.continuous.measurable
  have key := congrArg (fun m : Measure H => m (e ⁻¹' (A ×ˢ B))) (map_mul_right_eq_self ν (e.symm (g, 1)))
  have esm : Measurable (e.symm : H1 × H2 → H) := e.symm.continuous.measurable
  rw [Measure.map_apply (measurable_mul_const _) (em (hA.prod Bm))] at key
  simp only [ν] at key
  rw [Measure.map_apply esm (measurable_mul_const _ (em (hA.prod Bm))), Measure.map_apply esm (em (hA.prod Bm))] at key
  have s1 : e.symm ⁻¹' ((fun x => x * e.symm (g, 1)) ⁻¹' (e ⁻¹' (A ×ˢ B))) = ((fun x => x * g) ⁻¹' A) ×ˢ B := by
    ext ⟨x, y⟩; simp [map_mul]
  have s2 : e.symm ⁻¹' (e ⁻¹' (A ×ˢ B)) = A ×ˢ B := by ext; simp
  rw [s1, s2, Measure.prod_prod, Measure.prod_prod] at key
  rw [Measure.map_apply (measurable_mul_const _) hA]
  exact (ENNReal.mul_left_inj B0 B1).1 key
def continuousMulEquivProdComm : H1 × H2 ≃ₜ* H2 × H1 :=
  { MulEquiv.prodComm with continuous_toFun := continuous_swap, continuous_invFun := continuous_swap }
theorem right_snd (e : H ≃ₜ* H1 × H2) (h : ∀ μ : Measure H, μ.IsHaarMeasure → μ.IsMulRightInvariant)
    (μ2 : Measure H2) [μ2.IsHaarMeasure] : μ2.IsMulRightInvariant :=
  right_fst (e.trans continuousMulEquivProdComm) h μ2
end gen
section conc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem locallyCompactGroup_adelicGL : LG (GA K (Fin n)) := { toBorelSpace := ⟨rfl⟩ }
theorem locallyCompactGroup_archimedeanGL : LG (ArchimedeanGL₄ K n) := { toBorelSpace := ⟨rfl⟩ }
theorem locallyCompactGroup_finiteAdelicGL : LG (GF K n) := { toBorelSpace := ⟨rfl⟩ }
theorem isClosed_glAwayFromS (S : Finset (Pl K)) : IsClosed (FiniteAdelicGLAwayFrom₂ n S : Set (GF K n)) := by
  rw [FiniteAdelicGLAwayFrom₂, Subgroup.coe_iInf]
  refine isClosed_iInter fun v => ?_
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_singleton.preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v)
theorem locallyCompactGroup_glAwayFromS (S : Finset (Pl K)) : LG (FiniteAdelicGLAwayFrom₂ n S) :=
  { toBorelSpace := ⟨rfl⟩, toLocallyCompactSpace := (isClosed_glAwayFromS S).locallyCompactSpace }
theorem locallyCompactGroup_localGL (v : Pl K) : LG (GLv (Fin n) v) := gl_borel
theorem isTwoSidedHaarMeasure_adelicGL (μ : Measure (GA K (Fin n))) [μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ :=
  have := locallyCompactGroup_adelicGL (K := K) (n := n)
  have := RankinSelbergTheory.L2.haar_right (K := K) (n := n) μ
  IsTwoSidedHaarMeasure.of_right μ
theorem right_A : ∀ μ : Measure (GA K (Fin n)), μ.IsHaarMeasure → μ.IsMulRightInvariant :=
  fun μ _ => (isTwoSidedHaarMeasure_adelicGL μ).toIsMulRightInvariant
theorem isTwoSidedHaarMeasure_archimedeanGL (μ : Measure (ArchimedeanGL₄ K n)) [μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ :=
  have := locallyCompactGroup_adelicGL (K := K) (n := n); have := locallyCompactGroup_archimedeanGL (K := K) (n := n); have := locallyCompactGroup_finiteAdelicGL (K := K) (n := n)
  have := right_fst (ContinuousMulEquiv.refl (GA K (Fin n)) : GA K (Fin n) ≃ₜ* ArchimedeanGL₄ K n × GF K n) right_A μ
  IsTwoSidedHaarMeasure.of_right μ
theorem isTwoSidedHaarMeasure_finiteAdelicGL (μ : Measure (GF K n)) [μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ :=
  have := locallyCompactGroup_adelicGL (K := K) (n := n); have := locallyCompactGroup_archimedeanGL (K := K) (n := n); have := locallyCompactGroup_finiteAdelicGL (K := K) (n := n)
  have := right_snd (ContinuousMulEquiv.refl (GA K (Fin n)) : GA K (Fin n) ≃ₜ* ArchimedeanGL₄ K n × GF K n) right_A μ
  IsTwoSidedHaarMeasure.of_right μ
theorem isTwoSidedHaarMeasure_localGL (v : Pl K) (μ : Measure (GLv (Fin n) v)) [μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ :=
  @isTwoSidedHaarMeasure_generalLinear _ _ _ _ _ (borel _) ⟨rfl⟩ μ _
theorem locallyProfinite_finiteAdelicGL : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GF K n) := LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles
theorem locallyProfinite_glAwayFromS (S : Finset (Pl K)) : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicGLAwayFrom₂ n S) := fun U hU => by
  obtain ⟨U', hU', e⟩ := mem_nhds_induced Subtype.val (1 : FiniteAdelicGLAwayFrom₂ n S) U |>.1 hU
  obtain ⟨J, Jo, Jc, JU⟩ := locallyProfinite_finiteAdelicGL U' hU'
  refine ⟨J.subgroupOf (FiniteAdelicGLAwayFrom₂ n S), Jo.preimage continuous_subtype_val,
    (isClosed_glAwayFromS S).isClosedEmbedding_subtypeVal.isCompact_preimage Jc, fun x hx => e (JU hx)⟩
theorem cpC (v : Pl K) : Continuous (cp (n := n) v) := AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v
theorem finiteAdelicGL_ext_component (g g' : GF K n) (h : ∀ v, cp v g = cp v g') : g = g' := AutomorphicRepresentationsGL.Loc.gl_ext h
theorem ae_K (g : GF K n) : ∀ᶠ v in cofinite, cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g
def mkM (y : ∀ v : Pl K, Matrix (Fin n) (Fin n) (Fv K v)) (h : ∀ᶠ v in cofinite, SymplecticTransfer.IsIntegralMatrix₃ v (y v)) :
    Matrix (Fin n) (Fin n) (FiniteAdeles₄ K) := of fun a b => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => y v a b) (h.mono fun _ hv => hv a b)
theorem ev_mul (v : Pl K) (M N : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) (a b) :
    ev v ((M * N) a b) = (M.map (ev v) * N.map (ev v)) a b := by simp [Matrix.mul_apply, map_sum]
theorem exists_finiteAdelicGL_component_eq (y : ∀ v : Pl K, GLv (Fin n) v) (h : ∀ᶠ v in cofinite, y v ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) :
    ∃ g : GF K n, ∀ v, cp v g = y v := by
  have h1 : ∀ᶠ v in cofinite, SymplecticTransfer.IsIntegralMatrix₃ v (y v).val := h.mono fun _ hv => (SymplecticTransfer.mem_integralGLSubgroup.1 hv).1
  have h2 : ∀ᶠ v in cofinite, SymplecticTransfer.IsIntegralMatrix₃ v (y v)⁻¹.val := h.mono fun _ hv => (SymplecticTransfer.mem_integralGLSubgroup.1 hv).2
  refine ⟨⟨mkM (fun v => (y v).val) h1, mkM (fun v => (y v)⁻¹.val) h2, ?_, ?_⟩, fun v => Units.ext (Matrix.ext fun a b => rfl)⟩
  · refine Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => ?_
    rw [ev_mul]
    show ((y v).val * (y v)⁻¹.val) a b = _
    simp [one_apply, apply_ite (ev v)]
  · refine Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => ?_
    rw [ev_mul]
    show ((y v)⁻¹.val * (y v).val) a b = _
    simp [one_apply, apply_ite (ev v)]
end conc
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (S : Finset (Pl K))
theorem mem_glAwayFromS_iff_component {g : GF K n} : g ∈ FiniteAdelicGLAwayFrom₂ n S ↔ ∀ v ∈ S, cp v g = 1 := by
  simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf, MonoidHom.mem_ker]
open Classical in
def extendByOneOutside (y : ∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1)) : ∀ v : Pl K, Matrix (Fin n) (Fin n) (Fv K v) :=
  fun v => if h : v ∈ S then y ⟨v, h⟩ else 1
theorem extendByOneOutside_int (y : ∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1)) : ∀ᶠ v in cofinite, SymplecticTransfer.IsIntegralMatrix₃ v (extendByOneOutside S y v) :=
  (S.finite_toSet.eventually_cofinite_notMem).mono fun v hv => by
    show SymplecticTransfer.IsIntegralMatrix₃ v (extendByOneOutside S y v)
    rw [extendByOneOutside, dif_neg (show v ∉ S from fun h => hv h)]; exact SymplecticTransfer.IsIntegralMatrix₃.one
theorem extendByOneOutside_mul (y z : ∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1)) (hyz : ∀ v, y v * z v = 1) (v : Pl K) :
    extendByOneOutside S y v * extendByOneOutside S z v = 1 := by
  unfold extendByOneOutside; split_ifs with h
  · exact hyz _
  · exact mul_one 1
def ins (y : ∀ v : S, GLv (Fin n) v.1) : GF K n :=
  ⟨mkM _ (extendByOneOutside_int S fun v => (y v).val), mkM _ (extendByOneOutside_int S fun v => (y v)⁻¹.val),
    Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => by
      rw [ev_mul]; show (extendByOneOutside S (fun v => (y v).val) v * extendByOneOutside S (fun v => (y v)⁻¹.val) v) a b = _
      rw [extendByOneOutside_mul S _ _ (fun v => (y v).mul_inv)]; simp [one_apply, apply_ite (ev v)],
    Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => by
      rw [ev_mul]; show (extendByOneOutside S (fun v => (y v)⁻¹.val) v * extendByOneOutside S (fun v => (y v).val) v) a b = _
      rw [extendByOneOutside_mul S _ _ (fun v => (y v).inv_mul)]; simp [one_apply, apply_ite (ev v)]⟩
theorem cp_ins_of_mem (y : ∀ v : S, GLv (Fin n) v.1) (v : S) : cp v.1 (ins S y) = y v :=
  Units.ext (Matrix.ext fun a b => by
    show extendByOneOutside S (fun v => (y v).val) v.1 a b = _
    simp [extendByOneOutside])
theorem cp_ins_of_not_mem (y : ∀ v : S, GLv (Fin n) v.1) {w : Pl K} (hw : w ∉ S) : cp w (ins S y) = 1 :=
  Units.ext (Matrix.ext fun a b => by
    show extendByOneOutside S (fun v => (y v).val) w a b = _
    simp [extendByOneOutside, dif_neg hw])
theorem continuous_insertComponents : Continuous (ins (n := n) S) := by
  have hv : ∀ (f : ∀ v : S, GLv (Fin n) v.1 → Matrix (Fin n) (Fin n) (Fv K v.1)), (∀ v, Continuous (f v)) →
      Continuous fun y : (∀ v : S, GLv (Fin n) v.1) =>
        mkM (extendByOneOutside S fun v => f v (y v)) (extendByOneOutside_int S fun v => f v (y v)) := fun f hf =>
    continuous_matrix fun a b => AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ S (fun (y : ∀ v : S, GLv (Fin n) v.1) v hv => by
        show ‖extendByOneOutside S (fun v => f v (y v)) v a b‖ ≤ 1
        rw [extendByOneOutside, dif_neg hv]; exact SymplecticTransfer.IsIntegralMatrix₃.one a b) fun v => by
      show Continuous fun y : (∀ v : S, GLv (Fin n) v.1) => extendByOneOutside S (fun v => f v (y v)) v a b
      unfold extendByOneOutside; split_ifs with h
      · exact ((hf ⟨v, h⟩).comp (continuous_apply (⟨v, h⟩ : S))).matrix_elem a b
      · exact continuous_const
  exact Units.continuous_iff.2 ⟨hv (fun v g => g.val) fun _ => Units.continuous_val,
    hv (fun v g => (g⁻¹).val) fun _ => Units.continuous_coe_inv⟩
def outS (g : GF K n) : GF K n := g * (ins S fun v => cp v.1 g)⁻¹
theorem cp_outS_of_mem (g : GF K n) {v : Pl K} (hv : v ∈ S) : cp v (outS S g) = 1 := by
  simp [outS, cp_ins_of_mem S _ ⟨v, hv⟩]
theorem cp_outS_of_not_mem (g : GF K n) {v : Pl K} (hv : v ∉ S) : cp v (outS S g) = cp v g := by
  simp [outS, cp_ins_of_not_mem S _ hv]
theorem out_mem (g : GF K n) : outS S g ∈ FiniteAdelicGLAwayFrom₂ n S := (mem_glAwayFromS_iff_component S).2 fun v hv => cp_outS_of_mem S g hv
theorem out_cont : Continuous (outS (n := n) S) :=
  continuous_id.mul ((continuous_insertComponents S).comp (continuous_pi fun v => cpC v.1)).inv
def finiteAdelicGLSplitting : GF K n ≃ₜ* FiniteAdelicGLAwayFrom₂ n S × ∀ v : S, GLv (Fin n) v.1 where
  toFun g := (⟨outS S g, out_mem S g⟩, fun v => cp v.1 g)
  invFun p := p.1.1 * ins S p.2
  left_inv g := by simp [outS]
  right_inv p := by
    have e : (fun v : S => cp v.1 (p.1.1 * ins S p.2)) = p.2 := funext fun v => by
      rw [map_mul, (mem_glAwayFromS_iff_component S).1 p.1.2 v.1 v.2, one_mul, cp_ins_of_mem]
    refine Prod.ext (Subtype.ext ?_) e
    show p.1.1 * ins S p.2 * (ins S fun v => cp v.1 (p.1.1 * ins S p.2))⁻¹ = p.1.1
    rw [e, mul_inv_cancel_right]
  map_mul' g g' := by
    refine Prod.ext (Subtype.ext (finiteAdelicGL_ext_component _ _ fun v => ?_)) (funext fun v => map_mul _ _ _)
    show cp v (outS S (g * g')) = cp v (outS S g * outS S g')
    by_cases h : v ∈ S
    · rw [cp_outS_of_mem S _ h, map_mul, cp_outS_of_mem S _ h, cp_outS_of_mem S _ h, one_mul]
    · rw [cp_outS_of_not_mem S _ h, map_mul, map_mul, cp_outS_of_not_mem S _ h, cp_outS_of_not_mem S _ h]
  continuous_toFun := ((out_cont S).subtype_mk _).prodMk (continuous_pi fun v => cpC v.1)
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul ((continuous_insertComponents S).comp continuous_snd)
theorem isSplitting_finiteAdelicGLSplitting : IsSpl (n := n) S (finiteAdelicGLSplitting S) :=
  fun g => ⟨fun _ => rfl, fun w hw => cp_outS_of_not_mem S g hw⟩
theorem exists_isSplitting_finiteAdelicGL : ∃ e, IsSpl (n := n) S e := ⟨_, isSplitting_finiteAdelicGLSplitting S⟩
theorem isTwoSidedHaarMeasure_glAwayFromS (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) [μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ :=
  have := locallyCompactGroup_finiteAdelicGL (K := K) (n := n); have := locallyCompactGroup_glAwayFromS (K := K) (n := n) S
  have : ∀ v : S, LG (GLv (Fin n) v.1) := fun v => locallyCompactGroup_localGL v.1
  have := right_fst (finiteAdelicGLSplitting S) (fun μ _ => (isTwoSidedHaarMeasure_finiteAdelicGL μ).toIsMulRightInvariant) μ
  IsTwoSidedHaarMeasure.of_right μ
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isCompact_restrictedProduct_set (S : Finset (Pl K)) (Q : ∀ v : Pl K, Set (GLv (Fin n) v)) (hQ : ∀ v, IsCompact (Q v))
    (hS : ∀ v ∉ S, Q v ⊆ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) : IsCompact {g : GF K n | ∀ v, cp v g ∈ Q v} := by
  have c1 : IsCompact (Subtype.val ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n)) : Set (FiniteAdelicGLAwayFrom₂ n S)) :=
    (isClosed_glAwayFromS S).isClosedEmbedding_subtypeVal.isCompact_preimage AutomorphicRepresentationsGL.Loc.Kf_compact
  have c2 : IsCompact (Set.univ.pi fun v : S => Q v.1) := isCompact_univ_pi fun v => hQ v.1
  have c3 := (finiteAdelicGLSplitting (n := n) S).toHomeomorph.isCompact_preimage.2 (c1.prod c2)
  refine c3.of_isClosed_subset ?_ fun g hg => ⟨?_, fun v _ => hg v.1⟩
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => (hQ v).isClosed.preimage (cpC v)
  · show outS S g ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n)
    refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => ?_
    by_cases h : v ∈ S
    · show cp v (outS S g) ∈ _
      rw [cp_outS_of_mem S g h]; exact one_mem _
    · show cp v (outS S g) ∈ _
      rw [cp_outS_of_not_mem S g h]; exact hS v h (hg v)
theorem locConstCompact_unit_indicator (S : Finset (Pl K)) : IsLocallyConstantCompactSupport₂ (one (n := n) S) := by
  classical
  let O : Set (FiniteAdelicGLAwayFrom₂ n S) := Subtype.val ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n))
  have Oc : IsCompact O := (isClosed_glAwayFromS S).isClosedEmbedding_subtypeVal.isCompact_preimage AutomorphicRepresentationsGL.Loc.Kf_compact
  have Oo : IsOpen O := LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage continuous_subtype_val
  have e : ∀ g, one S g = if g ∈ O then 1 else 0 := fun g => by
    unfold one; exact if_congr (AutomorphicRepresentationsGL.Loc.mem_Kf (g := g.1)).symm rfl rfl
  refine ⟨IsLocallyConstant.iff_isOpen_fiber.2 fun y => ?_, HasCompactSupport.intro' Oc Oc.isClosed fun g hg => by
    rw [e, if_neg hg]⟩
  by_cases h1 : y = 1
  · subst h1
    convert Oo using 1; ext g; simp [e]
  · by_cases h0 : y = 0
    · subst h0
      convert Oc.isClosed.isOpen_compl using 1; ext g; simp [e]
    · convert isOpen_empty using 1; ext g; simp only [Set.mem_preimage, e, Set.mem_singleton_iff]
      split_ifs <;> simp [Ne.symm h1, Ne.symm h0]
theorem ev_sub_one (v : Pl K) (M : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) (a b) :
    ev v ((M - 1) a b) = (M.map (ev v) - 1) a b := by simp [one_apply, apply_ite (ev v)]
theorem exists_product_nhds_one_subset (U) (hU : U ∈ 𝓝 (1 : GF K n)) : ∃ (S : Finset (Pl K)) (V : ∀ v : Pl K, Set (GLv (Fin n) v)),
    (∀ v, V v ∈ 𝓝 1) ∧ ∀ g, (∀ v ∈ S, cp v g ∈ V v) → (∀ v ∉ S, cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → g ∈ U := by
  classical
  let f : GF K n → (Fin n × Fin n) ⊕ (Fin n × Fin n) → FiniteAdeles₄ K := fun g =>
    Sum.elim (fun p => (g.val - 1) p.1 p.2) fun p => ((g⁻¹).val - 1) p.1 p.2
  have t : Tendsto id (comap f (𝓝 0)) (𝓝 (1 : GF K n)) := by
    have t0 := fun p => tendsto_pi_nhds.1 (tendsto_comap (f := f) (x := 𝓝 0)) p
    refine SymplecticTransfer.gl_closedEmb.isInducing.tendsto_nhds_iff.2 ((Prod.tendsto_iff _ _).2 ⟨?_, ?_⟩) <;>
      refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendsto_sub_nhds_zero_iff.1 ?_
    exacts [t0 (.inl (a, b)), t0 (.inr (a, b))]
  obtain ⟨W, hW, hWU⟩ := mem_comap.1 (t hU)
  rw [nhds_pi] at hW
  obtain ⟨T, N, hN, hT⟩ := Filter.mem_pi'.1 hW
  obtain ⟨p0, hp⟩ := exists_subset_nhds_of_isCompact (V := fun p => (LocalHarmonicAnalysis.FlathNumberField.idK (K := K) p : Set (FiniteAdeles₄ K)))
    (directed_of_isDirected_le fun p q (h : p ≤ q) x hx => ⟨hx.1, fun v hv => (hx.2 v (h.1 hv)).trans
      (Nat.one_div_le_one_div h.2)⟩)
    (fun p => AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.of_isClosed_subset ((LocalHarmonicAnalysis.FlathNumberField.idK p).isClosed_of_isOpen (LocalHarmonicAnalysis.FlathNumberField.isOpen_idK p))
      fun _ h => h.1) (U := ⋂ p, N p)
    (mem_nhdsSet_iff_forall.2 fun x hx => by
      obtain rfl : x = 0 := AutomorphicRepresentationsGL.ext_ev fun v => by
        rw [map_zero, ← norm_le_zero_iff]
        exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
          (Set.mem_iInter.1 hx ({v}, k)).2 v (Finset.mem_singleton_self v)
      exact iInter_mem.2 hN)
  set ε : ℝ := 1 / ((p0.2 : ℝ) + 1) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (by linarith [(p0.2.cast_nonneg : (0 : ℝ) ≤ p0.2)]) (by positivity)
  refine ⟨p0.1, fun v => {h | ∀ a b, ‖(h.val - 1) a b‖ ≤ ε ∧ ‖((h⁻¹).val - 1) a b‖ ≤ ε}, fun v => ?_, fun g h1 h2 => ?_⟩
  · have c1 : ∀ a b, ∀ᶠ h in 𝓝 (1 : GLv (Fin n) v), ‖(h.val - 1) a b‖ < ε := fun a b =>
      ((((SymplecticTransfer.gl_entry_cont a b).sub continuous_const).norm).tendsto (1 : GLv (Fin n) v)).eventually_lt_const
        (by simpa using ε0)
    have c2 : ∀ a b, ∀ᶠ h in 𝓝 (1 : GLv (Fin n) v), ‖((h⁻¹).val - 1) a b‖ < ε := fun a b =>
      ((((SymplecticTransfer.gl_inv_entry_cont a b).sub continuous_const).norm).tendsto (1 : GLv (Fin n) v)).eventually_lt_const
        (by simpa using ε0)
    filter_upwards [eventually_all.2 fun a => eventually_all.2 (c1 a), eventually_all.2 fun a => eventually_all.2 (c2 a)]
      with h e1 e2 a b using ⟨(e1 a b).le, (e2 a b).le⟩
  · have hv : ∀ v, (cp v g).val = g.val.map (ev v) := fun _ => rfl
    have hi : ∀ v, ((cp v g)⁻¹).val = (g⁻¹).val.map (ev v) := fun v => by rw [← map_inv]; rfl
    have key : ∀ p, f g p ∈ LocalHarmonicAnalysis.FlathNumberField.idK (K := K) p0 := fun p => by
      have bd : ∀ v, ‖ev v (f g p)‖ ≤ 1 ∧ (v ∈ p0.1 → ‖ev v (f g p)‖ ≤ ε) := fun v => by
        rcases p with ⟨a, b⟩ | ⟨a, b⟩
        · show ‖ev v ((g.val - 1) a b)‖ ≤ 1 ∧ (v ∈ p0.1 → ‖ev v ((g.val - 1) a b)‖ ≤ ε)
          rw [ev_sub_one, ← hv]
          by_cases h : v ∈ p0.1
          · exact ⟨((h1 v h a b).1).trans ε1, fun _ => (h1 v h a b).1⟩
          · exact ⟨SymplecticTransfer.norm_sub_le_of_le_local ((SymplecticTransfer.mem_integralGLSubgroup.1 (h2 v h)).1 a b) (SymplecticTransfer.IsIntegralMatrix₃.one a b), fun h' => absurd h' h⟩
        · show ‖ev v (((g⁻¹).val - 1) a b)‖ ≤ 1 ∧ (v ∈ p0.1 → ‖ev v (((g⁻¹).val - 1) a b)‖ ≤ ε)
          rw [ev_sub_one, ← hi]
          by_cases h : v ∈ p0.1
          · exact ⟨((h1 v h a b).2).trans ε1, fun _ => (h1 v h a b).2⟩
          · exact ⟨SymplecticTransfer.norm_sub_le_of_le_local ((SymplecticTransfer.mem_integralGLSubgroup.1 (h2 v h)).2 a b) (SymplecticTransfer.IsIntegralMatrix₃.one a b), fun h' => absurd h' h⟩
      exact ⟨AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => (bd v).1, fun v hv => (bd v).2 hv⟩
    exact hWU (hT fun p _ => Set.mem_iInter.1 (hp (key p)) p)
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rationalEmbeddingGL_injective : Function.Injective (rationalToAdelicGL₄ K (Fin n)) := fun γ γ' h => by
  rcases LocalHarmonicAnalysis.FlathNumberField.nonempty_realPlace_or_complexPlace₂ K with hw | hw
  · obtain ⟨w⟩ := hw
    have e := congrArg (fun g : GA K (Fin n) => (g.1.1 w).val) h
    exact Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.reE w).injective (congrFun (congrFun e a) b))
  · obtain ⟨w⟩ := hw
    have e := congrArg (fun g : GA K (Fin n) => (g.1.2 w).val) h
    exact Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.coE w).injective (congrFun (congrFun e a) b))
theorem logModulus_rationalPoint (γ : GL (Fin n) K) : AutomorphicRepresentationsGL.tG (rationalToAdelicGL₄ K (Fin n) γ) = 0 := by
  rw [AutomorphicRepresentationsGL.tG, AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]; simp
theorem tG_zpow_eq_mul (x : GA K (Fin n)) (k : ℤ) : AutomorphicRepresentationsGL.tG (x ^ k) = k * AutomorphicRepresentationsGL.tG x := by
  let f : GA K (Fin n) →* Multiplicative ℝ :=
    { toFun := fun g => Multiplicative.ofAdd (AutomorphicRepresentationsGL.tG g), map_one' := by simp [AutomorphicRepresentationsGL.tG, AutomorphicRepresentationsGL.adelicDet_one, AutomorphicRepresentationsGL.ideleNorm_one₂]
      map_mul' := fun a b => by simp [AutomorphicRepresentationsGL.logNormDet_mul] }
  have := map_zpow f x k
  simpa [f, zsmul_eq_mul] using congrArg Multiplicative.toAdd this
theorem scalarIdele_mul_comm (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (g : GA K (Fin n)) : scA z * g = g * scA z := AutomorphicRepresentationsGL.adelicScalar_comm z g
def RationalTimesCentralPowers₂ (c : ℝ) : Subgroup (GA K (Fin n)) where
  carrier := {g | ∃ p : GL (Fin n) K × ℤ, g = rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2}
  one_mem' := ⟨(1, 0), by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨(p.1 * q.1, p.2 + q.2), ?_⟩
    have : scA (aI c) ^ p.2 * rationalToAdelicGL₄ K (Fin n) q.1 = rationalToAdelicGL₄ K _ q.1 * scA (aI c) ^ p.2 :=
      ((Commute.zpow_left (show Commute (scA (aI c) : GA K (Fin n)) _ from scalarIdele_mul_comm _ _) p.2))
    show rationalToAdelicGL₄ K _ p.1 * _ * (rationalToAdelicGL₄ K _ q.1 * _) = rationalToAdelicGL₄ K _ (p.1 * q.1) * scA (aI c) ^ (p.2 + q.2)
    rw [map_mul, _root_.zpow_add, ← mul_assoc, mul_assoc (rationalToAdelicGL₄ K _ p.1), this]; simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(p.1⁻¹, -p.2), ?_⟩
    have : (scA (aI c) ^ p.2)⁻¹ * (rationalToAdelicGL₄ K (Fin n) p.1)⁻¹ = (rationalToAdelicGL₄ K _ p.1)⁻¹ * (scA (aI c) ^ p.2)⁻¹ :=
      (Commute.inv_inv (Commute.zpow_left (show Commute (scA (aI c) : GA K (Fin n)) _ from scalarIdele_mul_comm _ _) p.2))
    show _ = rationalToAdelicGL₄ K _ p.1⁻¹ * scA (aI c) ^ (-p.2)
    rw [_root_.mul_inv_rev, this, map_inv, _root_.zpow_neg]
theorem Gam_eq (c : ℝ) : Gam K n c = RationalTimesCentralPowers₂ c := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro _ ⟨γ, rfl⟩; exact ⟨(γ, 0), by simp⟩
  · exact Subgroup.zpowers_le.2 (show scA (aI c) ∈ RationalTimesCentralPowers₂ (K := K) (n := n) c from ⟨(1, 1), by simp⟩)
  · rintro _ ⟨p, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left ⟨p.1, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
theorem mem_Gam {c : ℝ} {g : GA K (Fin n)} : g ∈ Gam K n c ↔ ∃ p : GL (Fin n) K × ℤ, g = rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2 := by
  rw [Gam_eq]; rfl
theorem countable_rationalLattice (c : ℝ) : Countable (Gam K n c) := by
  have : (Gam K n c : Set (GA K (Fin n))) ⊆ Set.range fun p : GL (Fin n) K × ℤ => rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2 :=
    fun g h => let ⟨p, e⟩ := mem_Gam.1 h; ⟨p, e.symm⟩
  exact ((Set.countable_range _).mono this).to_subtype
theorem tG_ratG_mul_scA_zpow (hn : 0 < n) (c : ℝ) (p : GL (Fin n) K × ℤ) : AutomorphicRepresentationsGL.tG (rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2) = p.2 * c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [AutomorphicRepresentationsGL.logNormDet_mul, logModulus_rationalPoint, tG_zpow_eq_mul, AutomorphicRepresentationsGL.tG_scA_aI, zero_add]
theorem mem_rationalLattice_iff_existsUnique (hn : 0 < n) (c : ℝ) (hc : 0 < c) (g : GA K (Fin n)) :
    g ∈ Gam K n c ↔ ∃! p : GL (Fin n) K × ℤ, g = rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2 := by
  refine ⟨fun h => ?_, fun ⟨p, e, _⟩ => mem_Gam.2 ⟨p, e⟩⟩
  obtain ⟨p, rfl⟩ := mem_Gam.1 h
  refine ⟨p, rfl, fun q e => ?_⟩
  have e : rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2 = rationalToAdelicGL₄ K _ q.1 * scA (aI c) ^ q.2 := e
  have k : q.2 = p.2 := by
    have := congrArg AutomorphicRepresentationsGL.tG e
    rw [tG_ratG_mul_scA_zpow hn, tG_ratG_mul_scA_zpow hn] at this
    exact_mod_cast (mul_right_cancel₀ hc.ne' this).symm
  rw [k] at e
  exact Prod.ext (rationalEmbeddingGL_injective (mul_right_cancel e).symm) k
theorem finite_isCompact_inter_rationalLattice (hn : 0 < n) (c : ℝ) (hc : 0 < c) (Q : Set (GA K (Fin n))) (hQ : IsCompact Q) :
    (Q ∩ Gam K n c : Set (GA K (Fin n))).Finite := by
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (AutomorphicRepresentationsGL.continuous_logNormDet (K := K) (ι := Fin n)).continuousOn
  let M : ℤ := ⌈C / c⌉
  refine (Set.Finite.biUnion (Finset.Icc (-M) M).finite_toSet fun k _ =>
    ((AutomorphicRepresentationsGL.rat_finite (hQ.image (continuous_mul_const (scA (aI c) ^ k)⁻¹))).image
      fun γ => rationalToAdelicGL₄ K (Fin n) γ * scA (aI c) ^ k)).subset ?_
  rintro g ⟨gQ, gG⟩
  obtain ⟨p, rfl⟩ := mem_Gam.1 gG
  have b := hC _ gQ
  rw [tG_ratG_mul_scA_zpow hn, Real.norm_eq_abs, abs_mul, abs_of_pos hc] at b
  have b' : |(p.2 : ℝ)| ≤ C / c := (le_div_iff₀ hc).2 b
  have : p.2 ∈ Finset.Icc (-M) M := by
    have h1 : (|p.2| : ℝ) ≤ M := by exact b'.trans (Int.le_ceil _)
    have h2 : |p.2| ≤ M := by exact_mod_cast h1
    exact Finset.mem_Icc.2 (abs_le.1 h2)
  exact Set.mem_biUnion this ⟨p.1, ⟨_, gQ, by simp⟩, rfl⟩
theorem closedX (U) (hU : U ∈ AdelicUnipotentRadicals K n) : IsClosed (U : Set (GA K (Fin n))) := by
  obtain ⟨c, -, rfl⟩ := hU
  have e : ((AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) fun a => if a ≤ c then 1 else 0 : Subgroup _) : Set (GA K (Fin n))) =
      (⋂ w, (fun g : GA K (Fin n) => (g.1.1 w).val) ⁻¹' {M | SymplecticTransfer.Rad (fun a => if a ≤ c then 1 else 0) M}) ∩
      ((⋂ w, (fun g : GA K (Fin n) => (g.1.2 w).val) ⁻¹' {M | SymplecticTransfer.Rad (fun a => if a ≤ c then 1 else 0) M}) ∩
      ((fun g : GA K (Fin n) => g.2.val) ⁻¹' {M | SymplecticTransfer.Rad (fun a => if a ≤ c then 1 else 0) M})) := by
    ext g; simp [AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  rw [e]
  refine (isClosed_iInter fun w => (SymplecticTransfer.rad_closed _).preimage ?_).inter
    ((isClosed_iInter fun w => (SymplecticTransfer.rad_closed _).preimage ?_).inter ((SymplecticTransfer.rad_closed _).preimage ?_))
  · exact Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.fst)
  · exact Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.snd)
  · exact Units.continuous_val.comp continuous_snd
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal Pointwise
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
theorem strict {H : Type} [Group H] [MeasurableSpace H] [MeasurableSingletonClass H] (Γ : Subgroup H) (D : Set H)
    (h : ∀ ν : Measure H, IsFundamentalDomain Γ D ν) (x : H) : ∃! g : Γ, g • x ∈ D := by
  obtain ⟨g, hg⟩ : ∃ g : Γ, g • x ∈ D := by
    have := (h (Measure.dirac x)).ae_covers
    rw [ae_dirac_eq] at this
    exact this
  refine ⟨g, hg, fun g' hg' => by_contra fun ne => ?_⟩
  have d := (h (Measure.dirac x)).aedisjoint (show g'⁻¹ ≠ g⁻¹ from fun e => ne (inv_injective e))
  have : (Measure.dirac x) ((g'⁻¹ • D) ∩ (g⁻¹ • D)) = 1 := by
    rw [Measure.dirac_apply]
    simp [Set.mem_smul_set_iff_inv_smul_mem, hg, hg']
  rw [show (Measure.dirac x) ((g'⁻¹ • D) ∩ (g⁻¹ • D)) = 0 from d] at this
  exact zero_ne_one this
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem pj_ratG_mul_scA_zpow_mul (hn : 0 < n) (c : ℝ) (δ : GL (Fin n) K) (k : ℤ) (x : GA K (Fin n)) :
    AutomorphicRepresentationsGL.pj (rationalToAdelicGL₄ K _ δ * scA (aI c) ^ k * x) = ⟨rationalToAdelicGL₄ K _ δ, AutomorphicRepresentationsGL.rat_mem δ⟩ * AutomorphicRepresentationsGL.pj x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have a1 : AutomorphicRepresentationsGL.pj (scA (aI c) : GA K (Fin n)) = 1 := Subtype.ext (by
    simp [AutomorphicRepresentationsGL.pj, AutomorphicRepresentationsGL.tG_scA_aI, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one])
  have ak : AutomorphicRepresentationsGL.pj (scA (aI c) ^ k : GA K (Fin n)) = 1 := by
    have := map_zpow (LocalHarmonicAnalysis.NumberFieldFlath.pjH (K := K) (n := n)) (scA (aI c)) k
    rw [show LocalHarmonicAnalysis.NumberFieldFlath.pjH (scA (aI c)) = AutomorphicRepresentationsGL.pj (scA (aI c) : GA K (Fin n)) from rfl, a1, _root_.one_zpow] at this
    exact this
  rw [AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_mul, ak, mul_one, AutomorphicRepresentationsGL.normOneProj_coe ⟨_, AutomorphicRepresentationsGL.rat_mem δ⟩]
theorem fd_fin (hn : 0 < n) (c : ℝ) (hc : 0 < c) (μ : Measure (GA K (Fin n))) [μ.IsHaarMeasure] :
    ∃ D, (∀ ν, IsFundamentalDomain (Gam K n c) D ν) ∧ μ D < ⊤ := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨D1, D1m, hD1⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 K (Fin n))
  let μ1 : Measure (AutomorphicRepresentationsGL.G1 K (Fin n)) := Measure.haar
  have f1 : μ1 D1 < ⊤ := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ1 D1 inferInstance (hD1 μ1)).1
  let D : Set (GA K (Fin n)) := {x | AutomorphicRepresentationsGL.pj x ∈ D1 ∧ AutomorphicRepresentationsGL.tG x ∈ Set.Ico 0 c}
  have Dm : MeasurableSet D :=
    (D1m.preimage AutomorphicRepresentationsGL.continuous_normOneProj.measurable).inter (measurableSet_Ico.preimage AutomorphicRepresentationsGL.continuous_logNormDet.measurable)
  refine ⟨D, fun ν => IsFundamentalDomain.mk' Dm.nullMeasurableSet fun x => ?_, ?_⟩
  · obtain ⟨g1, hg1, u1⟩ := strict _ _ hD1 (AutomorphicRepresentationsGL.pj x)
    obtain ⟨δ, hδ⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 g1.2
    have g1e : (g1 : AutomorphicRepresentationsGL.G1 K (Fin n)) = ⟨rationalToAdelicGL₄ K _ δ, AutomorphicRepresentationsGL.rat_mem δ⟩ := Subtype.ext hδ.symm
    set k : ℤ := -⌊AutomorphicRepresentationsGL.tG x / c⌋ with hk
    have mem : ∀ (γ : Gam K n c) (p : GL (Fin n) K × ℤ), γ.1 = rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2 →
        (γ • x ∈ D ↔ (⟨rationalToAdelicGL₄ K _ p.1, AutomorphicRepresentationsGL.rat_mem p.1⟩ : AutomorphicRepresentationsGL.G1 K (Fin n)) * AutomorphicRepresentationsGL.pj x ∈ D1 ∧
          (p.2 : ℝ) * c + AutomorphicRepresentationsGL.tG x ∈ Set.Ico 0 c) := fun γ p e => by
      show AutomorphicRepresentationsGL.pj (γ.1 * x) ∈ D1 ∧ AutomorphicRepresentationsGL.tG (γ.1 * x) ∈ Set.Ico 0 c ↔ _
      rw [e, pj_ratG_mul_scA_zpow_mul hn, AutomorphicRepresentationsGL.logNormDet_mul, tG_ratG_mul_scA_zpow hn]
    have hfl : ∀ m : ℤ, (m : ℝ) * c + AutomorphicRepresentationsGL.tG x ∈ Set.Ico 0 c ↔ m = k := fun m => by
      have : (m : ℝ) * c + AutomorphicRepresentationsGL.tG x ∈ Set.Ico 0 c ↔ ⌊AutomorphicRepresentationsGL.tG x / c⌋ = -m := by
        rw [Int.floor_eq_iff, Set.mem_Ico]; push_cast; rw [le_div_iff₀ hc, div_lt_iff₀ hc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
      rw [this, hk]; omega
    refine ⟨⟨rationalToAdelicGL₄ K _ δ * scA (aI c) ^ k, mem_Gam.2 ⟨(δ, k), rfl⟩⟩,
      (mem _ (δ, k) rfl).2 ⟨?_, (hfl k).2 rfl⟩, fun γ hγ => ?_⟩
    · rw [← g1e]; exact hg1
    · obtain ⟨p, e⟩ := mem_Gam.1 γ.2
      obtain ⟨h1, h2⟩ := (mem γ p e).1 hγ
      have := u1 ⟨⟨rationalToAdelicGL₄ K _ p.1, AutomorphicRepresentationsGL.rat_mem p.1⟩, p.1, rfl⟩ h1
      have e1 : rationalToAdelicGL₄ K _ p.1 = rationalToAdelicGL₄ K _ δ := (congrArg (fun g : AutomorphicRepresentationsGL.Γ1 K (Fin n) => g.1.1) this).trans hδ.symm
      exact Subtype.ext (by rw [e, e1, (hfl p.2).1 h2])
  · borelize (Multiplicative ℝ)
    let l : Measure (Multiplicative ℝ) := Measure.haar
    let E : Set (Multiplicative ℝ) := {t | t.toAdd ∈ Set.Ico 0 c}
    have Em : MeasurableSet E := measurableSet_Ico.preimage continuous_toAdd.measurable
    have El : l E < ⊤ := by
      refine (measure_mono fun t ht => ?_).trans_lt ((isCompact_Icc (a := (0 : ℝ)) (b := c)).image
        continuous_ofAdd).measure_lt_top
      exact ⟨t.toAdd, Set.Ico_subset_Icc_self ht, rfl⟩
    let eK := LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n
    have em : Measurable eK := eK.continuous.measurable
    let μ' := (l.prod μ1).map eK
    have : μ'.IsHaarMeasure := eK.isHaarMeasure_map _
    have pre : eK ⁻¹' D = E ×ˢ D1 := by
      ext z
      have h := eK.symm_apply_apply z
      have h1 : AutomorphicRepresentationsGL.pj (eK z) = z.2 := congrArg Prod.snd h
      have h2 : Multiplicative.ofAdd (AutomorphicRepresentationsGL.tG (eK z)) = z.1 := congrArg Prod.fst h
      simp only [Set.mem_preimage, D, Set.mem_setOf_eq, h1, Set.mem_prod, E, and_comm]
      rw [← h2]; exact and_comm
    have e1 : μ' D < ⊤ := by
      rw [Measure.map_apply em Dm, pre, Measure.prod_prod]
      exact ENNReal.mul_lt_top El f1
    rw [Measure.isMulLeftInvariant_eq_smul μ μ', Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top e1
theorem fdX (hn : 0 < n) (c : ℝ) (hc : 0 < c) (μ : Measure (GA K (Fin n))) [μ.IsHaarMeasure] :
    (∃ D, IsFundamentalDomain (Gam K n c) D μ) ∧ ∀ D, IsFundamentalDomain (Gam K n c) D μ → μ D < ⊤ := by
  haveI := countable_rationalLattice (K := K) (n := n) c
  obtain ⟨D, hD, f⟩ := fd_fin hn c hc μ
  exact ⟨⟨D, hD μ⟩, fun D' hD' => (hD'.measure_eq (hD μ)).trans_lt f⟩
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
theorem isEmbedding_val_generalLinearGroup {𝕜 : Type} [NormedField 𝕜] {n : ℕ} :
    Topology.IsEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 hA).ne_zero)).continuousWithinAt) fun u => by simp
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem dense_S (S : Finset (Pl K)) : DenseRange fun a : K => fun v : S => toV v.1 a := by
  classical
  have surj : Function.Surjective fun x : FiniteAdeles₄ K => fun v : S => ev v.1 x := fun y =>
    ⟨AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => if h : v ∈ S then y ⟨v, h⟩ else 0)
      ((S.finite_toSet.eventually_cofinite_notMem).mono fun v hv => by
        rw [dif_neg (show v ∉ S from fun h => hv h)]; simp),
      funext fun v => by simp [dif_pos v.2]⟩
  exact surj.denseRange.comp AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (continuous_pi fun v => AutomorphicRepresentationsGL.ev_cont v.1)
theorem waX (S : Finset (Pl K)) : DenseRange fun γ : GL (Fin n) K => fun v : S => cp v.1 (rationalToAdelicGL₄ K _ γ).2 := by
  classical
  intro y
  rw [mem_closure_iff]
  intro U hU yU
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨_, ?_, 1, rfl⟩
    have : (fun v : S => cp v.1 (rationalToAdelicGL₄ K (Fin n) 1).2) = y := Subsingleton.elim _ _
    show (fun v : S => cp v.1 (rationalToAdelicGL₄ K (Fin n) 1).2) ∈ U
    rw [this]; exact yU
  have emb : Topology.IsEmbedding fun z : (∀ v : S, GLv (Fin n) v.1) => fun v => (z v).val :=
    Topology.IsEmbedding.piMap fun _ => isEmbedding_val_generalLinearGroup
  obtain ⟨W, hW, e⟩ := emb.isInducing.isOpen_iff.1 hU
  let W' := W ∩ {X : ∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1) | ∀ v, (X v).det ≠ 0}
  have W'o : IsOpen W' := hW.inter (by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v =>
      isOpen_ne_fun ((continuous_apply v).matrix_det) continuous_const)
  have yW : (fun v => (y v).val) ∈ W' := ⟨by rw [← e] at yU; exact yU, fun v => (y v).det_ne_zero⟩
  have d : DenseRange fun M : Matrix (Fin n) (Fin n) K => fun v : S => M.map (toV v.1) := by
    have := DenseRange.piMap fun _ : Fin n => DenseRange.piMap fun _ : Fin n => dense_S (K := K) S
    let f : (Fin n → Fin n → ∀ v : S, Fv K v.1) → (∀ v : S, Matrix (Fin n) (Fin n) (Fv K v.1)) := fun X v => of fun i j => X i j v
    have fc : Continuous f := continuous_pi fun v => continuous_matrix fun i j =>
      (continuous_apply v).comp ((continuous_apply j).comp (continuous_apply i))
    have fs : Function.Surjective f := fun Y => ⟨fun i j v => Y v i j, rfl⟩
    exact (fs.denseRange.comp this fc).mono (by rintro _ ⟨M, rfl⟩; exact ⟨M, rfl⟩)
  obtain ⟨_, hX, M, rfl⟩ := d.inter_open_nonempty W' W'o ⟨_, yW⟩
  obtain ⟨v0⟩ := hS
  have hdet : M.det ≠ 0 := fun h0 => hX.2 v0 (by
    show (M.map (toV v0.1)).det = 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])
  refine ⟨_, ?_, ⟨GeneralLinearGroup.mkOfDetNeZero M hdet, rfl⟩⟩
  rw [← e]
  exact hX.1
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal Pointwise
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem galoisConj_mem_rationalLattice (τ : K ≃+* K) (c : ℝ) {x : GA K (Fin n)} (h : x ∈ Gam K n c) : AutomorphicRepresentationsGL.cjG τ x ∈ Gam K n c := by
  obtain ⟨p, rfl⟩ := mem_Gam.1 h
  refine mem_Gam.2 ⟨(GeneralLinearGroup.map τ.toRingHom p.1, p.2), ?_⟩
  rw [AutomorphicRepresentationsGL.adelicTransport_mul]
  change _ * (AutomorphicRepresentationsGL.cjE τ : GA K (Fin n) ≃ₜ* GA K (Fin n)) (scA (aI c) ^ p.2) = _
  rw [map_zpow]
  change AutomorphicRepresentationsGL.cjG τ (rationalToAdelicGL₄ K _ p.1) * AutomorphicRepresentationsGL.cjG τ (scA (aI c)) ^ p.2 = _
  rw [AutomorphicRepresentationsGL.adelicTransport_rational, AutomorphicRepresentationsGL.adelicTransport_adelicScalar, AutomorphicRepresentationsGL.ideleTransport_archIdele]
theorem gam_iff (τ : K ≃+* K) (c : ℝ) (x : GA K (Fin n)) : x ∈ Gam K n c ↔ AutomorphicRepresentationsGL.cjG τ x ∈ Gam K n c :=
  ⟨galoisConj_mem_rationalLattice τ c, fun h => AutomorphicRepresentationsGL.adelicTransport_symm_apply τ x ▸ galoisConj_mem_rationalLattice τ.symm c h⟩
theorem rad_iff (τ : K ≃+* K) {wt : Fin n → ℤ} (u : GA K (Fin n)) :
    u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) wt ↔ AutomorphicRepresentationsGL.cjG τ u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) wt :=
  ⟨AutomorphicRepresentationsGL.adelicTransport_mem_unipotentRadical τ, fun h => AutomorphicRepresentationsGL.adelicTransport_symm_apply τ u ▸ AutomorphicRepresentationsGL.adelicTransport_mem_unipotentRadical τ.symm h⟩
theorem exists_mem_NA_cjG_iff (τ : K ≃+* K) : ∀ U ∈ AdelicUnipotentRadicals K n, ∃ U' ∈ AdelicUnipotentRadicals K n, ∀ u, u ∈ U ↔ AutomorphicRepresentationsGL.cjG τ u ∈ U' := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨_, ⟨c, hc, rfl⟩, rad_iff τ⟩
theorem fd_pos {c : ℝ} [Countable (Gam K n c)] (μ : Measure (GA K (Fin n))) [μ.IsHaarMeasure] {D : Set (GA K (Fin n))}
    (hD : IsFundamentalDomain (Gam K n c) D μ) : μ D ≠ 0 := fun h0 => by
  have := locallyCompactGroup_adelicGL (K := K) (n := n)
  have h := hD.measure_eq_tsum' Set.univ
  have : μ Set.univ = 0 := by
    rw [h]
    refine ENNReal.tsum_eq_zero.2 fun g => le_antisymm ((measure_mono Set.inter_subset_right).trans ?_) bot_le
    rw [measure_smul]; exact h0.le
  exact (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' this
theorem galoisConj_isAutomorphism_adelicGL (hn : 0 < n) (c : ℝ) (hc : 0 < c) (μ : Measure (GA K (Fin n))) [μ.IsHaarMeasure] (σ : K ≃+* K) :
    Aut (Gam K n c) (AdelicUnipotentRadicals K n) μ (AutomorphicRepresentationsGL.cjE σ) := by
  have := locallyCompactGroup_adelicGL (K := K) (n := n)
  haveI := countable_rationalLattice (K := K) (n := n) c
  let θ : GA K (Fin n) ≃ₜ* GA K (Fin n) := AutomorphicRepresentationsGL.cjE σ
  have hΓ : ∀ x, x ∈ Gam K n c ↔ θ x ∈ Gam K n c := gam_iff σ c
  have hΓ' : ∀ x, x ∈ Gam K n c ↔ θ.symm x ∈ Gam K n c := gam_iff σ.symm c
  refine ⟨?_, fun γ => (hΓ γ).symm, fun f _ _ => ⟨fun h => ?_, fun h => AutomorphicRepresentationsGL.cuspidal_iso θ hΓ (exists_mem_NA_cjG_iff σ) h⟩⟩
  · obtain ⟨D, hD, fin⟩ := fd_fin hn c hc μ
    have me : MeasurableEmbedding (θ : GA K (Fin n) → GA K (Fin n)) := θ.toHomeomorph.measurableEmbedding
    have me' : Measurable (θ.symm : GA K (Fin n) → GA K (Fin n)) := θ.symm.continuous.measurable
    have hθD : IsFundamentalDomain (Gam K n c) (θ '' D) μ := by
      have := AutomorphicRepresentationsGL.fd_iso θ hΓ (hD (μ.map θ.symm))
      rwa [Measure.map_map me.measurable me',
        show (θ ∘ θ.symm : GA K (Fin n) → GA K (Fin n)) = id from funext θ.apply_symm_apply, Measure.map_id] at this
    have e1 : μ (θ '' D) = μ D := hθD.measure_eq (hD μ)
    have : (μ.map θ).IsHaarMeasure := θ.isHaarMeasure_map μ
    have e2 : (μ.map θ) (θ '' D) = μ D := by
      rw [me.map_apply]
      exact congrArg μ (θ.injective.preimage_image D)
    have hs := Measure.isMulLeftInvariant_eq_smul (μ.map θ) μ
    rw [hs, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, e1] at e2
    have p0 := fd_pos μ (hD μ)
    have s1 : ((Measure.haarScalarFactor (μ.map θ) μ : NNReal) : ℝ≥0∞) = 1 :=
      (ENNReal.mul_left_inj p0 fin.ne).1 (by rw [e2, one_mul])
    rw [hs, show Measure.haarScalarFactor (μ.map θ) μ = 1 from by exact_mod_cast s1, one_smul]
  · have := AutomorphicRepresentationsGL.cuspidal_iso θ.symm hΓ' (exists_mem_NA_cjG_iff σ.symm) h
    convert this using 1
    funext x; show f x = f (θ (θ.symm x)); rw [θ.apply_symm_apply]
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem component_localEmbedding₂ (v : Pl K) (m : GLv (Fin n) v) : cp v (finitePlaceEmbeddingGL v m).2 = m := AutomorphicRepresentationsGL.Loc.cp_jF_snd v m
theorem component_localInclusion_of_ne {v w : Pl K} (h : w ≠ v) (m : GLv (Fin n) v) : cp w (finitePlaceEmbeddingGL v m).2 = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h m
theorem conj_localInclusion (v : Pl K) (m : GLv (Fin n) v) (y : GA K (Fin n)) :
    y⁻¹ * finitePlaceEmbeddingGL v m * y = finitePlaceEmbeddingGL v ((cp v y.2)⁻¹ * m * cp v y.2) := by
  refine Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (finiteAdelicGL_ext_component _ _ fun w => ?_)
  show cp w (y.2⁻¹ * (finitePlaceEmbeddingGL v m).2 * y.2) = cp w (finitePlaceEmbeddingGL v _).2
  by_cases h : w = v
  · subst h; rw [component_localEmbedding₂ w ((cp w y.2)⁻¹ * m * cp w y.2)]; simp only [map_mul, map_inv, component_localEmbedding₂]
  · rw [component_localInclusion_of_ne h]; simp only [map_mul, map_inv, component_localInclusion_of_ne h]; group
theorem mul_localInclusion_comm (v : Pl K) (m : GLv (Fin n) v) (k : GA K (Fin n)) (hk : cp v k.2 = 1) :
    k * finitePlaceEmbeddingGL v m = finitePlaceEmbeddingGL v m * k := by
  refine Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (finiteAdelicGL_ext_component _ _ fun w => ?_)
  show cp w (k.2 * (finitePlaceEmbeddingGL v m).2) = cp w ((finitePlaceEmbeddingGL v m).2 * k.2)
  by_cases h : w = v
  · subst h; simp only [map_mul, component_localEmbedding₂]; rw [hk]; group
  · simp only [map_mul, component_localInclusion_of_ne h]; group
theorem unipotentRadical_of_components {wt : Fin n → ℤ} (g : GF K n) (h : ∀ w, SymplecticTransfer.Rad wt (cp w g).val) : SymplecticTransfer.Rad wt g.val :=
  fun a b hab => AutomorphicRepresentationsGL.ext_ev fun w => by
    have := h w a b hab
    rw [show (cp w g).val a b = ev w (g.val a b) from rfl] at this
    rw [this]; by_cases e : a = b <;> simp [Matrix.one_apply, e]
theorem jF_mem_radA {wt : Fin n → ℤ} (v : Pl K) (m : GLv (Fin n) v) (hm : SymplecticTransfer.Rad wt m.val) :
    finitePlaceEmbeddingGL v m ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) wt := by
  refine AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.2 ⟨fun w => ?_, fun w => ?_, unipotentRadical_of_components _ fun w => ?_⟩
  · rw [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]; exact SymplecticTransfer.Rad.one wt
  · rw [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]; exact SymplecticTransfer.Rad.one wt
  · by_cases h : w = v
    · subst h; show SymplecticTransfer.Rad wt (cp w (finitePlaceEmbeddingGL w m).2).val; rw [component_localEmbedding₂]; exact hm
    · show SymplecticTransfer.Rad wt (cp w (finitePlaceEmbeddingGL v m).2).val; rw [component_localInclusion_of_ne h]; exact SymplecticTransfer.Rad.one wt
theorem cp_mem_radGL {wt : Fin n → ℤ} (v : Pl K) {u : GA K (Fin n)} (hu : u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) wt) :
    cp v u.2 ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv K v) :=
  SymplecticTransfer.mem_unipotentRadicalGL.2 ((AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 hu).2.2.map (ev v))
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cuspFnX (v : Pl K) (ψ : GA K (Fin n) → ℂ) (f : GLv (Fin n) v → ℂ) (hψ : ∀ g x, ψ (g * finitePlaceEmbeddingGL v x) = ψ g)
    (hf : CuspLoc f) (hc : Continuous fun g : GA K (Fin n) => ψ g * f (cp v g.2))
    (hs : HasCompactSupport fun g : GA K (Fin n) => ψ g * f (cp v g.2)) :
    CuspFn (AdelicUnipotentRadicals K n) fun g : GA K (Fin n) => ψ g * f (cp v g.2) := by
  intro U hU ν hν x y
  haveI := hν
  obtain ⟨c, hcb, rfl⟩ := hU
  set φ := fun g : GA K (Fin n) => ψ g * f (cp v g.2) with hφ
  have := locallyCompactGroup_adelicGL (K := K) (n := n)
  have := locallyCompactGroup_localGL (n := n) v
  let wt : Fin n → ℤ := fun a => if a ≤ c then 1 else 0
  let R := AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) wt
  have Rc : IsClosed (R : Set (GA K (Fin n))) := closedX R ⟨c, hcb, rfl⟩
  haveI : LocallyCompactSpace R := Rc.locallyCompactSpace
  let N := SymplecticTransfer.unipotentRadicalGL wt (Fv K v)
  haveI : LocallyCompactSpace N := (SymplecticTransfer.isClosed_unipotentRadicalGL wt).locallyCompactSpace
  let p : R →* GLv (Fin n) v := (cp v).comp ((MonoidHom.snd _ _).comp R.subtype)
  have pc : Continuous p := (cpC v).comp (continuous_snd.comp continuous_subtype_val)
  let Kp := p.ker
  have Kc : IsClosed (Kp : Set R) := by
    have : (Kp : Set R) = p ⁻¹' {1} := by ext; simp [Kp, MonoidHom.mem_ker]
    rw [this]; exact isClosed_singleton.preimage pc
  haveI : LocallyCompactSpace Kp := Kc.locallyCompactSpace
  letI : MeasurableSpace Kp := borel _
  haveI : BorelSpace Kp := ⟨rfl⟩
  letI : MeasurableSpace N := borel _
  haveI : BorelSpace N := ⟨rfl⟩
  let s : N → R := fun m => ⟨finitePlaceEmbeddingGL v m.1, jF_mem_radA v m.1 (SymplecticTransfer.mem_unipotentRadicalGL.1 m.2)⟩
  have sc : Continuous s := ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp continuous_subtype_val).subtype_mk _
  have pmem : ∀ u : R, p u ∈ N := fun u => cp_mem_radGL v u.2
  have ps : ∀ m, p (s m) = m.1 := fun m => component_localEmbedding₂ v m.1
  have kmem : ∀ u : R, u * (s ⟨p u, pmem u⟩)⁻¹ ∈ Kp := fun u => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ps, mul_inv_cancel]
  let e : Kp × N ≃ₜ* R :=
    { toFun := fun z => z.1.1 * s z.2
      invFun := fun u => (⟨_, kmem u⟩, ⟨p u, pmem u⟩)
      left_inv := fun z => by
        have hp : p (z.1.1 * s z.2) = z.2.1 := by rw [map_mul, MonoidHom.mem_ker.1 z.1.2, ps, one_mul]
        have : (⟨p (z.1.1 * s z.2), pmem _⟩ : N) = z.2 := Subtype.ext hp
        refine Prod.ext (Subtype.ext ?_) this
        show z.1.1 * s z.2 * (s ⟨p (z.1.1 * s z.2), _⟩)⁻¹ = z.1.1
        rw [this, mul_inv_cancel_right]
      right_inv := fun u => inv_mul_cancel_right _ _
      map_mul' := fun a b => Subtype.ext (by
        have cm := mul_localInclusion_comm v a.2.1 b.1.1.1 (MonoidHom.mem_ker.1 b.1.2)
        show a.1.1.1 * b.1.1.1 * finitePlaceEmbeddingGL v (a.2.1 * b.2.1) = a.1.1.1 * finitePlaceEmbeddingGL v a.2.1 * (b.1.1.1 * finitePlaceEmbeddingGL v b.2.1)
        rw [map_mul, mul_assoc, ← mul_assoc b.1.1.1, cm]; simp only [mul_assoc])
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul (sc.comp continuous_snd)
      continuous_invFun := ((continuous_id.mul (sc.comp (pc.subtype_mk _)).inv).subtype_mk _).prodMk
        (pc.subtype_mk _) }
  have he : ∀ z, (e z).1 = z.1.1.1 * finitePlaceEmbeddingGL v z.2.1 := fun _ => rfl
  let ν1 : Measure Kp := Measure.haar
  let ν2 : Measure N := Measure.haar
  haveI : ν1.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure Kp).IsHaarMeasure
  haveI : ν2.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure N).IsHaarMeasure
  haveI : SFinite ν1 := inferInstanceAs (SFinite (Measure.haar : Measure Kp))
  haveI : SFinite ν2 := inferInstanceAs (SFinite (Measure.haar : Measure N))
  let lam := (ν1.prod ν2).map e
  haveI : lam.IsHaarMeasure := e.isHaarMeasure_map _
  have me : MeasurableEmbedding (e : Kp × N → R) := e.toHomeomorph.measurableEmbedding
  rw [Measure.isMulLeftInvariant_eq_smul ν lam, integral_smul_nnreal_measure, me.integral_map]
  have gc : Continuous fun z : Kp × N => φ (x * (e z).1 * y) :=
    hc.comp ((continuous_const.mul (continuous_subtype_val.comp e.continuous)).mul continuous_const)
  have gs : HasCompactSupport fun z : Kp × N => φ (x * (e z).1 * y) := by
    have ce : Topology.IsClosedEmbedding fun z : Kp × N => x * (e z).1 * y :=
      ((Homeomorph.mulRight y).isClosedEmbedding.comp (Homeomorph.mulLeft x).isClosedEmbedding).comp
        (Rc.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding)
    exact hs.comp_isClosedEmbedding ce
  rw [integral_prod _ (gc.integrable_of_hasCompactSupport gs)]
  have inner : ∀ k : Kp, ∫ m : N, φ (x * (e (k, m)).1 * y) ∂ν2 = 0 := fun k => by
    have hk : cp v k.1.1.2 = 1 := MonoidHom.mem_ker.1 k.2
    have pt : ∀ m : N, φ (x * (e (k, m)).1 * y) = ψ (x * k.1.1 * y) * f (cp v x.2 * m.1 * cp v y.2) := fun m => by
      rw [he]
      show ψ (x * (k.1.1 * finitePlaceEmbeddingGL v m.1) * y) * f (cp v (x * (k.1.1 * finitePlaceEmbeddingGL v m.1) * y).2) = _
      have e1 : x * (k.1.1 * finitePlaceEmbeddingGL v m.1) * y = x * k.1.1 * y * finitePlaceEmbeddingGL v ((cp v y.2)⁻¹ * m.1 * cp v y.2) := by
        rw [← conj_localInclusion]; group
      rw [e1, hψ]
      congr 2
      simp only [Prod.snd_mul, map_mul, component_localEmbedding₂, hk]
      group
    simp only [pt]
    rw [integral_const_mul, hf c hcb ν2 inferInstance (cp v x.2) (cp v y.2), mul_zero]
  simp [inner]
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate ContDiff
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev ArchimedeanEntrySpace (K : Type) [Field K] [NumberField K] (n : ℕ) : Type :=
  (RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ)
def ent (g : ArchimedeanGL₄ K n) : ArchimedeanEntrySpace K n := (fun w i j => (g.1 w).val i j, fun w i j => (g.2 w).val i j)
theorem ent_cont : Continuous (ent (K := K) (n := n)) :=
  (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j =>
    (SymplecticTransfer.gl_entry_cont i j).comp ((continuous_apply w).comp continuous_fst)).prodMk
  (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j =>
    (SymplecticTransfer.gl_entry_cont i j).comp ((continuous_apply w).comp continuous_snd))
theorem ent_emb : Topology.IsEmbedding (ent (K := K) (n := n)) :=
  (Topology.IsEmbedding.piMap fun _ => AutomorphicRepresentationsGL.gl_emb).prodMap (Topology.IsEmbedding.piMap fun _ => AutomorphicRepresentationsGL.gl_emb)
theorem eq_comp_ent {a : ArchimedeanGL₄ K n → ℂ} {Φ : ArchimedeanEntrySpace K n → ℂ} (h : ∀ g, a g = Φ (ent g)) : a = Φ ∘ ent := funext h
theorem exists_smooth_bump_archimedeanGL (U) (hU : U ∈ 𝓝 (1 : ArchimedeanGL₄ K n)) : ∃ a : ArchimedeanGL₄ K n → ℂ, SmI a ∧ Function.support a ⊆ U ∧
    (∀ x, 0 ≤ (a x).re ∧ (a x).im = 0) ∧ a 1 = 1 := by
  obtain ⟨C, hC1, hCU, hC⟩ := local_compact_nhds hU
  rw [ent_emb.isInducing.nhds_eq_comap] at hC1
  obtain ⟨W, hW, hWC⟩ := mem_comap.1 hC1
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hW
  let β : ContDiffBump (ent (1 : ArchimedeanGL₄ K n)) := ⟨r / 2, r, by positivity, by linarith⟩
  have hsupp : ∀ g, β.toFun (ent g) ≠ 0 → g ∈ C := fun g h => by
    have : ent g ∈ Function.support β.toFun := h
    rw [β.support_eq] at this
    exact hWC (hr this)
  refine ⟨fun g => (β.toFun (ent g) : ℂ), ⟨HasCompactSupport.intro' hC hC.isClosed fun g hg => by
      by_contra h; exact hg (hsupp g (by exact_mod_cast h)),
    fun X => (β.toFun X : ℂ), (Complex.ofRealCLM.contDiff).comp β.contDiff, fun g => rfl⟩,
    fun g h => hCU (hsupp g fun h0 => h (by simp [h0])), fun x => ⟨by simpa using β.nonneg, by simp⟩, ?_⟩
  have := β.one_of_mem_closedBall (Metric.mem_closedBall_self (x := ent (1 : ArchimedeanGL₄ K n)) (ε := r / 2) (by positivity))
  simp only at this ⊢; rw [this]; simp
def LeftTranslateEntries (g : ArchimedeanGL₄ K n) (X : ArchimedeanEntrySpace K n) : ArchimedeanEntrySpace K n :=
  (fun w i j => ∑ k, (g.1 w).val i k * X.1 w k j, fun w i j => ∑ k, (g.2 w).val i k * X.2 w k j)
theorem Lg_ent_eq_ent_mul (g x : ArchimedeanGL₄ K n) : LeftTranslateEntries g (ent x) = ent (g * x) := by
  simp only [LeftTranslateEntries, ent]; ext <;> simp [Matrix.mul_apply]
theorem contDiff_Lg (g : ArchimedeanGL₄ K n) : ContDiff ℝ ∞ (LeftTranslateEntries g) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun w => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
    (contDiff_pi.2 fun w => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
  · exact ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ k).comp ((contDiff_apply ℝ _ w).comp contDiff_fst)))
  · exact ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_apply ℝ ℂ j).comp ((contDiff_apply ℝ _ k).comp ((contDiff_apply ℝ _ w).comp contDiff_snd)))
theorem continuous_of_smI {a : ArchimedeanGL₄ K n → ℂ} (h : SmI a) : Continuous a := by
  obtain ⟨-, Φ, hΦ, e⟩ := h
  rw [eq_comp_ent e]; exact hΦ.continuous.comp ent_cont
theorem smooth_archimedean_comp_mul_left {a : ArchimedeanGL₄ K n → ℂ} (h : SmI a) (g : ArchimedeanGL₄ K n) : SmI fun x => a (g * x) := by
  obtain ⟨hc, Φ, hΦ, e⟩ := h
  refine ⟨hc.comp_homeomorph (Homeomorph.mulLeft g), Φ ∘ LeftTranslateEntries g, hΦ.comp (contDiff_Lg g), fun x => ?_⟩
  show a (g * x) = Φ (LeftTranslateEntries g (ent x)); rw [Lg_ent_eq_ent_mul, e]; rfl
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate ContDiff
open MeasureTheory Filter Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
section gen
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiff_matrix_det (M : E → Matrix (Fin n) (Fin n) 𝕜) (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) :
    ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h (σ i) i)
theorem contDiff_matrix_adjugate (M : E → Matrix (Fin n) (Fin n) 𝕜) (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) (i j) :
    ContDiff ℝ ∞ fun x => (M x).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_matrix_det _ fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact h a b
def sg (ε s : ℝ) : ℝ := s * Real.smoothTransition ((s - ε ^ 2 / 2) / (ε ^ 2 / 2)) +
  (1 - Real.smoothTransition ((s - ε ^ 2 / 2) / (ε ^ 2 / 2))) * (ε ^ 2 / 2)
theorem contDiff_smoothedIdentity (ε : ℝ) : ContDiff ℝ ∞ (sg ε) := by
  unfold sg
  have : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((s - ε ^ 2 / 2) / (ε ^ 2 / 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (contDiff_id.mul this).add ((contDiff_const.sub this).mul contDiff_const)
theorem smoothedIdentity_pos {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) : 0 < sg ε s := by
  unfold sg
  set t := Real.smoothTransition ((s - ε ^ 2 / 2) / (ε ^ 2 / 2))
  have t0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have t1 : t ≤ 1 := Real.smoothTransition.le_one _
  have e0 : 0 < ε ^ 2 / 2 := by positivity
  by_cases h : s ≤ ε ^ 2 / 2
  · have : t = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) e0.le)
    rw [this]; simp; positivity
  · push_neg at h
    rcases eq_or_lt_of_le t0 with h0 | h0
    · rw [← h0]; simp; positivity
    · nlinarith
theorem smoothedIdentity_eq_self {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : ε ^ 2 ≤ s) : sg ε s = s := by
  unfold sg
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by positivity)]; linarith
def rh (ε : ℝ) (t : 𝕜) : 𝕜 := conj t * ((sg ε (‖t‖ ^ 2))⁻¹ : ℝ)
theorem contDiff_rh {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (rh (𝕜 := 𝕜) ε) := by
  unfold rh
  have c1 : ContDiff ℝ ∞ fun t : 𝕜 => sg ε (‖t‖ ^ 2) := (contDiff_smoothedIdentity ε).comp (contDiff_norm_sq ℝ)
  have c2 : ContDiff ℝ ∞ fun t : 𝕜 => (sg ε (‖t‖ ^ 2))⁻¹ := c1.inv fun t => (smoothedIdentity_pos hε (by positivity)).ne'
  exact (RCLike.conjCLE.contDiff).mul ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp c2)
theorem smoothedInv_eq_inv {ε : ℝ} (hε : 0 < ε) {t : 𝕜} (ht : ε ≤ ‖t‖) : rh ε t = t⁻¹ := by
  rw [rh, smoothedIdentity_eq_self hε (pow_le_pow_left₀ hε.le ht 2), RCLike.inv_def t]
def th (ε s : ℝ) : ℝ := Real.smoothTransition ((s - ε ^ 2) / (3 * ε ^ 2))
theorem contDiff_smoothCutoff (ε : ℝ) : ContDiff ℝ ∞ (th ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
theorem th_zero {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s ≤ ε ^ 2) : th ε s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
theorem th_one {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 4 * ε ^ 2 ≤ s) : th ε s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
theorem inv_ent {ε : ℝ} (hε : 0 < ε) (g : GL (Fin n) 𝕜) (h : ε ≤ ‖g.val.det‖) (a b : Fin n) :
    rh ε g.val.det * g.val.adjugate a b = (g⁻¹).val a b := by
  rw [smoothedInv_eq_inv hε h, Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
end gen
end SimpleTraceFormula.Soft
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate ContDiff
open MeasureTheory Filter Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def SmoothedEntryInverse (ε : ℝ) (X : ArchimedeanEntrySpace K n) : ArchimedeanEntrySpace K n :=
  (fun w a b => rh ε (of (X.1 w)).det * (of (X.1 w)).adjugate a b,
    fun w a b => rh ε (of (X.2 w)).det * (of (X.2 w)).adjugate a b)
def chi (ε : ℝ) (X : ArchimedeanEntrySpace K n) : ℝ :=
  (∏ w, th ε (‖(of (X.1 w)).det‖ ^ 2)) * ∏ w, th ε (‖(of (X.2 w)).det‖ ^ 2)
theorem cR (w : RP K) (i j : Fin n) : ContDiff ℝ ∞ fun X : ArchimedeanEntrySpace K n => of (X.1 w) i j :=
  (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ w).comp contDiff_fst))
theorem cC (w : CP K) (i j : Fin n) : ContDiff ℝ ∞ fun X : ArchimedeanEntrySpace K n => of (X.2 w) i j :=
  (contDiff_apply ℝ ℂ j).comp ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ w).comp contDiff_snd))
theorem contDiff_smoothedEntryInverse {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (SmoothedEntryInverse (K := K) (n := n) ε) :=
  ContDiff.prodMk (contDiff_pi.2 fun w => contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
      ((contDiff_rh hε).comp (contDiff_matrix_det _ (cR w))).mul (contDiff_matrix_adjugate _ (cR w) a b))
    (contDiff_pi.2 fun w => contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
      ((contDiff_rh hε).comp (contDiff_matrix_det _ (cC w))).mul (contDiff_matrix_adjugate _ (cC w) a b))
theorem contDiff_chi (ε : ℝ) : ContDiff ℝ ∞ (chi (K := K) (n := n) ε) :=
  (contDiff_prod fun w _ => (contDiff_smoothCutoff ε).comp ((contDiff_norm_sq ℝ).comp (contDiff_matrix_det _ (cR w)))).mul
    (contDiff_prod fun w _ => (contDiff_smoothCutoff ε).comp ((contDiff_norm_sq ℝ).comp (contDiff_matrix_det _ (cC w))))
theorem smoothedEntryInverse_entries {ε : ℝ} (hε : 0 < ε) (g : ArchimedeanGL₄ K n) (h1 : ∀ w, ε ≤ ‖(g.1 w).val.det‖)
    (h2 : ∀ w, ε ≤ ‖(g.2 w).val.det‖) : SmoothedEntryInverse ε (ent g) = ent g⁻¹ :=
  Prod.ext (funext fun w => funext fun a => funext fun b => inv_ent hε (g.1 w) (h1 w) a b)
    (funext fun w => funext fun a => funext fun b => inv_ent hε (g.2 w) (h2 w) a b)
theorem chi_one {ε : ℝ} (hε : 0 < ε) (g : ArchimedeanGL₄ K n) (h1 : ∀ w, 2 * ε ≤ ‖(g.1 w).val.det‖)
    (h2 : ∀ w, 2 * ε ≤ ‖(g.2 w).val.det‖) : chi ε (ent g) = 1 := by
  have k : ∀ x : ℝ, 2 * ε ≤ x → 4 * ε ^ 2 ≤ x ^ 2 := fun x hx => by nlinarith
  change (∏ w, th ε (‖(g.1 w).val.det‖ ^ 2)) * ∏ w, th ε (‖(g.2 w).val.det‖ ^ 2) = 1
  rw [Finset.prod_eq_one fun w _ => th_one hε (k _ (h1 w)), Finset.prod_eq_one fun w _ => th_one hε (k _ (h2 w)),
    one_mul]
theorem chi_ne {ε : ℝ} (hε : 0 < ε) (g : ArchimedeanGL₄ K n) (h : chi ε (ent g) ≠ 0) :
    (∀ w, ε ≤ ‖(g.1 w).val.det‖) ∧ ∀ w, ε ≤ ‖(g.2 w).val.det‖ := by
  have k : ∀ x : ℝ, 0 ≤ x → x < ε → x ^ 2 ≤ ε ^ 2 := fun x h0 hx => by nlinarith
  refine ⟨fun w => ?_, fun w => ?_⟩ <;> by_contra hw <;> push_neg at hw <;> apply h <;>
    change (∏ w, th ε (‖(g.1 w).val.det‖ ^ 2)) * ∏ w, th ε (‖(g.2 w).val.det‖ ^ 2) = 0
  · rw [Finset.prod_eq_zero (Finset.mem_univ w) (th_zero hε (k _ (norm_nonneg _) hw)), zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ w) (th_zero hε (k _ (norm_nonneg _) hw)), mul_zero]
theorem det_inv_mul {𝕜 : Type} [RCLike 𝕜] (g : GL (Fin n) 𝕜) : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
  rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
theorem smooth_archimedean_conj_comp_inv {a : ArchimedeanGL₄ K n → ℂ} (h : SmI a) : SmI fun x => conj (a x⁻¹) := by
  obtain ⟨hc, Φ, hΦ, e⟩ := h
  let F : ArchimedeanGL₄ K n → ℝ := fun h => (∑ w, ‖(h.1 w).val.det‖) + ∑ w, ‖(h.2 w).val.det‖
  have Fc : Continuous F := by
    refine Continuous.add (continuous_finset_sum _ fun w _ => ?_) (continuous_finset_sum _ fun w _ => ?_)
    · exact ((Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)).matrix_det).norm
    · exact ((Units.continuous_val.comp ((continuous_apply w).comp continuous_snd)).matrix_det).norm
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn Fc.continuousOn
  set ε : ℝ := 1 / (2 * (|M| + 1)) with hε
  have ε0 : 0 < ε := by positivity
  have big : ∀ g : ArchimedeanGL₄ K n, g⁻¹ ∈ tsupport a →
      (∀ w, 2 * ε ≤ ‖(g.1 w).val.det‖) ∧ ∀ w, 2 * ε ≤ ‖(g.2 w).val.det‖ := fun g hg => by
    have hF := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM _ hg).trans (le_abs_self M))
    have s1 : ∀ w, ‖((g⁻¹).1 w).val.det‖ ≤ |M| + 1 := fun w => by
      have : ‖((g⁻¹).1 w).val.det‖ ≤ F g⁻¹ := le_add_of_le_of_nonneg
        (Finset.single_le_sum (f := fun w => ‖((g⁻¹).1 w).val.det‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      linarith
    have s2 : ∀ w, ‖((g⁻¹).2 w).val.det‖ ≤ |M| + 1 := fun w => by
      have : ‖((g⁻¹).2 w).val.det‖ ≤ F g⁻¹ := le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.single_le_sum (f := fun w => ‖((g⁻¹).2 w).val.det‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w))
      linarith
    have key : ∀ {𝕜 : Type} [RCLike 𝕜] (x : GL (Fin n) 𝕜), ‖(x⁻¹).val.det‖ ≤ |M| + 1 → 2 * ε ≤ ‖x.val.det‖ :=
      fun x hx => by
        have m := det_inv_mul x
        have p : 0 < ‖(x⁻¹).val.det‖ := by
          rcases eq_or_lt_of_le (norm_nonneg ((x⁻¹).val.det)) with h0 | h0
          · rw [← h0, mul_zero] at m; exact absurd m zero_ne_one
          · exact h0
        rw [hε, show 2 * (1 / (2 * (|M| + 1))) = 1 / (|M| + 1) by field_simp, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg x.val.det]
    exact ⟨fun w => key _ (s1 w), fun w => key _ (s2 w)⟩
  refine ⟨(hc.comp_homeomorph (Homeomorph.inv _)).comp_left (map_zero (starRingEnd ℂ)),
    fun X => (chi ε X : ℂ) * conj (Φ (SmoothedEntryInverse ε X)),
    (Complex.ofRealCLM.contDiff.comp (contDiff_chi ε)).mul (Complex.conjCLE.contDiff.comp (hΦ.comp (contDiff_smoothedEntryInverse ε0))),
    fun g => ?_⟩
  have e' : ∀ g, a g = Φ (ent g) := e
  show conj (a g⁻¹) = (chi ε (ent g) : ℂ) * conj (Φ (SmoothedEntryInverse ε (ent g)))
  by_cases hg : g⁻¹ ∈ tsupport a
  · obtain ⟨b1, b2⟩ := big g hg
    rw [chi_one ε0 g b1 b2, smoothedEntryInverse_entries ε0 g (fun w => by linarith [b1 w]) (fun w => by linarith [b2 w]), ← e']
    simp
  · have a0 : a g⁻¹ = 0 := image_eq_zero_of_notMem_tsupport hg
    rw [a0, map_zero]
    by_cases hχ : chi ε (ent g) = 0
    · rw [hχ]; simp
    · obtain ⟨b1, b2⟩ := chi_ne ε0 g hχ
      rw [smoothedEntryInverse_entries ε0 g b1 b2, ← e', a0]; simp
theorem smooth_arch_continuous_conj_translate (a : ArchimedeanGL₄ K n → ℂ) (h : SmI a) :
    Continuous a ∧ SmI (fun x => conj (a x⁻¹)) ∧ ∀ g, SmI fun x => a (g * x) :=
  ⟨continuous_of_smI h, smooth_archimedean_conj_comp_inv h, smooth_archimedean_comp_mul_left h⟩
end SimpleTraceFormula.Soft
end
end
