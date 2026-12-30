import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.UnimodularQuotient
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ArchimedeanSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.MirabolicNormOneGroup
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self tG_jG_eq_self)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk xM xk_val_eq_xM xM_apply_eq_dite columnUnipotentMatrix_mul_apply leadingInclusionMatrix_mulVec mirabolic_decomposition₂ columnUnipotent_add xk_map_zero)
open RankinSelbergTheory.C2 (blockEmbedding_mul_columnUnipotent toAdelicGL_blockEmbedding yk jH_yk_eq_xk em_cont lr_em det_em rationalVector_lastBasisVector)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem lr_mul' {m : ℕ} (g h : G K m) : lr (g * h) = act (lr g) h := act_mul _ _ _
variable (K n) in
def PP : Subgroup (G K (n + 1)) where
  carrier := {g | lr g = lr 1 ∧ ad g = 1}
  mul_mem' {a b} ha hb := ⟨by rw [lr_mul', ha.1, ← lr_mul', one_mul, hb.1], by rw [ad_mul, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨rfl, by simpa using ad_rat (K := K) (1 : GL (Fin (n + 1)) K)⟩
  inv_mem' {a} ha := ⟨by
    have := lr_mul' a a⁻¹
    rw [mul_inv_cancel, ha.1, ← lr_mul', one_mul] at this
    exact this.symm, by
    have := ad_mul a a⁻¹
    rw [mul_inv_cancel, ha.2, one_mul, show ad (1 : G K (n + 1)) = 1 by simpa using ad_rat (K := K) (1 : GL (Fin (n + 1)) K)] at this
    exact this.symm⟩
theorem isClosed_mirabolic₂ : IsClosed (PP K n : Set (G K (n + 1))) :=
  (isClosed_eq RankinSelbergTheory.C2.lr_cont continuous_const).inter (isClosed_eq ad_cont continuous_const)
theorem adelicMatrix_unipotentColumn (x : AdelicRowVector K (Fin n)) : jG (uu x) = xk (Nat.lt_succ_self n) x := jH_yk_eq_xk _ x
theorem unipotentColumn_add (x y : AdelicRowVector K (Fin n)) : uu (x + y) = uu x * uu y := isClosedEmbedding_jG.injective (by
  rw [map_mul, adelicMatrix_unipotentColumn, adelicMatrix_unipotentColumn, adelicMatrix_unipotentColumn, columnUnipotent_add])
theorem unipotentColumn_zero : uu (0 : AdelicRowVector K (Fin n)) = 1 := isClosedEmbedding_jG.injective (by rw [adelicMatrix_unipotentColumn, xk_map_zero, map_one])
theorem continuous_unipotentColumn : Continuous (uu : AdelicRowVector K (Fin n) → G K (n + 1)) := by
  have c : Continuous fun x : AdelicRowVector K (Fin n) => xM (Nat.lt_succ_self n) x := by
    refine continuous_matrix fun a b => ?_
    simp only [xM_apply_eq_dite]; split_ifs <;> fun_prop
  refine isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact c.congr fun x => by simp only [Function.comp, adelicMatrix_unipotentColumn, xk_val_eq_xM]
  · refine (c.comp continuous_neg).congr fun x => ?_
    simp only [Function.comp, adelicMatrix_unipotentColumn]; rfl
theorem lastRow_eq_vecMul {m : ℕ} (g : G K m) : lr g = SymplecticTransfer.eA m (AdeleRingProduct K) ᵥ* (jG g).val := by rw [lr, act, rationalVector_lastBasisVector]; rfl
theorem unipotentColumn_mem_mirabolic (x : AdelicRowVector K (Fin n)) : uu x ∈ PP K n := by
  refine ⟨?_, mem_normOneSubgroup.1 (yk _ x).2⟩
  rw [lastRow_eq_vecMul, adelicMatrix_unipotentColumn, LocalHarmonicAnalysis.MirabolicRankinSelberg.eA_vecMul_xk, lr, act_one, rationalVector_lastBasisVector]
theorem em_mem {h : G K n} (e : ad h = 1) : em n.le_succ h ∈ PP K n :=
  ⟨(lr_em (Nat.lt_succ_self n) h).trans (by rw [lr, act_one]), by rw [ad, det_em]; exact e⟩
def cv (h : G K n) (x : AdelicRowVector K (Fin n)) : AdelicRowVector K (Fin n) := (jG h).val *ᵥ x
theorem blockEmbedding_mul_unipotentColumn (h : G K n) (x : AdelicRowVector K (Fin n)) : em n.le_succ h * uu x = uu (cv h x) * em n.le_succ h :=
  blockEmbedding_mul_columnUnipotent _ h x
theorem columnAction_mul (a b : G K n) (x : AdelicRowVector K (Fin n)) : cv (a * b) x = cv a (cv b x) := by
  simp only [cv, map_mul, Units.val_mul, mulVec_mulVec]
theorem columnAction_one (x : AdelicRowVector K (Fin n)) : cv (1 : G K n) x = x := by simp [cv]
theorem columnAction_add (h : G K n) (x y : AdelicRowVector K (Fin n)) : cv h (x + y) = cv h x + cv h y := mulVec_add _ _ _
theorem cv_eq_act_iT_inv (h : G K n) (x : AdelicRowVector K (Fin n)) : cv h x = act x (iT h⁻¹) := by
  show _ = x ᵥ* adelicMatrixHom₂ (iT h⁻¹)
  rw [show adelicMatrixHom₂ (iT h⁻¹) = (adelicMatrixHom₂ h)ᵀ by
    show (jG (iT h⁻¹)).val = _
    rw [iT, jG_tG_eq_self]; simp, vecMul_transpose]; rfl
theorem continuous_columnAction : Continuous fun p : G K n × AdelicRowVector K (Fin n) => cv p.1 p.2 := by
  have : Continuous fun p : G K n × AdelicRowVector K (Fin n) => adelicMatrixHom₂ p.1 := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_fst
  exact this.matrix_mulVec continuous_snd
theorem act_mp {g : G K n} (e : ad g = 1) : MeasurePreserving (fun x => act x g) (μV K (Fin n)) (μV K (Fin n)) := by
  have h := addEquivAddHaarChar_smul_map (μV K (Fin n)) (actContinuousAddEquiv g)
  have o : addEquivAddHaarChar (actContinuousAddEquiv g) = 1 := NNReal.coe_injective (by
    show Δ g = 1
    rw [Δ_eq, e])
  rw [o, one_smul] at h
  exact ⟨(act_cont continuous_id continuous_const).measurable, h⟩
theorem measurePreserving_cv {h : G K n} (e : ad h = 1) : MeasurePreserving (cv h) (μV K (Fin n)) (μV K (Fin n)) := by
  have : ad (iT h⁻¹) = 1 := by
    have := ad_mul h h⁻¹
    rw [mul_inv_cancel, e, one_mul, show ad (1 : G K n) = 1 by simpa using ad_rat (K := K) (1 : GL (Fin n) K)] at this
    rw [absDet_adelicInvTranspose, ← this, inv_one]
  simpa only [funext (cv_eq_act_iT_inv h)] using act_mp this
theorem dec {g : G K (n + 1)} (hg : g ∈ PP K n) : ∃ (h : GG K n) (u : AdelicRowVector K (Fin n)), g = uu u * em n.le_succ h.1 := by
  obtain ⟨g', u, e⟩ := mirabolic_decomposition₂ (k := n) (p := jG g) (by rw [← lastRow_eq_vecMul, hg.1, lr, act_one, rationalVector_lastBasisVector])
  have e' : g = uu u * em n.le_succ (LocalHarmonicAnalysis.FlathNumberField.tG g') := isClosedEmbedding_jG.injective (by rw [map_mul, adelicMatrix_unipotentColumn, toAdelicGL_blockEmbedding, jG_tG_eq_self]; exact e)
  refine ⟨⟨LocalHarmonicAnalysis.FlathNumberField.tG g', mem_normOneSubgroup.2 ?_⟩, u, e'⟩
  have a := hg.2
  rw [e', ad_mul, (unipotentColumn_mem_mirabolic u).2, one_mul, ad, det_em] at a
  exact a
def th (p : GG K n × AdelicRowVector K (Fin n)) : G K (n + 1) := uu p.2 * em n.le_succ p.1.1
theorem th_mem (p : GG K n × AdelicRowVector K (Fin n)) : th p ∈ PP K n := (PP K n).mul_mem (unipotentColumn_mem_mirabolic _) (em_mem (mem_normOneSubgroup.1 p.1.2))
theorem th_mul (a b : GG K n × AdelicRowVector K (Fin n)) : th a * th b = th (a.1 * b.1, a.2 + cv a.1.1 b.2) := by
  simp only [th, unipotentColumn_add, Subgroup.coe_mul, map_mul, mul_assoc]
  rw [← mul_assoc (em n.le_succ a.1.1), blockEmbedding_mul_unipotentColumn, mul_assoc]
def ti (p : GG K n × AdelicRowVector K (Fin n)) : GG K n × AdelicRowVector K (Fin n) := (p.1⁻¹, cv p.1⁻¹.1 (-p.2))
theorem th_one : th ((1 : GG K n), (0 : AdelicRowVector K (Fin n))) = 1 := by
  show uu (0 : AdelicRowVector K (Fin n)) * em n.le_succ (1 : G K n) = 1
  rw [unipotentColumn_zero, map_one, one_mul]
theorem th_inv (p : GG K n × AdelicRowVector K (Fin n)) : (th p)⁻¹ = th (ti p) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have e : p.1.1 * p.1⁻¹.1 = (1 : G K n) := by rw [← Subgroup.coe_mul, mul_inv_cancel]; rfl
  rw [th_mul]
  have e2 : p.2 + cv p.1.1 (ti p).2 = 0 := by
    show p.2 + cv p.1.1 (cv p.1⁻¹.1 (-p.2)) = 0
    rw [← columnAction_mul, e, columnAction_one, add_neg_cancel]
  rw [e2, show p.1 * (ti p).1 = 1 from mul_inv_cancel p.1]
  exact th_one
theorem mirabolicChart_castSucc_castSucc (p : GG K n × AdelicRowVector K (Fin n)) (a b : Fin n) :
    (jG (th p)).val a.castSucc b.castSucc = (jG p.1.1).val a b := by
  rw [th, map_mul, adelicMatrix_unipotentColumn, toAdelicGL_blockEmbedding, Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, leadingInclusionMatrix_mulVec]
  simp
  rw [one_apply_ne (by simp [Fin.ext_iff]; omega), mul_zero]
theorem mirabolicChart_castSucc_last (p : GG K n × AdelicRowVector K (Fin n)) (a : Fin n) :
    (jG (th p)).val a.castSucc (Fin.last n) = p.2 a := by
  rw [th, map_mul, adelicMatrix_unipotentColumn, toAdelicGL_blockEmbedding, Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, leadingInclusionMatrix_mulVec]
  simp [one_apply, Fin.ext_iff]
  exact a.2.ne
def cl (g : G K (n + 1)) : AdelicRowVector K (Fin n) := fun a => (jG g).val a.castSucc (Fin.last n)
def bkM (g : G K (n + 1)) : Matrix (Fin n) (Fin n) (AdeleRingProduct K) := (jG g).val.submatrix Fin.castSucc Fin.castSucc
theorem cl_th (p : GG K n × AdelicRowVector K (Fin n)) : cl (th p) = p.2 := funext (mirabolicChart_castSucc_last p)
theorem upperBlock_mirabolicChart (p : GG K n × AdelicRowVector K (Fin n)) : bkM (th p) = (jG p.1.1).val := Matrix.ext (mirabolicChart_castSucc_castSucc p)
theorem cl_cont : Continuous (cl : G K (n + 1) → _) := continuous_pi fun a => by
  show Continuous fun g => adelicMatrixHom₂ g a.castSucc (Fin.last n)
  exact (continuous_apply_apply _ _).comp LocalHarmonicAnalysis.FlathNumberField.continuous_vG
theorem continuous_upperBlock : Continuous (bkM : G K (n + 1) → _) := continuous_matrix fun a b => by
  show Continuous fun g => adelicMatrixHom₂ g a.castSucc b.castSucc
  exact (continuous_apply_apply _ _).comp LocalHarmonicAnalysis.FlathNumberField.continuous_vG
theorem th_inj : Function.Injective (th : GG K n × AdelicRowVector K (Fin n) → _) := fun p q e =>
  Prod.ext (Subtype.ext (isClosedEmbedding_jG.injective (Units.ext (by rw [← upperBlock_mirabolicChart, ← upperBlock_mirabolicChart, e])))) (by rw [← cl_th, ← cl_th, e])
theorem th_cont : Continuous (th : GG K n × AdelicRowVector K (Fin n) → _) :=
  (continuous_unipotentColumn.comp continuous_snd).mul ((em_cont _).comp (continuous_subtype_val.comp continuous_fst))
def de (g : PP K n) : GG K n × AdelicRowVector K (Fin n) := ((dec g.2).choose, (dec g.2).choose_spec.choose)
theorem mirabolicChart_decomposition (g : PP K n) : th (de g) = g.1 := (dec g.2).choose_spec.choose_spec.symm
theorem bkM_eq_jG_de (g : PP K n) : bkM g.1 = (jG (de g).1.1).val := by
  have := upperBlock_mirabolicChart (de g); rwa [mirabolicChart_decomposition] at this
theorem lastColumn_eq_decomposition_snd (g : PP K n) : cl g.1 = (de g).2 := by
  have := cl_th (de g); rwa [mirabolicChart_decomposition] at this
theorem upperBlock_inv_eq_decomposition (g : PP K n) : bkM g.1⁻¹ = (jG ((de g).1.1)⁻¹).val := by
  have := upperBlock_mirabolicChart (ti (de g)); rwa [← th_inv, mirabolicChart_decomposition] at this
theorem continuous_mirabolicDecomposition : Continuous (de : PP K n → _) := by
  refine Continuous.prodMk ?_ ?_
  · refine LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
    · exact (continuous_upperBlock.comp continuous_subtype_val).congr bkM_eq_jG_de
    · refine (continuous_upperBlock.comp (continuous_inv.comp continuous_subtype_val)).congr fun g => (upperBlock_inv_eq_decomposition g).trans ?_
      rw [map_inv]; rfl
  · exact (cl_cont.comp continuous_subtype_val).congr lastColumn_eq_decomposition_snd
def Θ : GG K n × AdelicRowVector K (Fin n) ≃ₜ PP K n where
  toFun p := ⟨th p, th_mem p⟩
  invFun := de
  left_inv p := th_inj (mirabolicChart_decomposition _)
  right_inv g := Subtype.ext (mirabolicChart_decomposition g)
  continuous_toFun := th_cont.subtype_mk _
  continuous_invFun := continuous_mirabolicDecomposition
end RankinSelbergTheory.MirabolicNormOneGroup
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.MirabolicNormOneGroup
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem T_left (μ : Measure (GG K n)) [μ.IsHaarMeasure] (a : GG K n × AdelicRowVector K (Fin n)) :
    MeasurePreserving (fun p : GG K n × AdelicRowVector K (Fin n) => (a.1 * p.1, a.2 + cv a.1.1 p.2)) (μ.prod (μV K (Fin n))) (μ.prod (μV K (Fin n))) :=
  (measurePreserving_mul_left μ a.1).prod ((measurePreserving_add_left (μV K (Fin n)) a.2).comp (measurePreserving_cv (mem_normOneSubgroup.1 a.1.2)))
theorem T_right (μ : Measure (GG K n)) [μ.IsHaarMeasure] (a : GG K n × AdelicRowVector K (Fin n)) :
    MeasurePreserving (fun p : GG K n × AdelicRowVector K (Fin n) => (p.1 * a.1, p.2 + cv p.1.1 a.2)) (μ.prod (μV K (Fin n))) (μ.prod (μV K (Fin n))) := by
  haveI := L2.g1_right μ
  refine (measurePreserving_mul_right μ a.1).skew_product (g := fun h u => u + cv h.1 a.2) ?_
    (.of_forall fun h => (measurePreserving_add_right (μV K (Fin n)) _).map_eq)
  have c : Continuous fun p : GG K n × AdelicRowVector K (Fin n) => p.2 + cv p.1.1 a.2 := continuous_snd.add
    (continuous_columnAction.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const))
  exact c.measurable
section meas
variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure (GG K n)) [μ.IsHaarMeasure] (Ψ : GG K n × AdelicRowVector K (Fin n) ≃ₜ N)
  (hΨ : ∀ a b, Ψ a * Ψ b = Ψ (a.1 * b.1, a.2 + cv a.1.1 b.2))
include hΨ
theorem l_haar : ((μ.prod (μV K (Fin n))).map Ψ).IsHaarMeasure := by
  have me := Ψ.measurableEmbedding
  have mΨ : Measurable Ψ := Ψ.continuous.measurable
  refine { lt_top_of_isCompact := fun C hC => ?_, map_mul_left_eq_self := fun g => ?_, open_pos := fun U hU ne => ?_ }
  · rw [me.map_apply]
    exact (Ψ.isCompact_preimage.2 hC).measure_lt_top
  · obtain ⟨a, rfl⟩ := Ψ.surjective g
    rw [Measure.map_map (measurable_const_mul _) mΨ]
    have : (fun x => Ψ a * x) ∘ Ψ = Ψ ∘ fun p : GG K n × AdelicRowVector K (Fin n) => (a.1 * p.1, a.2 + cv a.1.1 p.2) := funext fun p => hΨ a p
    rw [this, ← Measure.map_map mΨ (T_left μ a).measurable, (T_left μ a).map_eq]
  · rw [me.map_apply]
    exact (hU.preimage Ψ.continuous).measure_ne_zero _ (ne.preimage Ψ.surjective)
theorem l_right : ((μ.prod (μV K (Fin n))).map Ψ).IsMulRightInvariant := by
  have mΨ : Measurable Ψ := Ψ.continuous.measurable
  refine ⟨fun g => ?_⟩
  obtain ⟨a, rfl⟩ := Ψ.surjective g
  rw [Measure.map_map (measurable_mul_const _) mΨ]
  have : (fun x => x * Ψ a) ∘ Ψ = Ψ ∘ fun p : GG K n × AdelicRowVector K (Fin n) => (p.1 * a.1, p.2 + cv p.1.1 a.2) := funext fun p => hΨ p a
  rw [this, ← Measure.map_map mΨ (T_right μ a).measurable, (T_right μ a).map_eq]
end meas
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {e : H →* G K (n + 1)}
theorem mirabolic_le_normOne : PP K n ≤ G1 K (Fin (n + 1)) := fun g hg => mem_normOneSubgroup.2 hg.2
def eN (hc : IsClosedEmbedding e) (hG : G1 K (Fin (n + 1)) ≤ e.range) : (PP K n).comap e ≃ₜ PP K n :=
  Equiv.toHomeomorphOfIsInducing (Equiv.ofBijective (fun x => ⟨e x.1, x.2⟩)
    ⟨fun a b h => Subtype.ext (hc.injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := hG (mirabolic_le_normOne y.2)
      exact ⟨⟨x, show e x ∈ PP K n by rw [hx]; exact y.2⟩, Subtype.ext hx⟩⟩)
    (Topology.IsInducing.of_comp (((hc.continuous.comp continuous_subtype_val)).subtype_mk _) continuous_subtype_val
      (hc.isInducing.comp Topology.IsInducing.subtypeVal))
def ΘN (hc : IsClosedEmbedding e) (hG : G1 K (Fin (n + 1)) ≤ e.range) : GG K n × AdelicRowVector K (Fin n) ≃ₜ (PP K n).comap e :=
  Θ.trans (eN hc hG).symm
theorem e_ΘN (hc : IsClosedEmbedding e) (hG : G1 K (Fin (n + 1)) ≤ e.range) (p : GG K n × AdelicRowVector K (Fin n)) :
    e (ΘN hc hG p).1 = th p := congrArg Subtype.val ((eN hc hG).apply_symm_apply (Θ p))
theorem ΘN_mul (hc : IsClosedEmbedding e) (hG : G1 K (Fin (n + 1)) ≤ e.range) (a b : GG K n × AdelicRowVector K (Fin n)) :
    ΘN hc hG a * ΘN hc hG b = ΘN hc hG (a.1 * b.1, a.2 + cv a.1.1 b.2) := Subtype.ext (hc.injective (by
  rw [Subgroup.coe_mul, map_mul, e_ΘN, e_ΘN, e_ΘN, th_mul]))
theorem sec_th (hc : IsClosedEmbedding e) (hG : G1 K (Fin (n + 1)) ≤ e.range) (μ' : Measure H) [μ'.IsHaarMeasure]
    (μ : Measure (GG K n)) [μ.IsHaarMeasure] : ∃ ν : Measure H, SFinite ν ∧ ∀ f : H → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μ' = ∫⁻ x, ∫⁻ p, f ((ΘN hc hG p).1 * x) ∂μ.prod (μV K (Fin n)) ∂ν := by
  haveI : LocallyCompactSpace H := hc.locallyCompactSpace
  haveI : T2Space H := hc.isEmbedding.t2Space
  haveI : SecondCountableTopology H := hc.isInducing.secondCountableTopology
  have hN : IsClosed ((PP K n).comap e : Set H) := isClosed_mirabolic₂.preimage hc.continuous
  haveI := l_haar μ (ΘN hc hG) (ΘN_mul hc hG)
  haveI := l_right μ (ΘN hc hG) (ΘN_mul hc hG)
  obtain ⟨ν, h1, h2⟩ := L1.sec_gen_ex hN μ' ((μ.prod (μV K (Fin n))).map (ΘN hc hG))
  refine ⟨ν, h1, fun f hf => (h2 f hf).trans (lintegral_congr fun x => ?_)⟩
  exact (ΘN hc hG).measurableEmbedding.lintegral_map _
end RankinSelbergTheory.MirabolicNormOneGroup
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace RankinSelbergTheory.MirabolicNormOneGroup
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self tG_jG_eq_self)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk xM xk_val_eq_xM xM_apply_eq_dite columnUnipotentMatrix_mul_apply leadingInclusionMatrix_mulVec mirabolic_decomposition₂ columnUnipotent_add xk_map_zero embed_mul_columnUnipotent)
open RankinSelbergTheory.C2 (blockEmbedding_mul_columnUnipotent toAdelicGL_blockEmbedding yk jH_yk_eq_xk em_cont lr_em det_em rationalVector_lastBasisVector map_xk em_rat emb_row)
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp)
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
attribute [local instance] ra
local instance : MeasurableConstVAdd (Fin n → K) (AdelicRowVector K (Fin n)) := ⟨fun ξ => measurable_const_add (rv ξ)⟩
local instance : VAddInvariantMeasure (Fin n → K) (AdelicRowVector K (Fin n)) (μV K (Fin n)) :=
  ⟨fun ξ s _ => measure_preimage_add (μV K (Fin n)) (rv ξ) s⟩
theorem fold_abs {X V W : Type} [Group X] [MeasurableSpace X] [MeasurableMul₂ X] [MeasurableSpace V] [AddGroup W] [AddAction W V]
    [Countable W] [MeasurableConstVAdd W V] {Γ : Subgroup X} [Countable Γ] {μ : Measure X} [μ.IsMulLeftInvariant] [SFinite μ]
    {m : Measure V} [SFinite m] [VAddInvariantMeasure W V m] {D : Set X} {E : Set V} {c : Γ → V → V}
    (hD : IsFundamentalDomain Γ D μ) (hE : IsAddFundamentalDomain W E m) (hc : ∀ γ, MeasurePreserving (c γ) m m)
    {g : X × V → ℝ≥0∞} (hg : Measurable g) (mB : ∀ (γ : Γ) (ξ : W), Measurable fun p : X × V => g (γ.1 * p.1, c γ (ξ +ᵥ p.2))) :
    ∫⁻ p, g p ∂μ.prod m = ∫⁻ p, ∑' γ : Γ, ∑' ξ : W, g (γ.1 * p.1, c γ (ξ +ᵥ p.2)) ∂(μ.restrict D).prod (m.restrict E) := by
  have mC : ∀ (γ : Γ) (ξ : W), Measurable fun h : X => ∫⁻ u in E, g (γ.1 * h, c γ (ξ +ᵥ u)) ∂m := fun γ ξ =>
    Measurable.lintegral_prod_right' (f := fun p : X × V => g (γ.1 * p.1, c γ (ξ +ᵥ p.2))) (mB γ ξ)
  rw [lintegral_prod _ hg.aemeasurable, hD.lintegral_eq_tsum'',
    lintegral_prod _ (Measurable.ennreal_tsum fun γ => Measurable.ennreal_tsum fun ξ => mB γ ξ).aemeasurable]
  have in1 : ∀ h : X, ∫⁻ u in E, ∑' γ : Γ, ∑' ξ : W, g (γ.1 * h, c γ (ξ +ᵥ u)) ∂m =
      ∑' γ : Γ, ∑' ξ : W, ∫⁻ u in E, g (γ.1 * h, c γ (ξ +ᵥ u)) ∂m := fun h => by
    have m1 : ∀ (γ : Γ) (ξ : W), Measurable fun u : V => g (γ.1 * h, c γ (ξ +ᵥ u)) := fun γ ξ =>
      (mB γ ξ).comp measurable_prodMk_left
    rw [lintegral_tsum fun γ => (Measurable.ennreal_tsum fun ξ => m1 γ ξ).aemeasurable]
    exact tsum_congr fun γ => lintegral_tsum fun ξ => (m1 γ ξ).aemeasurable
  simp only [in1]
  rw [lintegral_tsum fun γ => (Measurable.ennreal_tsum fun ξ => mC γ ξ).aemeasurable]
  refine tsum_congr fun γ => lintegral_congr fun h => ?_
  have mg : Measurable fun u : V => g (γ.1 * h, u) := hg.comp measurable_prodMk_left
  show ∫⁻ y, g (γ.1 * h, y) ∂m = _
  rw [← (hc γ).lintegral_comp mg, hE.lintegral_eq_tsum'']
variable (K n j) in
abbrev RationalLatticeNormOne : Subgroup (GG K n) := (ΓR K n j).comap (G1 K (Fin n)).subtype
instance : Countable (RationalLatticeNormOne K n j) := Function.Injective.countable (f := fun γ => (⟨γ.1.1, γ.2⟩ : ΓR K n j))
  fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : ΓR K n j => x.1) h))
theorem fold {μ : Measure (GG K n)} [μ.IsHaarMeasure] {D : Set (GG K n)} (hD : IsNormOneFundamentalDomain j μ D)
    {g : GG K n × AdelicRowVector K (Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂μ.prod (μV K (Fin n)) = ∫⁻ p, ∑' γ : RationalLatticeNormOne K n j, ∑' ξ : Fin n → K, g (γ.1 * p.1, cv γ.1.1 (rv ξ + p.2))
      ∂(μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n))) :=
  fold_abs (Γ := RationalLatticeNormOne K n j) (c := fun γ => cv γ.1.1) hD fdV (fun γ => measurePreserving_cv (mem_normOneSubgroup.1 γ.1.2)) hg fun γ ξ => by
    have c : Continuous fun p : GG K n × AdelicRowVector K (Fin n) => (γ.1 * p.1, cv γ.1.1 (rv ξ + p.2)) :=
      (continuous_const.mul continuous_fst).prodMk (continuous_columnAction.comp (continuous_const.prodMk (continuous_const.add continuous_snd)))
    exact hg.comp c.measurable
theorem unipotent_mul_emb_castSucc_castSucc {A : Type} [CommRing A] (g : GL (Fin n) A) (u : Fin n → A) (a b : Fin n) :
    (xk (Nat.lt_succ_self n) u * emb n.le_succ g).val a.castSucc b.castSucc = g.val a b := by
  rw [Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, leadingInclusionMatrix_mulVec]
  simp
  rw [one_apply_ne (by simp [Fin.ext_iff]; omega), mul_zero]
theorem xk_mem_rowGrp (ξ : Fin n → K) : xk (Nat.lt_succ_self n) ξ ∈ rowGrp (n + 1) j K := fun a b _ hb => by
  show (xk _ ξ).val a b = _
  rw [xk_val_eq_xM, xM_apply_eq_dite, dif_neg (by rintro ⟨h1, h2⟩; have : b.val ≤ a.val := hb; omega), one_apply]
  simp only [eq_comm]
theorem uu_rv_eq_ratG_xk (ξ : Fin n → K) : uu (rv ξ) = rationalToAdelicGL₄ K _ (xk (Nat.lt_succ_self n) ξ) := isClosedEmbedding_jG.injective (by
  rw [adelicMatrix_unipotentColumn, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, map_xk]; rfl)
theorem tr_mem (γ : RationalLatticeNormOne K n j) (ξ : Fin n → K) : em n.le_succ γ.1.1 * uu (rv ξ) ∈ ΓR K (n + 1) j := by
  obtain ⟨c, hc, e⟩ := Subgroup.mem_map.1 γ.2
  refine Subgroup.mem_map.2 ⟨emb n.le_succ c * xk (Nat.lt_succ_self n) ξ, mul_mem (emb_row _ hc) (xk_mem_rowGrp ξ), ?_⟩
  rw [map_mul, ← em_rat, ← uu_rv_eq_ratG_xk, e]; rfl
theorem tr_surj (hj : j ≤ n) {g : G K (n + 1)} (hg : g ∈ ΓR K (n + 1) j) :
    ∃ (γ : RationalLatticeNormOne K n j) (ξ : Fin n → K), g = em n.le_succ γ.1.1 * uu (rv ξ) := by
  obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hg
  have hl : SymplecticTransfer.eA (n + 1) K ᵥ* c.val = SymplecticTransfer.eA (n + 1) K := funext fun b => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂, hc (Fin.last n) b (by simpa using hj) (Fin.le_last b)]
    simp [SymplecticTransfer.eA, Fin.ext_iff]
  obtain ⟨c', ξ, e⟩ := mirabolic_decomposition₂ hl
  have hc' : c' ∈ rowGrp n j K := fun a b ha hb => by
    have := hc a.castSucc b.castSucc ha hb
    rw [e, unipotent_mul_emb_castSucc_castSucc] at this
    simpa using this
  refine ⟨⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.rG c', Subgroup.mem_map.2 ⟨c', hc', rfl⟩⟩, (c'⁻¹).val *ᵥ ξ, ?_⟩
  show _ = em n.le_succ (rationalToAdelicGL₄ K _ c') * _
  rw [uu_rv_eq_ratG_xk, em_rat, ← map_mul, embed_mul_columnUnipotent, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, e]
theorem rationalVector_injective₂ : Function.Injective (rv : (Fin n → K) → AdelicRowVector K (Fin n)) := fun a b h =>
  funext fun i => (φK K).injective (congrFun h i)
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {e : H →* G K (n + 1)} (hc : IsClosedEmbedding e) (hG : G1 K (Fin (n + 1)) ≤ e.range)
def tt (q : RationalLatticeNormOne K n j × (Fin n → K)) : H := (ΘN hc hG (q.1.1, cv q.1.1.1 (rv q.2))).1
theorem e_tt (q : RationalLatticeNormOne K n j × (Fin n → K)) : e (tt hc hG q) = em n.le_succ q.1.1.1 * uu (rv q.2) := by
  rw [tt, e_ΘN, th, blockEmbedding_mul_unipotentColumn]
theorem tt_mul (q : RationalLatticeNormOne K n j × (Fin n → K)) (p : GG K n × AdelicRowVector K (Fin n)) :
    tt hc hG q * (ΘN hc hG p).1 = (ΘN hc hG (q.1.1 * p.1, cv q.1.1.1 (rv q.2 + p.2))).1 := hc.injective (by
  rw [map_mul, e_tt, e_ΘN, e_ΘN]
  show em n.le_succ q.1.1.1 * uu (rv q.2) * (uu p.2 * em n.le_succ p.1.1) =
    uu (cv q.1.1.1 (rv q.2 + p.2)) * em n.le_succ (q.1.1.1 * p.1.1)
  rw [map_mul, ← mul_assoc (uu _), ← blockEmbedding_mul_unipotentColumn, unipotentColumn_add]
  simp only [mul_assoc])
def tE (hj : j ≤ n) : RationalLatticeNormOne K n j × (Fin n → K) ≃ (ΓR K (n + 1) j).comap e := Equiv.ofBijective
  (fun q => ⟨tt hc hG q, show e _ ∈ _ by rw [e_tt]; exact tr_mem q.1 q.2⟩) ⟨fun a b h => by
    have h1 : (ΘN hc hG (a.1.1, cv a.1.1.1 (rv a.2))) = ΘN hc hG (b.1.1, cv b.1.1.1 (rv b.2)) :=
      Subtype.ext (congrArg (fun x : (ΓR K (n + 1) j).comap e => x.1) h)
    have h2 := (ΘN hc hG).injective h1
    have h3 : a.1 = b.1 := Subtype.ext (congrArg Prod.fst h2)
    have h4 : cv a.1.1.1 (rv a.2) = cv b.1.1.1 (rv b.2) := congrArg Prod.snd h2
    rw [h3] at h4
    have h5 := congrArg (cv b.1.1.1⁻¹) h4
    simp only [← columnAction_mul, inv_mul_cancel, columnAction_one] at h5
    exact Prod.ext h3 (rationalVector_injective₂ h5), fun y => by
    obtain ⟨γ, ξ, h⟩ := tr_surj hj y.2
    exact ⟨(γ, ξ), Subtype.ext (hc.injective ((e_tt hc hG (γ, ξ)).trans h.symm))⟩⟩
theorem hfd (hj : j ≤ n) {μ : Measure (GG K n)} [μ.IsHaarMeasure] {D : Set (GG K n)} (hD : IsNormOneFundamentalDomain j μ D)
    {φ : H → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ (ΘN hc hG p).1 ∂μ.prod (μV K (Fin n)) = ∫⁻ p, ∑' γ : (ΓR K (n + 1) j).comap e, φ (γ.1 * (ΘN hc hG p).1)
      ∂(μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n))) := by
  have mθ : Measurable fun p : GG K n × AdelicRowVector K (Fin n) => (ΘN hc hG p).1 :=
    (continuous_subtype_val.comp (ΘN hc hG).continuous).measurable
  refine (fold hD (g := fun p => φ (ΘN hc hG p).1) (hφ.comp mθ)).trans (lintegral_congr fun p => ?_)
  rw [← (tE hc hG hj).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun γ => tsum_congr fun ξ => ?_
  rw [show ((tE hc hG hj (γ, ξ)).1) = tt hc hG (γ, ξ) from rfl, tt_mul]
end
end RankinSelbergTheory.MirabolicNormOneGroup
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace RankinSelbergTheory.MirabolicNormOneGroup
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH)
theorem step_main : CMBaseChange.Step := by
  intro K _ _ n H _ _ _ _ _ e μ' μ hc hG hμ' hμ
  obtain ⟨ν, hν, hsec⟩ := sec_th hc hG μ' μ
  have me : MeasurableEmbedding e := hc.measurableEmbedding
  refine ⟨ν.map e, inferInstance, fun j hj D' D hD' hD F hF hFi hI => ?_⟩
  have mθ : Measurable fun p : GG K n × AdelicRowVector K (Fin n) => (ΘN hc hG p).1 :=
    (continuous_subtype_val.comp (ΘN hc hG).continuous).measurable
  have hρ : (μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n))) ≪ μ.prod (μV K (Fin n)) :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  haveI : Countable ((ΓR K (n + 1) j).comap e) := Function.Injective.countable
    (f := fun γ => (⟨e γ.1, γ.2⟩ : ΓR K (n + 1) j))
    fun a b h => Subtype.ext (hc.injective (congrArg (fun x : ΓR K (n + 1) j => x.1) h))
  haveI : IsTopologicalGroup H := inferInstance
  haveI : SecondCountableTopology H := hc.isInducing.secondCountableTopology
  have mT : Measurable fun y : H × (GG K n × AdelicRowVector K (Fin n)) => (ΘN hc hG y.2).1 * y.1 :=
    (mθ.comp measurable_snd).mul measurable_fst
  have key : ∀ f : H → ℝ≥0∞, Measurable f → (∀ γ ∈ (ΓR K (n + 1) j).comap e, ∀ x, f (γ * x) = f x) →
      ∫⁻ x, f x ∂μ'.restrict D' = ∫⁻ y, f ((ΘN hc hG y.2).1 * y.1)
        ∂ν.prod ((μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n)))) := fun f hf hi => by
    rw [lintegral_fundamentalDomain_unfold_quotient mθ hρ hsec (fun φ hφ => hfd hc hG hj hD hφ) hD' hf hi]
    exact (lintegral_prod (fun y : H × (GG K n × AdelicRowVector K (Fin n)) => f ((ΘN hc hG y.2).1 * y.1)) (hf.comp mT).aemeasurable).symm
  obtain ⟨i1, i2⟩ := bochner_integral_eq_of_lintegral_invariant_eq (Γ := (ΓR K (n + 1) j).comap e) mT key (F := fun x => F (e x)) (hF.comp me.measurable)
    (fun γ a x => by rw [map_mul]; exact hFi _ a _) hI
  have ex : ∀ (p : GG K n × AdelicRowVector K (Fin n)) (x : H), e ((ΘN hc hG p).1 * x) = uu p.2 * em n.le_succ p.1.1 * e x := fun p x => by
    rw [map_mul, e_ΘN]; rfl
  simp only [ex] at i1 i2
  refine ⟨me.ae_map_iff.2 i1.prod_right_ae, ?_⟩
  rw [i2, integral_prod _ i1, me.integral_map]
  refine integral_congr_ae ?_
  filter_upwards [i1.prod_right_ae] with x hx
  exact integral_prod _ hx
end RankinSelbergTheory.MirabolicNormOneGroup
namespace CMBaseChange
theorem step : Step := RankinSelbergTheory.MirabolicNormOneGroup.step_main
end CMBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexOrder ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanIwasawa
open AutomorphicRepresentationsGL CMBaseChange
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (UniT)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
def ent (x : ArchimedeanGL₃ K n) (i j : Fin n) : ArchimedeanCompletionProduct K := (fun w => (x.1 w).val i j, fun w => (x.2 w).val i j)
theorem adelicMatrix_entry_fst (g : G K n) (i j) : ((jG g).val i j).1 = ent g.1 i j := rfl
theorem ent_mul (a b : ArchimedeanGL₃ K n) (i j) : ent (a * b) i j = ∑ k, ent a i k * ent b k j := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · simp only [ent, Prod.fst_sum, Finset.sum_apply, Prod.fst_mul, Pi.mul_apply]
    exact Matrix.mul_apply
  · simp only [ent, Prod.snd_sum, Finset.sum_apply, Prod.snd_mul, Pi.mul_apply]
    exact Matrix.mul_apply
theorem ent_one (i j : Fin n) : ent (1 : ArchimedeanGL₃ K n) i j = (1 : Matrix (Fin n) (Fin n) (ArchimedeanCompletionProduct K)) i j := by
  by_cases e : i = j
  · subst e
    rw [Matrix.one_apply_eq]
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · exact Matrix.one_apply_eq i
    · exact Matrix.one_apply_eq i
  · rw [Matrix.one_apply_ne e]
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · exact Matrix.one_apply_ne e
    · exact Matrix.one_apply_ne e
theorem inN_iff_entries {u : ArchimedeanGL₃ K n} : IsArchimedeanUnitriangular u ↔ ∀ i j, j ≤ i → ent u i j = (1 : Matrix (Fin n) (Fin n) (ArchimedeanCompletionProduct K)) i j := by
  constructor
  · intro h i j l
    rw [← ent_one]
    exact Prod.ext (funext fun w => h.1 w i j l) (funext fun w => h.2 w i j l)
  · intro h
    refine ⟨fun w i j l => ?_, fun w i j l => ?_⟩
    · have := congrArg (fun x : ArchimedeanCompletionProduct K => x.1 w) ((h i j l).trans (ent_one i j).symm)
      exact this
    · have := congrArg (fun x : ArchimedeanCompletionProduct K => x.2 w) ((h i j l).trans (ent_one i j).symm)
      exact this
theorem inN_mul {u v : ArchimedeanGL₃ K n} (a : IsArchimedeanUnitriangular u) (b : IsArchimedeanUnitriangular v) : IsArchimedeanUnitriangular (u * v) :=
  RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 (mul_mem (RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.2 a) (RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.2 b))
theorem inN_inv {u : ArchimedeanGL₃ K n} (a : IsArchimedeanUnitriangular u) : IsArchimedeanUnitriangular u⁻¹ := RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 (inv_mem (RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.2 a))
theorem isClosed_setOf_inN : IsClosed {u : ArchimedeanGL₃ K n | IsArchimedeanUnitriangular u} := by
  have : {u : ArchimedeanGL₃ K n | IsArchimedeanUnitriangular u} = (ArchUnipotent K n : Set (ArchimedeanGL₃ K n)) := Set.ext fun u => RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.symm
  rw [this]; exact RankinSelbergTheory.L1.isClosed_archimedeanUnipotent
theorem ent_cont (i j : Fin n) : Continuous fun x : ArchimedeanGL₃ K n => ent x i j :=
  (continuous_pi fun w => (SymplecticTransfer.gl_entry_cont (A := ℝ) i j).comp ((continuous_apply w).comp continuous_fst)).prodMk
    (continuous_pi fun w => (SymplecticTransfer.gl_entry_cont (A := ℂ) i j).comp ((continuous_apply w).comp continuous_snd))
theorem norm_fst_ent (x : ArchimedeanGL₃ K n) (i j w) : ‖(x.1 w).val i j‖ ≤ ‖ent x i j‖ :=
  (norm_le_pi_norm (fun w => (x.1 w).val i j) w).trans (norm_fst_le (ent x i j))
theorem norm_snd_ent (x : ArchimedeanGL₃ K n) (i j w) : ‖(x.2 w).val i j‖ ≤ ‖ent x i j‖ :=
  (norm_le_pi_norm (fun w => (x.2 w).val i j) w).trans (norm_snd_le (ent x i j))
def IsDiagonalElement₃ (a : ArchimedeanGL₃ K n) : Prop := ∀ i j, i ≠ j → ent a i j = 0
theorem diag_unipotent_mul_diagonal {u b : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (hb : IsDiagonalElement₃ b) (i) : ent (u * b) i i = ent b i i := by
  rw [ent_mul, Finset.sum_eq_single i (fun k _ e => by rw [hb k i e, mul_zero]) (by simp),
    inN_iff_entries.1 hu i i le_rfl, Matrix.one_apply_eq, one_mul]
theorem diag_diagonal_mul_unipotent {u b : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (hb : IsDiagonalElement₃ b) (i) : ent (b * u) i i = ent b i i := by
  rw [ent_mul, Finset.sum_eq_single i (fun k _ e => by rw [hb i k e.symm, zero_mul]) (by simp),
    inN_iff_entries.1 hu i i le_rfl, Matrix.one_apply_eq, mul_one]
section box
variable (𝕜 : Type) [RCLike 𝕜]
def box (n : ℕ) (B : ℝ) : Set (GL (Fin n) 𝕜) := {g | ∀ i j, ‖g.val i j‖ ≤ B ∧ ‖(g⁻¹).val i j‖ ≤ B}
theorem box_cpt (B : ℝ) : IsCompact (box 𝕜 n B) := by
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : 𝕜) B
  refine ((SymplecticTransfer.gl_closedEmb (A := 𝕜) (ι := Fin n)).isCompact_preimage (h.prod h)).of_isClosed_subset ?_ fun g hg =>
    ⟨fun i _ j _ => by simpa using (hg i j).1, fun i _ j _ => by simpa using (hg i j).2⟩
  have : box 𝕜 n B = ⋂ i, ⋂ j, ({g : GL (Fin n) 𝕜 | ‖g.val i j‖ ≤ B} ∩ {g | ‖(g⁻¹).val i j‖ ≤ B}) := by
    ext g; simp [box, Set.mem_iInter, forall_and]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_le (SymplecticTransfer.gl_entry_cont i j).norm continuous_const).inter
      (isClosed_le ((SymplecticTransfer.gl_entry_cont i j).comp continuous_inv).norm continuous_const)
end box
def BoundedEntriesBox (K : Type) [Field K] [NumberField K] (n : ℕ) (B : ℝ) : Set (ArchimedeanGL₃ K n) :=
  (Set.pi univ fun _ => box ℝ n B) ×ˢ (Set.pi univ fun _ => box ℂ n B)
theorem isCompact_boundedEntriesBox (B : ℝ) : IsCompact (BoundedEntriesBox K n B) :=
  (isCompact_univ_pi fun _ => box_cpt ℝ B).prod (isCompact_univ_pi fun _ => box_cpt ℂ B)
theorem mem_boundedEntriesBox {x : ArchimedeanGL₃ K n} {B : ℝ} (h : ∀ i j, ‖ent x i j‖ ≤ B ∧ ‖ent x⁻¹ i j‖ ≤ B) : x ∈ BoundedEntriesBox K n B :=
  ⟨fun w _ i j => ⟨(norm_fst_ent x i j w).trans (h i j).1, (norm_fst_ent x⁻¹ i j w).trans (h i j).2⟩,
    fun w _ i j => ⟨(norm_snd_ent x i j w).trans (h i j).1, (norm_snd_ent x⁻¹ i j w).trans (h i j).2⟩⟩
def ArchimedeanMaximalCompact₂ (K : Type) [Field K] [NumberField K] (n : ℕ) : Set (ArchimedeanGL₃ K n) :=
  (Set.pi univ fun _ => (UnitaryMaximalCompact ℝ (Fin n) : Set (GL (Fin n) ℝ))) ×ˢ (Set.pi univ fun _ => (UnitaryMaximalCompact ℂ (Fin n) : Set (GL (Fin n) ℂ)))
theorem isCompact_archimedeanMaximalCompact : IsCompact (ArchimedeanMaximalCompact₂ K n) :=
  (isCompact_univ_pi fun _ => AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact).prod (isCompact_univ_pi fun _ => AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact)
theorem tri {𝕜 : Type} [Field 𝕜] (T : GL (Fin n) 𝕜) (h : T.val.IsUpperTriangular) : ∃ u a : GL (Fin n) 𝕜, UniT u ∧
    (∀ i j, i ≠ j → a.val i j = 0) ∧ (∀ i j, i ≠ j → (a⁻¹).val i j = 0) ∧ T = u * a := by
  have d : ∀ i, T.val i i ≠ 0 := fun i z => T.det_ne_zero (by
    rw [Matrix.det_of_isUpperTriangular h, Finset.prod_eq_zero (f := fun i => T.val i i) (Finset.mem_univ i) z])
  let t : Fin n → 𝕜ˣ := fun i => Units.mk0 _ (d i)
  have ai : (SymplecticTransfer.dg t)⁻¹ = SymplecticTransfer.dg t⁻¹ := (SymplecticTransfer.diagonalGL_inv₃ t).symm
  refine ⟨T * (SymplecticTransfer.dg t)⁻¹, SymplecticTransfer.dg t, fun i j l => ?_, fun i j e => ?_, fun i j e => ?_, by simp⟩
  · rw [ai]
    show (T.val * (SymplecticTransfer.dg t⁻¹).val) i j = _
    rw [SymplecticTransfer.diagonalGL_val, Matrix.mul_diagonal]
    rcases l.lt_or_eq with l | rfl
    · rw [h l, zero_mul, Matrix.one_apply_ne l.ne']
    · rw [Matrix.one_apply_eq]
      simp [t, d]
  · rw [SymplecticTransfer.diagonalGL_val]; exact Matrix.diagonal_apply_ne _ e
  · rw [ai, SymplecticTransfer.diagonalGL_val]; exact Matrix.diagonal_apply_ne _ e
theorem exists_mul_compact_eq_unipotent_mul_diagonal (h : ArchimedeanGL₃ K n) : ∃ k ∈ ArchimedeanMaximalCompact₂ K n, ∃ u a : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u ∧ IsDiagonalElement₃ a ∧ IsDiagonalElement₃ a⁻¹ ∧ h * k = u * a := by
  choose k k1 k2 using fun w => LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_unitary_mul_upperTriangular (h.1 w)
  choose l l1 l2 using fun w => LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_unitary_mul_upperTriangular (h.2 w)
  choose u a u1 a1 a2 e using fun w => tri _ (k2 w)
  choose u' a' u1' a1' a2' e' using fun w => tri _ (l2 w)
  refine ⟨(k, l), ⟨fun w _ => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 (k1 w)), fun w _ => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 (l1 w))⟩,
    (u, u'), (a, a'), ⟨u1, u1'⟩, fun i j x => ?_, fun i j x => ?_, Prod.ext (funext e) (funext e')⟩
  · exact Prod.ext (funext fun w => a1 w i j x) (funext fun w => a1' w i j x)
  · exact Prod.ext (funext fun w => a2 w i j x) (funext fun w => a2' w i j x)
end RankinSelbergTheory.ArchimedeanIwasawa
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexOrder ENNReal Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanIwasawa
open AutomorphicRepresentationsGL CMBaseChange
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (UniT)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
def dl (E : Emb K L) (n : ℕ) (i : Fin n) : ArchimedeanCompletionProduct L := (φK L ((E.δ ^ (n - 1 - i.val) : Lˣ) : L)).1
def dl' (E : Emb K L) (n : ℕ) (i : Fin n) : ArchimedeanCompletionProduct L := (φK L (((E.δ ^ (n - 1 - i.val))⁻¹ : Lˣ) : L)).1
theorem diagonalEntry_mul_inv₂ (E : Emb K L) (i : Fin n) : dl E n i * dl' E n i = 1 := by
  rw [dl, dl', ← Prod.fst_mul, ← map_mul, Units.mul_inv, map_one]; rfl
theorem diagonalEntry_inv_mul (E : Emb K L) (i : Fin n) : dl' E n i * dl E n i = 1 := by rw [mul_comm, diagonalEntry_mul_inv₂]
theorem ent_κ (E : Emb K L) (h : ArchimedeanGL₃ K n) (i j) : ent (E.κI h) i j = dl E n i * E.R (ent h i j) * dl' E n j := by
  have e : jG (E.κ ((h, 1) : G K n)) = GeneralLinearGroup.map (φK L) (diagonalPowerMatrix₂ E.δ n) *
      GeneralLinearGroup.map E.A (jG ((h, 1) : G K n)) * GeneralLinearGroup.map (φK L) (SymplecticTransfer.dg (fun i : Fin n => (E.δ ^ (n - 1 - i.val))⁻¹)) := by
    have hi : (diagonalPowerMatrix₂ E.δ n)⁻¹ = SymplecticTransfer.dg (fun i : Fin n => (E.δ ^ (n - 1 - i.val))⁻¹) := (SymplecticTransfer.diagonalGL_inv₃ _).symm
    rw [Emb.κ, map_mul, map_mul, map_inv, Emb.D, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, ← map_inv, hi]
    congr 2
  have e2 := congrArg (fun M : GL (Fin n) (AdeleRingProduct L) => (M.val i j).1) e
  rw [adelicMatrix_entry_fst] at e2
  refine e2.trans ?_
  show ((Matrix.map (SymplecticTransfer.dg fun i : Fin n => E.δ ^ (n - 1 - i.val)).val (φK L) * ((jG ((h, 1) : G K n)).val.map E.A) *
    Matrix.map (SymplecticTransfer.dg (fun i : Fin n => (E.δ ^ (n - 1 - i.val))⁻¹)).val (φK L)) i j).1 = _
  rw [SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl
theorem R_inj (E : Emb K L) {x : ArchimedeanCompletionProduct K} (h : E.R x = 0) : x = 0 := by
  have := E.R_norm x
  rw [h, norm_zero] at this
  exact norm_eq_zero.1 this.symm
theorem R_inj' (E : Emb K L) {x y : ArchimedeanCompletionProduct K} (h : E.R x = E.R y) : x = y := by
  have : E.R (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.1 (R_inj E this)
theorem ent_κ_diag (E : Emb K L) (h : ArchimedeanGL₃ K n) (i) : ent (E.κI h) i i = E.R (ent h i i) := by
  rw [ent_κ, mul_comm (dl E n i), mul_assoc, diagonalEntry_mul_inv₂, mul_one]
theorem Dg_kappaI_of_Dg (E : Emb K L) {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) : IsDiagonalElement₃ (E.κI a) := fun i j e => by
  rw [ent_κ, h i j e, map_zero, mul_zero, zero_mul]
theorem N_of (E : Emb K L) {s : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular (E.κI s)) : IsArchimedeanUnitriangular s := by
  refine inN_iff_entries.2 fun i j l => ?_
  have a := inN_iff_entries.1 h i j l
  rcases l.lt_or_eq with l | rfl
  · rw [Matrix.one_apply_ne l.ne'] at a ⊢
    rw [ent_κ] at a
    apply R_inj E
    have := congrArg (fun x => dl' E n i * x * dl E n j) a
    simp only [zero_mul, mul_zero] at this
    rw [← this]
    calc E.R (ent s i j) = (dl' E n i * dl E n i) * E.R (ent s i j) * (dl' E n j * dl E n j) := by
          rw [diagonalEntry_inv_mul, diagonalEntry_inv_mul, one_mul, mul_one]
      _ = _ := by ring
  · rw [Matrix.one_apply_eq] at a ⊢
    rw [ent_κ_diag] at a
    exact R_inj' E (a.trans (map_one E.R).symm)
theorem κ_mul (E : Emb K L) (a b : G K n) : E.κ (a * b) = E.κ a * E.κ b := by
  simp only [Emb.κ, map_mul]; group
theorem κI_mul (E : Emb K L) (a b : ArchimedeanGL₃ K n) : E.κI (a * b) = E.κI a * E.κI b := by
  have : ((a * b, 1) : G K n) = (a, 1) * (b, 1) := Prod.ext rfl (mul_one 1).symm
  rw [Emb.κI, this, κ_mul]
  rfl
def κH (E : Emb K L) : ArchimedeanGL₃ K n →* ArchimedeanGL₃ L n := MonoidHom.mk' E.κI (κI_mul E)
theorem κI_inv (E : Emb K L) (a : ArchimedeanGL₃ K n) : E.κI a⁻¹ = (E.κI a)⁻¹ := map_inv (κH E) a
theorem κI_one (E : Emb K L) : E.κI (1 : ArchimedeanGL₃ K n) = 1 := map_one (κH E)
section main
variable (hC : Cmp) (E : Emb K L)
include hC
theorem κI_cont : Continuous (E.κI : ArchimedeanGL₃ K n → ArchimedeanGL₃ L n) := by
  have c : Continuous fun h : ArchimedeanGL₃ K n => ((h, 1) : G K n) := continuous_id.prodMk continuous_const
  exact continuous_fst.comp ((continuous_const.mul ((hC K L E n).1.comp c)).mul continuous_const)
theorem κI_N {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) : IsArchimedeanUnitriangular (E.κI u) ∧ cb true (E.κI u) = 1 :=
  (hC K L E n).2.2.2.2.2.2.2.2.1 u h
theorem exists_compact_unipotent_descent {Q : Set (ArchimedeanGL₃ L n)} (hQ : IsCompact Q) : ∃ C : Set (ArchimedeanGL₃ K n), IsCompact C ∧
    ∀ h u, IsArchimedeanUnitriangular u → ∀ ρ ∈ Q, E.κI h = u * ρ → ∃ u₀, IsArchimedeanUnitriangular u₀ ∧ ∃ c ∈ C, h = u₀ * c := by
  have cK := (isCompact_archimedeanMaximalCompact (K := K) (n := n)).image (κI_cont hC E (n := n))
  have cQ := hQ.mul cK
  let F : ArchimedeanGL₃ L n → ℝ := fun c => ∑ i, ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖)
  have cF : Continuous F := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (ent_cont i j).norm.add ((ent_cont i j).comp continuous_inv).norm
  obtain ⟨M, hM⟩ := cQ.exists_bound_of_continuousOn cF.continuousOn
  have bd : ∀ c ∈ Q * E.κI '' ArchimedeanMaximalCompact₂ K n, ∀ i j, ‖ent c i j‖ ≤ |M| ∧ ‖ent c⁻¹ i j‖ ≤ |M| := fun c hc i j => by
    have nn : ∀ i j, 0 ≤ ‖ent c i j‖ + ‖ent c⁻¹ i j‖ := fun i j => by positivity
    have a1 : ‖ent c i j‖ + ‖ent c⁻¹ i j‖ ≤ ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖) :=
      Finset.single_le_sum (f := fun j => ‖ent c i j‖ + ‖ent c⁻¹ i j‖) (fun j _ => nn i j) (Finset.mem_univ j)
    have a2 : ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖) ≤ F c :=
      Finset.single_le_sum (f := fun i => ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖))
        (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ i)
    have a3 : F c ≤ |M| := (le_abs_self _).trans ((hM c hc).trans (le_abs_self _))
    have := norm_nonneg (ent c i j)
    have := norm_nonneg (ent c⁻¹ i j)
    constructor <;> linarith
  refine ⟨BoundedEntriesBox K n |M| * (ArchimedeanMaximalCompact₂ K n)⁻¹, (isCompact_boundedEntriesBox _).mul isCompact_archimedeanMaximalCompact.inv, fun h u hu ρ hρ e => ?_⟩
  obtain ⟨k, hk, u₀, a, hu₀, ha, ha', e₀⟩ := exists_mul_compact_eq_unipotent_mul_diagonal h
  let c := ρ * E.κI k
  have hc : c ∈ Q * E.κI '' ArchimedeanMaximalCompact₂ K n := Set.mul_mem_mul hρ ⟨k, hk, rfl⟩
  let u₂ := u⁻¹ * E.κI u₀
  have hu₂ : IsArchimedeanUnitriangular u₂ := inN_mul (inN_inv hu) (κI_N hC E hu₀).1
  have ec : c = u₂ * E.κI a := by
    have := congrArg E.κI e₀
    rw [κI_mul, κI_mul, e] at this
    simp only [c, u₂, mul_assoc]
    rw [← this]; group
  have ec' : c⁻¹ = E.κI a⁻¹ * u₂⁻¹ := by rw [ec, _root_.mul_inv_rev, κI_inv]
  have b1 : ∀ i, ent c i i = E.R (ent a i i) := fun i => by
    rw [ec, diag_unipotent_mul_diagonal hu₂ (Dg_kappaI_of_Dg E ha), ent_κ_diag]
  have b2 : ∀ i, ent c⁻¹ i i = E.R (ent a⁻¹ i i) := fun i => by
    rw [ec', diag_diagonal_mul_unipotent (inN_inv hu₂) (Dg_kappaI_of_Dg E ha'), ent_κ_diag]
  have ha2 : a ∈ BoundedEntriesBox K n |M| := mem_boundedEntriesBox fun i j => by
    by_cases x : i = j
    · subst x
      have := bd c hc i i
      rw [b1, b2, E.R_norm, E.R_norm] at this
      exact this
    · rw [ha i j x, ha' i j x, norm_zero]; exact ⟨abs_nonneg _, abs_nonneg _⟩
  refine ⟨u₀, hu₀, a * k⁻¹, Set.mul_mem_mul ha2 (Set.inv_mem_inv.2 hk), ?_⟩
  rw [← mul_assoc, ← e₀]; group
theorem exists_nhds_unipotent_descent {O : Set (ArchimedeanGL₃ K n)} (hO : O ∈ 𝓝 (1 : ArchimedeanGL₃ K n)) {Q : Set (ArchimedeanGL₃ L n)} (hQ : IsCompact Q) :
    ∃ V ∈ 𝓝 (1 : ArchimedeanGL₃ L n), ∀ h u, IsArchimedeanUnitriangular u → ∀ ρ ∈ Q ∩ V, E.κI h = u * ρ → ∃ u₀, IsArchimedeanUnitriangular u₀ ∧ ∃ o ∈ O, h = u₀ * o := by
  obtain ⟨C, cC, hAC⟩ := exists_compact_unipotent_descent hC E hQ
  let Sat : Set (ArchimedeanGL₃ K n) := {u : ArchimedeanGL₃ K n | IsArchimedeanUnitriangular u} * interior O
  have oS : IsOpen Sat := isOpen_interior.mul_left
  have cS := (cC.diff oS).image (κI_cont hC E (n := n))
  have sub : E.κI '' (C \ Sat) ⊆ {u : ArchimedeanGL₃ L n | IsArchimedeanUnitriangular u}ᶜ := by
    rintro _ ⟨s, ⟨-, hs⟩, rfl⟩ hN
    exact hs ⟨s, N_of E hN, 1, mem_interior_iff_mem_nhds.2 hO, mul_one s⟩
  obtain ⟨V, hV, hV2⟩ := compact_open_separated_mul_right cS isClosed_setOf_inN.isOpen_compl sub
  refine ⟨V⁻¹, inv_mem_nhds_one _ hV, fun h u hu ρ hρ e => ?_⟩
  obtain ⟨u₀, hu₀, c, hc, rfl⟩ := hAC h u hu ρ hρ.1 e
  by_cases x : c ∈ Sat
  · obtain ⟨u₁, hu₁, o, ho, rfl⟩ := x
    exact ⟨u₀ * u₁, inN_mul hu₀ hu₁, o, interior_subset ho, (mul_assoc _ _ _).symm⟩
  · exfalso
    have m := hV2 (Set.mul_mem_mul ⟨c, ⟨hc, x⟩, rfl⟩ (Set.mem_inv.1 hρ.2))
    apply m
    have : E.κI c * ρ⁻¹ = (E.κI u₀)⁻¹ * u := by
      rw [κI_mul] at e
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, e]; group
    rw [this]
    exact inN_mul (inN_inv (κI_N hC E hu₀).1) hu
end main
end RankinSelbergTheory.ArchimedeanIwasawa
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexOrder ENNReal Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanIwasawa
open AutomorphicRepresentationsGL CMBaseChange
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one archimedeanAbsDet_unipotent_mul archimedeanAbsDet_pos continuous_archimedeanAbsDet₂ cpow_cont int_sat differentiable_integral_mul_archimedeanAbsDet_cpow sat' norm_archimedeanCharacter)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem re_half {z y : ℂ} (hz : ‖z - 1‖ < 1 / 8) (hy : ‖y - 1‖ < 1 / 8) : 1 / 2 ≤ (z * y).re := by
  have e : z * y - 1 = (z - 1) * (y - 1) + (z - 1) + (y - 1) := by ring
  have b : ‖z * y - 1‖ ≤ 1 / 2 := by
    rw [e]
    calc _ ≤ ‖(z - 1) * (y - 1)‖ + ‖z - 1‖ + ‖y - 1‖ := norm_add₃_le
      _ = ‖z - 1‖ * ‖y - 1‖ + ‖z - 1‖ + ‖y - 1‖ := by rw [norm_mul]
      _ ≤ 1 / 2 := by nlinarith [norm_nonneg (z - 1), norm_nonneg (y - 1)]
  have := (abs_le.1 ((Complex.abs_re_le_norm (z * y - 1)).trans b)).1
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith
theorem concl {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {O : Set (ArchimedeanGL₃ K n)} (cO : IsCompact O) {s₀ : ℂ}
    (hOa : ∀ x ∈ O, 1 / 2 ≤ adI x ∧ adI x ≤ 2) (hOs : ∀ x ∈ O, ‖((adI x : ℝ) : ℂ) ^ s₀ - 1‖ < 1 / 8)
    {g : ArchimedeanGL₃ K n → ℂ} (gc : Continuous g) (g1 : g 1 = 1) (gN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, g (u * x) = g x)
    (key : ∀ x, g x ≠ 0 → ∃ u₀, IsArchimedeanUnitriangular u₀ ∧ ∃ o ∈ O, x = u₀ * o ∧ ∃ r : ℝ, 0 ≤ r ∧ ∃ z : ℂ, ‖z - 1‖ < 1 / 8 ∧ g o = r * z) :
    (∀ s : ℂ, Integrable (fun h => g h * (adI h : ℂ) ^ s) ν) ∧
    Differentiable ℂ (fun s : ℂ => ∫ h, g h * (adI h : ℂ) ^ s ∂ν) ∧ ∫ h, g h * (adI h : ℂ) ^ s₀ ∂ν ≠ 0 := by
  obtain ⟨s1, s2, -⟩ := (RankinSelbergTheory.L1.sec K n).2 ν hν
  have hsat : ∀ h, g h ≠ 0 → h ∈ sat' O := fun h e => by
    obtain ⟨u, hu, ρ, hρ, r, -⟩ := key h e; exact ⟨u, hu, ρ, hρ, r⟩
  have hb : ∀ x, g x ≠ 0 → 1 / 2 ≤ adI x ∧ adI x ≤ 2 := fun x e => by
    obtain ⟨u, hu, ρ, hρ, rfl, -⟩ := key x e; rw [archimedeanAbsDet_unipotent_mul hu]; exact hOa ρ hρ
  have Ig : Integrable g ν := int_sat cO (s1 O cO) gc (fun u hu x => by rw [gN u hu]) hsat
  have Is : ∀ s : ℂ, Integrable (fun h => g h * (adI h : ℂ) ^ s) ν := fun s =>
    int_sat cO (s1 O cO) (gc.mul (cpow_cont s)) (fun u hu x => by rw [gN u hu, archimedeanAbsDet_unipotent_mul hu])
      fun x e => hsat x (left_ne_zero_of_mul e)
  refine ⟨Is, ?_, fun e0 => ?_⟩
  · simpa using differentiable_integral_mul_archimedeanAbsDet_cpow Ig hb 0
  have low : ∀ x, 1 / 4 * ‖g x‖ ≤ (g x * (adI x : ℂ) ^ s₀).re := fun x => by
    by_cases z0 : g x = 0
    · simp [z0]
    obtain ⟨u, hu, o, ho, rfl, r, r0, z, hz, e⟩ := key x z0
    rw [gN u hu, archimedeanAbsDet_unipotent_mul hu, e, mul_assoc, Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r0]
    have h1 := re_half hz (hOs o ho)
    have h2 : ‖z‖ ≤ 2 := by
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith
    nlinarith [norm_nonneg z]
  have p : 0 < ∫ x, ‖g x‖ ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun x => norm_nonneg _) Ig.norm]
    have O' : IsOpen {x | g x ≠ 0} := isOpen_ne_fun gc continuous_const
    refine (s2 _ O' ⟨1, by simp [g1]⟩).trans_le (measure_mono ?_)
    rintro _ ⟨u, hu, ρ, hρ, rfl⟩
    simpa [Function.mem_support, gN u hu] using hρ
  have e1 : (∫ x, g x * (adI x : ℂ) ^ s₀ ∂ν).re = ∫ x, (g x * (adI x : ℂ) ^ s₀).re ∂ν :=
    (Complex.reCLM.integral_comp_comm (Is s₀)).symm
  have e2 : ∫ x, 1 / 4 * ‖g x‖ ∂ν ≤ ∫ x, (g x * (adI x : ℂ) ^ s₀).re ∂ν :=
    integral_mono (Ig.norm.const_mul _) (Is s₀).re low
  rw [integral_const_mul, ← e1, e0, Complex.zero_re] at e2
  linarith
theorem arch (hC : Cmp) : Arch := by
  intro K L _ _ _ _ _ E n ν s₀ hν
  have hκ := κI_cont hC E (n := n)
  have one_cb : cb true (1 : ArchimedeanGL₃ L n) = 1 := by
    have := (κI_N hC E (n := n) (u := 1) (RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 (one_mem _))).2
    rwa [κI_one] at this
  have Vc : {x : ArchimedeanGL₃ L n | ‖cb true x - 1‖ < 1 / 8} ∈ 𝓝 (1 : ArchimedeanGL₃ L n) := by
    have c : Continuous fun x : ArchimedeanGL₃ L n => ‖cb true x - 1‖ := ((RankinSelbergTheory.A1.continuous_cb true).sub continuous_const).norm
    exact (isOpen_lt c continuous_const).mem_nhds (by simp [one_cb])
  obtain ⟨W, hW, hW2⟩ := exists_nhds_split_inv Vc
  have O1 : {x : ArchimedeanGL₃ K n | ‖((adI x : ℝ) : ℂ) ^ s₀ - 1‖ < 1 / 8} ∈ 𝓝 (1 : ArchimedeanGL₃ K n) := by
    have c : Continuous fun x : ArchimedeanGL₃ K n => ‖((adI x : ℝ) : ℂ) ^ s₀ - 1‖ := ((cpow_cont s₀).sub continuous_const).norm
    exact (isOpen_lt c continuous_const).mem_nhds (by simp [archimedeanAbsDet_one])
  have O2 : {x : ArchimedeanGL₃ K n | 1 / 2 < adI x} ∈ 𝓝 (1 : ArchimedeanGL₃ K n) :=
    (isOpen_lt continuous_const continuous_archimedeanAbsDet₂).mem_nhds (by simp [archimedeanAbsDet_one]; norm_num)
  have O3 : {x : ArchimedeanGL₃ K n | adI x < 2} ∈ 𝓝 (1 : ArchimedeanGL₃ K n) :=
    (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const).mem_nhds (by simp [archimedeanAbsDet_one])
  have O4 : E.κI ⁻¹' W ∈ 𝓝 (1 : ArchimedeanGL₃ K n) := hκ.continuousAt.preimage_mem_nhds (by rwa [κI_one])
  obtain ⟨O, hO, hOs, cO⟩ := local_compact_nhds (Filter.inter_mem (Filter.inter_mem O1 O2) (Filter.inter_mem O3 O4))
  obtain ⟨Q, cQ, hQ⟩ := exists_compact_mem_nhds (1 : ArchimedeanGL₃ L n)
  obtain ⟨V, hV, hB⟩ := exists_nhds_unipotent_descent hC E hO cQ
  refine ⟨Q ∩ V ∩ W, Filter.inter_mem (Filter.inter_mem hQ hV) hW, fun f hf => ?_⟩
  obtain ⟨fc, f1, fN, fs⟩ := hf
  refine concl hν cO (fun x hx => ⟨(hOs hx).1.2.le, (hOs hx).2.1.le⟩) (fun x hx => (hOs hx).1.1) (g := fun h => f (E.κI h))
    (fc.comp hκ) (by simp [κI_one, f1]) (fun u hu x => ?_) fun x hx => ?_
  · obtain ⟨a, b⟩ := κI_N hC E hu
    show f (E.κI (u * x)) = f (E.κI x)
    rw [κI_mul, fN _ a, b, one_mul]
  obtain ⟨u, hu, ρ, hρ, e, f0⟩ := fs _ hx
  obtain ⟨u₀, hu₀, o, ho, rfl⟩ := hB x u hu ρ hρ.1 e
  have N₀ := (κI_N hC E hu₀).1
  let u' := (E.κI u₀)⁻¹ * u
  have hu' : IsArchimedeanUnitriangular u' := inN_mul (inN_inv N₀) hu
  have eo : E.κI o = u' * ρ := by
    rw [κI_mul] at e
    simp only [u', mul_assoc]
    rw [← e]; group
  have mc : ‖cb true u' - 1‖ < 1 / 8 := by
    have := hW2 _ (hOs ho).2.2 _ hρ.2
    rwa [eo, mul_div_cancel_right] at this
  have hre := Complex.le_def.1 f0
  have e1 : f ρ = ((f ρ).re : ℝ) := Complex.ext rfl (by simpa using hre.2.symm)
  refine ⟨u₀, hu₀, o, ho, rfl, (f ρ).re, by simpa using hre.1, cb true u', mc, ?_⟩
  show f (E.κI o) = _
  rw [eo, fN _ hu', e1]
  simp [mul_comm]
end RankinSelbergTheory.ArchimedeanIwasawa
end
end
