import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.EllipticOrbitalIntegrals
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HomomorphismConvolutionOperators
open LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel
variable {H K : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  {ν : Measure K} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
theorem integrable_mul_comp_inv_mul {e : K → ℂ} {b : H → ℂ} (he : Integrable e ν) (hb : Integrable b μ) (j : K →* H)
    (hj : Continuous j) : Integrable (fun p : K × H => e p.1 * b ((j p.1)⁻¹ * p.2)) (ν.prod μ) := by
  have hm : MeasurePreserving (fun p : K × H => (p.1, (j p.1)⁻¹ * p.2)) (ν.prod μ) (ν.prod μ) :=
    MeasurePreserving.skew_product (f := id) (g := fun h x => (j h)⁻¹ * x) (MeasurePreserving.id ν)
      ((by fun_prop : Continuous fun p : K × H => (j p.1)⁻¹ * p.2).measurable)
      (.of_forall fun h => map_mul_left_eq_self μ _)
  exact hm.integrable_comp_of_integrable (he.mul_prod hb)
theorem integrable_mul_comp_mul_inv {e : K → ℂ} {b : H → ℂ} (he : Integrable e ν) (hb : Integrable b μ) (j : K →* H)
    (hj : Continuous j) : Integrable (fun p : K × H => e p.1 * b (p.2 * (j p.1)⁻¹)) (ν.prod μ) := by
  have hm : MeasurePreserving (fun p : K × H => (p.1, p.2 * (j p.1)⁻¹)) (ν.prod μ) (ν.prod μ) :=
    MeasurePreserving.skew_product (f := id) (g := fun h x => x * (j h)⁻¹) (MeasurePreserving.id ν)
      ((by fun_prop : Continuous fun p : K × H => p.2 * (j p.1)⁻¹).measurable)
      (.of_forall fun h => map_mul_right_eq_self μ _)
  exact hm.integrable_comp_of_integrable (he.mul_prod hb)
theorem op_comp_mul_op (π : UnitaryContinuousRep H) (j : K →* H) (hj : Continuous j) {e : K → ℂ} {b : H → ℂ} (he : Integrable e ν)
    (hb : Integrable b μ) :
    Op (π.comp j hj) ν e * Op π μ b = Op π μ (fun g => ∫ h, e h * b ((j h)⁻¹ * g) ∂ν) := by
  ext v
  have hp := integrable_mul_comp_inv_mul he hb j hj
  have hI : Integrable (fun p : K × H => (e p.1 * b ((j p.1)⁻¹ * p.2)) • π.ρ p.2 v) (ν.prod μ) :=
    (hp.norm.mul_const ‖v‖).mono' (hp.1.smul ((π.cont v).comp continuous_snd).aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  rw [ContinuousLinearMap.mul_apply, Op_eq π hp.integral_prod_right, Op_eq (π.comp j hj) he]
  simp only [← integral_smul_const]
  rw [← integral_integral_swap hI]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have := DFunLike.congr_fun (Op_left π hb (j h)) v
  rw [Op_eq π (hb.comp_mul_left _)] at this
  simp only [mul_smul, integral_smul, this]; rfl
theorem op_mul_op_comp (π : UnitaryContinuousRep H) (j : K →* H) (hj : Continuous j) {e : K → ℂ} {b : H → ℂ} (he : Integrable e ν)
    (hb : Integrable b μ) :
    Op π μ b * Op (π.comp j hj) ν e = Op π μ (fun g => ∫ h, e h * b (g * (j h)⁻¹) ∂ν) := by
  ext v
  have hp := integrable_mul_comp_mul_inv he hb j hj
  have hI : Integrable (fun p : K × H => (e p.1 * b (p.2 * (j p.1)⁻¹)) • π.ρ p.2 v) (ν.prod μ) :=
    (hp.norm.mul_const ‖v‖).mono' (hp.1.smul ((π.cont v).comp continuous_snd).aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  rw [ContinuousLinearMap.mul_apply, Op_eq π hp.integral_prod_right, Op_eq (π.comp j hj) he,
    ← (Op π μ b).integral_comp_comm ((π.comp j hj).op_int he v)]
  simp only [← integral_smul_const]
  rw [← integral_integral_swap hI]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have := DFunLike.congr_fun (Op_right π hb (j h)) v
  rw [Op_eq π (hb.comp_mul_right _)] at this
  simp only [mul_smul, integral_smul, this, map_smul]; rfl
theorem opE {G : Type} [Group G] [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (π : UnitaryContinuousRep G) {m : Measure G} {a : G → ℂ} (h : Integrable a m) (v : π.E) :
    Op π m a v = ∫ x, a x • π.ρ x v ∂m := by
  rw [Op, dif_pos h]; rfl
theorem op_comp_mul_op_comp_apply (π : UnitaryContinuousRep H) (j j' : K →* H) (hj : Continuous j) (hj' : Continuous j') {ν' : Measure K}
    [ν'.IsHaarMeasure] [ν'.IsMulRightInvariant] {e e' : K → ℂ} (he : Integrable e ν) (he' : Integrable e' ν') (v : π.E) :
    (Op (π.comp j hj) ν e * Op (π.comp j' hj') ν' e') v =
      ∫ h, ∫ h', (e h * e' h') • π.ρ (j h * j' h') v ∂ν' ∂ν := by
  rw [ContinuousLinearMap.mul_apply, opE _ he', opE _ he]
  have hi : Integrable (fun x => e' x • π.ρ (j' x) v) ν' := (π.comp j' hj').op_int he' v
  refine integral_congr_ae (.of_forall fun h => ?_)
  change e h • π.ρ (j h) (∫ x, e' x • π.ρ (j' x) v ∂ν') = _
  rw [← π.L_apply,
    ← (π.L (j h)).integral_comp_comm hi, ← integral_smul]
  refine integral_congr_ae (.of_forall fun h' => ?_)
  simp only [map_smul, mul_smul, π.L_apply, π.mul]
theorem Op_comm (π : UnitaryContinuousRep H) (j j' : K →* H) (hj : Continuous j) (hj' : Continuous j')
    (hc : ∀ h h', j h * j' h' = j' h' * j h) {ν' : Measure K} [ν'.IsHaarMeasure] [ν'.IsMulRightInvariant] {e e' : K → ℂ}
    (he : Integrable e ν) (he' : Integrable e' ν') :
    Commute (Op (π.comp j hj) ν e) (Op (π.comp j' hj') ν' e') := by
  show _ * _ = _ * _
  ext v
  rw [op_comp_mul_op_comp_apply π j j' hj hj' he he' v, op_comp_mul_op_comp_apply (ν := ν') (ν' := ν) π j' j hj' hj he' he v]
  have hI : Integrable (fun p : K × K => (e p.1 * e' p.2) • π.ρ (j p.1 * j' p.2) v) (ν.prod ν') :=
    ((he.mul_prod he').norm.mul_const ‖v‖).mono' ((he.mul_prod he').1.smul
      ((π.cont v).comp (by fun_prop : Continuous fun p : K × K => j p.1 * j' p.2)).aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  rw [integral_integral_swap hI]
  refine integral_congr_ae (.of_forall fun h' => integral_congr_ae (.of_forall fun h => ?_))
  simp only [hc, mul_comm (e h)]
end QuaternionJacquetLanglands.HomomorphismConvolutionOperators
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG Op)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HomomorphismConvolutionOperators
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem cpE (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : IsEmpty (CP F) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩
def qm (x : (RP F → RealGL2) × FiniteAdelicGL2 F) : AdelicGL2₂ F := haveI := cpE F; ((x.1, fun w => isEmptyElim w), x.2)
theorem continuous_qm : Continuous (qm (F := F)) :=
  (continuous_fst.prodMk continuous_const).prodMk continuous_snd
theorem qm_components_eq_self (g : AdelicGL2₂ F) : qm (g.1.1, g.2) = g :=
  haveI := cpE F; Prod.ext (Prod.ext rfl (funext fun w => isEmptyElim w)) rfl
theorem pureTensor_continuous_compactSupport [LG (AdelicGL2₂ F)] (a : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (hf : IsContinuousCompactSupport₈ f) :
    IsContinuousCompactSupport₈ (tn a f) := by
  refine ⟨(continuous_finsetProd _ fun w _ => (ha w).1.comp ((continuous_apply w).comp
    (continuous_fst.comp continuous_fst))).mul (hf.1.comp continuous_snd), ?_⟩
  have hK : IsCompact ((Set.univ.pi fun w => tsupport (a w)) ×ˢ tsupport f) :=
    (isCompact_univ_pi fun w => (ha w).2).prod hf.2
  have : T2Space (AdelicGL2₂ F) := LG.toT2Space
  have : R1Space (AdelicGL2₂ F) := T2Space.r1Space
  refine HasCompactSupport.intro (hK.image continuous_qm) fun g hg => ?_
  by_contra h0
  refine hg ⟨(g.1.1, g.2), ⟨fun w _ => subset_tsupport _ ?_, subset_tsupport _ ?_⟩, qm_components_eq_self g⟩
  · exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) w (Finset.mem_univ _)
  · exact right_ne_zero_of_mul h0
theorem adj_tn (a : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) : adj (tn a f) = tn (fun w => adj (a w)) (adj f) := by
  funext g; simp [adj, tn, map_prod]
theorem convolution_pureTensor (hS : SimpleTraceFormula.AdelicGroupProperties) (m : CompatibleHaarMeasures F) [LG (AdelicGL2₂ F)] [LG RealGL2] [IsTwoSidedHaarMeasure m.μ] [∀ w, IsTwoSidedHaarMeasure (m.mw w)]
    (a a' : RP F → RealGL2 → ℂ) (f f' : FiniteAdelicGL2 F → ℂ) (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (ha' : ∀ w, IsContinuousCompactSupport₈ (a' w)) (hf : IsContinuousCompactSupport₈ f)
    (hf' : IsContinuousCompactSupport₈ f') : cv m.μ (tn a f) (tn a' f') = tn (fun w => cv (m.mw w) (a w) (a' w)) (cv m.mf f f') := by
  have : LG (FiniteAdelicGL2 F) := (hS F 2).lgF
  have : IsTwoSidedHaarMeasure m.mf := (hS F 2).uhF _ m.hf
  have : SecondCountableTopology (FiniteAdelicGL2 F) := LG.toSecondCountableTopology
  have : LocallyCompactSpace (FiniteAdelicGL2 F) := LG.toLocallyCompactSpace
  have : IsLocallyFiniteMeasure m.mf := inferInstance
  have : SigmaFinite m.mf := sigmaFinite_of_locallyFinite
  funext g
  let A : (RP F → RealGL2) → ℂ := fun x => ∏ w, (a w (x w) * a' w ((x w)⁻¹ * g.1.1 w))
  let B : FiniteAdelicGL2 F → ℂ := fun y => f y * f' (y⁻¹ * g.2)
  have hp : Measurable fun y : AdelicGL2₂ F => (y.1.1, y.2) :=
    (CompatibilityTheory.measurable_pi_lambda _ fun w => ((continuous_apply w).comp (continuous_fst.comp
      continuous_fst)).measurable).prodMk continuous_snd.measurable
  have hc : Continuous fun z : (RP F → RealGL2) × FiniteAdelicGL2 F => A z.1 * B z.2 := by
    refine (continuous_finsetProd _ fun w _ => ((ha w).1.comp ((continuous_apply w).comp continuous_fst)).mul
      ((ha' w).1.comp (((continuous_apply w).comp continuous_fst).inv.mul continuous_const))).mul
      ((hf.1.comp continuous_snd).mul (hf'.1.comp (continuous_snd.inv.mul continuous_const)))
  have e1 : cv m.μ (tn a f) (tn a' f') g = ∫ y, (fun z : (RP F → RealGL2) × FiniteAdelicGL2 F => A z.1 * B z.2) (y.1.1, y.2) ∂m.μ := by
    unfold cv; congr 1; funext y
    simp only [A, B, tn, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply,
      Finset.prod_mul_distrib]; ring
  have e2 := integral_fintype_prod_eq_prod (μ := m.mw) (fun w x => a w x * a' w (x⁻¹ * g.1.1 w))
  rw [e1, ← integral_map hp.aemeasurable hc.aestronglyMeasurable, m.pr, integral_prod_mul A B]
  simp only [A] at e2 ⊢
  rw [e2]; rfl
end QuaternionJacquetLanglands.HomomorphismConvolutionOperators
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG Op)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HomomorphismConvolutionOperators
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem inv_realPlaceInclusion_mul_apply_self (w : RP F) (h : RealGL2) (g : AdelicGL2₂ F) : ((jR w h)⁻¹ * g).1.1 w = h⁻¹ * g.1.1 w := by simp [jR]
theorem inv_realPlaceInclusion_mul_apply_ne {w w' : RP F} (hw : w' ≠ w) (h : RealGL2) (g : AdelicGL2₂ F) : ((jR w h)⁻¹ * g).1.1 w' = g.1.1 w' := by
  simp [jR, Pi.mulSingle_eq_of_ne hw]
theorem inv_realPlaceInclusion_mul_snd (w : RP F) (h : RealGL2) (g : AdelicGL2₂ F) : ((jR w h)⁻¹ * g).2 = g.2 := by simp [jR]
theorem mul_inv_realPlaceInclusion_apply_self (w : RP F) (h : RealGL2) (g : AdelicGL2₂ F) : (g * (jR w h)⁻¹).1.1 w = g.1.1 w * h⁻¹ := by simp [jR]
theorem mul_inv_realPlaceInclusion_apply_ne {w w' : RP F} (hw : w' ≠ w) (h : RealGL2) (g : AdelicGL2₂ F) : (g * (jR w h)⁻¹).1.1 w' = g.1.1 w' := by
  simp [jR, Pi.mulSingle_eq_of_ne hw]
theorem mul_inv_realPlaceInclusion_snd (w : RP F) (h : RealGL2) (g : AdelicGL2₂ F) : (g * (jR w h)⁻¹).2 = g.2 := by simp [jR]
def RealFactorsAway (a : RP F → RealGL2 → ℂ) (w : RP F) (g : AdelicGL2₂ F) : ℂ := ∏ w' ∈ Finset.univ.erase w, a w' (g.1.1 w')
theorem tn_eq_of_agree_away_from_place (a : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (w : RP F) (g g' : AdelicGL2₂ F) (h1 : ∀ w', w' ≠ w → g'.1.1 w' = g.1.1 w')
    (h2 : g'.2 = g.2) : tn a f g' = a w (g'.1.1 w) * RealFactorsAway a w g * f g.2 := by
  unfold tn RealFactorsAway
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    Finset.prod_congr rfl fun w' hw' => by rw [h1 w' (Finset.ne_of_mem_erase hw')], h2, mul_assoc]
theorem tn_update (a : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (w : RP F) (C : RealGL2 → ℂ) (g : AdelicGL2₂ F) :
    tn (Function.update a w C) f g = C (g.1.1 w) * RealFactorsAway a w g * f g.2 := by
  unfold tn RealFactorsAway
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Function.update_self,
    Finset.prod_congr rfl fun w' hw' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw')], mul_assoc]
theorem integral_mul_comp_mul_inv_eq_convolution {ν : Measure RealGL2} [LG RealGL2] [IsTwoSidedHaarMeasure ν] (b e : RealGL2 → ℂ) (x : RealGL2) :
    ∫ h, e h * b (x * h⁻¹) ∂ν = cv ν b e x := by
  have h1 := integral_inv_eq_self (fun y => e (y * x) * b (x * (y * x)⁻¹)) ν
  have h2 := integral_mul_right_eq_self (μ := ν) (fun h => e h * b (x * h⁻¹)) x
  unfold cv; rw [← h2, ← h1]
  congr 1; funext y; simp [mul_comm]
theorem prod (hS : SimpleTraceFormula.AdelicGroupProperties) : TensorFunctionCalculus := by
  intro F _ _ _ _ _ m _ _ a f ha hf
  have hI : ∀ {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] (ν : Measure X) [IsTwoSidedHaarMeasure ν]
      (b : X → ℂ), IsContinuousCompactSupport₈ b → Integrable b ν := fun ν _ b hb => hb.1.integrable_of_hasCompactSupport hb.2
  have htn := pureTensor_continuous_compactSupport a f ha hf
  refine ⟨htn, adj_tn a f, fun a' f' ha' hf' => convolution_pureTensor hS m a a' f f' ha ha' hf hf', fun π hc w e he => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [op_comp_mul_op π (jR w) (hc w) (hI _ e he) (hI _ _ htn)]
    congr 1; funext g
    simp only [tn_eq_of_agree_away_from_place a f w g _ (fun w' hw => inv_realPlaceInclusion_mul_apply_ne hw _ g) (inv_realPlaceInclusion_mul_snd w _ g), inv_realPlaceInclusion_mul_apply_self, tn_update, ← mul_assoc]
    rw [integral_mul_const, integral_mul_const]; rfl
  · rw [op_mul_op_comp π (jR w) (hc w) (hI _ e he) (hI _ _ htn)]
    congr 1; funext g
    simp only [tn_eq_of_agree_away_from_place a f w g _ (fun w' hw => mul_inv_realPlaceInclusion_apply_ne hw _ g) (mul_inv_realPlaceInclusion_snd w _ g), mul_inv_realPlaceInclusion_apply_self, tn_update, ← mul_assoc]
    rw [integral_mul_const, integral_mul_const, integral_mul_comp_mul_inv_eq_convolution]
  · exact (SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ (hI _ e he)).symm
  · intro w' e' hw he'
    refine Op_comm π (jR w) (jR w') (hc w) (hc w') (fun h h' => ?_) (hI _ e he) (hI _ e' he')
    refine Prod.ext (Prod.ext (funext fun x => ?_) ?_) ?_
    · by_cases h1 : x = w
      · subst h1; simp [jR, Pi.mulSingle_eq_of_ne hw.symm]
      · by_cases h2 : x = w'
        · subst h2; simp [jR, Pi.mulSingle_eq_of_ne h1]
        · simp [jR, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]
    · simp [jR]
    · simp [jR]
end QuaternionJacquetLanglands.HomomorphismConvolutionOperators
end
end
section
open scoped Classical
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (IsIsomorphicRep Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
variable {F : Type} [Field F] [NumberField F]
section gen
variable {H : Type} [Group H]
theorem symm_eq {ρ ρ' : Rp H} (e : ρ.Y ≃ₗ[ℂ] ρ'.Y) (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) (g y) :
    e.symm (ρ'.π g y) = ρ.π g (e.symm y) := by
  rw [e.symm_apply_eq, he, e.apply_symm_apply]
theorem representationIso_symm {ρ ρ' : Rp H} (h : IsIsomorphicRep ρ ρ') : IsIsomorphicRep ρ' ρ :=
  let ⟨e, he⟩ := h; ⟨e.symm, symm_eq e he⟩
theorem representationIso_trans {ρ ρ' ρ'' : Rp H} (h : IsIsomorphicRep ρ ρ') (h' : IsIsomorphicRep ρ' ρ'') : IsIsomorphicRep ρ ρ'' :=
  let ⟨e, he⟩ := h; let ⟨e', he'⟩ := h'; ⟨e.trans e', fun g y => by simp [he, he']⟩
theorem fixes_iso {ρ ρ' : Rp H} {J : Subgroup H} (h : Fixes ρ J) (e : IsIsomorphicRep ρ ρ') : Fixes ρ' J := by
  obtain ⟨y, y0, hy⟩ := h; obtain ⟨e, he⟩ := e
  exact ⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩
theorem finrank_iso {ρ ρ' : Rp H} (J : Subgroup H) (e : IsIsomorphicRep ρ ρ') :
    Module.finrank ℂ (Representation.invariants (ρ.π.comp J.subtype)) =
      Module.finrank ℂ (Representation.invariants (ρ'.π.comp J.subtype)) := by
  obtain ⟨e, he⟩ := e
  refine LinearEquiv.finrank_eq (e.ofSubmodules _ _ ?_)
  ext y
  simp only [Submodule.mem_map, Representation.mem_invariants, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩ g; simpa [he] using congrArg e (hx g)
  · intro hy; refine ⟨e.symm y, fun g => ?_, by simp⟩; simpa [symm_eq e he] using congrArg e.symm (hy g)
variable {Γ : Type} [Group Γ]
theorem has_iso {i : H →* Γ} {σ : Submodule ℂ (Γ → ℂ)} {ρ ρ' : Rp H} (h : Has i σ ρ) (e : IsIsomorphicRep ρ ρ') : Has i σ ρ' := by
  obtain ⟨k, k0, km, ke⟩ := h; obtain ⟨e, he⟩ := e
  refine ⟨k ∘ₗ e.symm.toLinearMap, fun h0 => k0 ?_, fun y => km _, fun g y => ?_⟩
  · exact LinearMap.ext fun y => by simpa using LinearMap.congr_fun h0 (e y)
  · simp [symm_eq e he, ke]
end gen
theorem sph_iso {w : Pl F} {ρ ρ' : Rp (GLv (Fin 2) w)} (h : ρ.Sph) (e : IsIsomorphicRep ρ ρ') : ρ'.Sph := fixes_iso h e
theorem iwahori_le_integralGL2 (w : Pl F) : Iw w 2 ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := Subgroup.closure_le _ |>.2 fun _ hg => hg.1
theorem fixes_iwahori_of_spherical₂ {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (h : ρ.Sph) : Fixes ρ (Iw w 2) := by
  obtain ⟨y, y0, hy⟩ := h; exact ⟨y, y0, fun k hk => hy k (iwahori_le_integralGL2 w hk)⟩
section dict
variable {H : Type} [Group H] (i : FiniteAdelicGL2 F →* H) {V : Rp (FiniteAdelicGL2 F)} {j : V.Y →ₗ[ℂ] (H → ℂ)}
def IsMinimalStableSubspace (W : Submodule ℂ (H → ℂ)) : Prop := W ≠ ⊥ ∧ (∀ g, ∀ f ∈ W, SymplecticTransfer.rt (i g) f ∈ W) ∧
  ∀ W' ≤ W, (∀ g, ∀ f ∈ W', SymplecticTransfer.rt (i g) f ∈ W') → W' = ⊥ ∨ W' = W
variable {i} (hj : Function.Injective j) (he : ∀ g y, j (V.π g y) = SymplecticTransfer.rt (i g) (j y))
include hj in
theorem comap_bot {W : Submodule ℂ V.Y} (h : W.map j = ⊥) : W = ⊥ := by
  rw [← Submodule.comap_map_eq_of_injective hj W, h, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hj]
include hj he
theorem irr_comap {W : Submodule ℂ (H → ℂ)} (hW : W ≤ LinearMap.range j) (h : IsMinimalStableSubspace i W) : IsIrreducibleSubrep V (W.comap j) := by
  obtain ⟨h0, hs, hm⟩ := h
  refine ⟨fun e => h0 ?_, fun g y hy => ?_, fun W' hW' hs' => ?_⟩
  · rw [eq_bot_iff]; intro f hf
    obtain ⟨y, rfl⟩ := hW hf
    have : y ∈ W.comap j := hf
    rw [e] at this; simp [(Submodule.mem_bot ℂ).1 this]
  · show j (V.π g y) ∈ W; rw [he]; exact hs g _ hy
  · have hs'' : ∀ g, ∀ f ∈ W'.map j, SymplecticTransfer.rt (i g) f ∈ W'.map j := by
      rintro g f ⟨y, hy, rfl⟩; exact ⟨V.π g y, hs' g y hy, he g y⟩
    rcases hm _ (Submodule.map_le_iff_le_comap.2 hW') hs'' with e | e
    · left; exact comap_bot hj e
    · right; rw [← e, Submodule.comap_map_eq_of_injective hj]
theorem irr_map {W : Submodule ℂ V.Y} (h : IsIrreducibleSubrep V W) : IsMinimalStableSubspace i (W.map j) := by
  obtain ⟨h0, hs, hm⟩ := h
  refine ⟨fun e => h0 (comap_bot hj e), ?_, fun W'' hW'' hs'' => ?_⟩
  · rintro g f ⟨y, hy, rfl⟩; exact ⟨V.π g y, hs g y hy, he g y⟩
  · have hle : W''.comap j ≤ W := by
      intro y hy; obtain ⟨x, hx, e⟩ := hW'' hy; exact hj e ▸ hx
    have hst : StV V (W''.comap j) := fun g y hy => by
      show j (V.π g y) ∈ W''; rw [he]; exact hs'' g _ hy
    have hr : W'' ≤ LinearMap.range j := hW''.trans (LinearMap.map_le_range)
    have e0 : (W''.comap j).map j = W'' := by
      rw [Submodule.map_comap_eq, inf_eq_right.2 hr]
    rcases hm _ hle hst with e | e
    · left; rw [← e0, e, Submodule.map_bot]
    · right; rw [← e0, e]
theorem good_and_has_map_of_localComponent {W : Submodule ℂ V.Y} {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} {ι : GLv (Fin 2) w →* H}
    (hι : ∀ g, ι g = i (localToFiniteAdelicGL2 w g)) (h : IsLocalComponentOfSubrep V W w ρ) : ρ.Good ∧ Has ι (W.map j) ρ := by
  obtain ⟨g, k, k0, km, ke⟩ := h
  refine ⟨g, j ∘ₗ k, fun e => k0 ?_, fun y => ⟨k y, km y, rfl⟩, fun g y => ?_⟩
  · ext y; exact hj ((LinearMap.congr_fun e y).trans (by simp))
  · simp [ke, he, hι]
theorem localComponent_comap_of_has {σ : Submodule ℂ (H → ℂ)} (hσ : σ ≤ LinearMap.range j) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)}
    {ι : GLv (Fin 2) w →* H} (hι : ∀ g, ι g = i (localToFiniteAdelicGL2 w g)) (hg : ρ.Good) (h : Has ι σ ρ) : IsLocalComponentOfSubrep V (σ.comap j) w ρ := by
  obtain ⟨k, k0, km, ke⟩ := h
  let E := LinearEquiv.ofInjective j hj
  let k' : ρ.Y →ₗ[ℂ] V.Y := E.symm.toLinearMap ∘ₗ k.codRestrict (LinearMap.range j) (fun y => hσ (km y))
  have key : ∀ y, j (k' y) = k y := fun y => by
    have := congrArg Subtype.val (E.apply_symm_apply ⟨k y, hσ (km y)⟩)
    simpa [k', E] using this
  refine ⟨hg, k', fun e => k0 ?_, fun y => ?_, fun g y => hj ?_⟩
  · ext y; rw [← key, e]; simp
  · show j (k' y) ∈ σ; rw [key]; exact km y
  · rw [key, he, key, ke, hι]
end dict
theorem localComponent_iff_top {τ : Rp (FiniteAdelicGL2 F)} {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} : IsLocalComponentOfRep τ w ρ ↔ IsLocalComponentOfSubrep τ ⊤ w ρ :=
  ⟨fun ⟨g, k, k0, ke⟩ => ⟨g, k, k0, fun _ => trivial, ke⟩, fun ⟨g, k, k0, _, ke⟩ => ⟨g, k, k0, ke⟩⟩
end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (LG opR)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (IsIsomorphicRep Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
variable {F : Type} [Field F] [NumberField F]
def TraceIdentityClause (V₁ V₂ : Rp (FiniteAdelicGL2 F)) (ε : ℂ) : Prop :=
  ∀ (mf : Measure (FiniteAdelicGL2 F)) (u v : Pl F) (K : ∀ w : Pl F, Subgroup (GLv (Fin 2) w)) (μ : Measure (GLv (Fin 2) v)),
      mf.IsHaarMeasure → μ.IsHaarMeasure → μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1 → u ≠ v → Lev K → K u = Iw u 2 →
      K v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → ∃ p, IsSphericalTestFunction v p ∧ IwahoriTraceIdentity V₁ V₂ ε mf u v K μ p ∧
        ∀ (ρ : Rp (GLv (Fin 2) v)) α, ρ.Good → AutomorphicRepresentationsGL.HeckeM ρ α → ‖α 0 * α 1‖ = 1 → (∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v) → opR μ ρ p ≠ 0
theorem fix_open {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hg : ρ.Good) :
    ∃ J : Subgroup (GLv (Fin 2) w), IsOpen (J : Set (GLv (Fin 2) w)) ∧ J ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ∧ Fixes ρ J := by
  have := hg.2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
  let S : Subgroup (GLv (Fin 2) w) :=
    { carrier := {h | ρ.π h y = y}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_mul, Module.End.mul_apply, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        have : ρ.π a⁻¹ (ρ.π a y) = y := by rw [← Module.End.mul_apply, ← map_mul]; simp
        rwa [ha] at this }
  exact ⟨S ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), (hg.1 y).inter SymplecticTransfer.integralGLSubgroup_open, inf_le_right, y, y0, fun k hk => hk.1⟩
theorem exists_lev (hI : SimpleTraceFormula.IwahoriBruhatDecomposition) {u v : Pl F} (huv : u ≠ v) (ρ : ∀ w, Rp (GLv (Fin 2) w))
    (hg : ∀ w ≠ u, (ρ w).Good) (hs : ∀ᶠ w in cofinite, (ρ w).Sph) (hv : (ρ v).Sph) :
    ∃ K : ∀ w : Pl F, Subgroup (GLv (Fin 2) w), Lev K ∧ K u = Iw u 2 ∧ K v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧
      ∀ w ≠ u, Fixes (ρ w) (K w) := by
  have h : ∀ w : Pl F, ∃ J : Subgroup (GLv (Fin 2) w), IsOpen (J : Set (GLv (Fin 2) w)) ∧ J ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ∧
      (w = u → J = Iw w 2) ∧ (w ≠ u → Fixes (ρ w) J) ∧ (w ≠ u → (ρ w).Sph → J = SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) := fun w => by
    by_cases hw : w = u
    · exact ⟨Iw w 2, (hI F w 2 (SymplecticTransfer.unif w) (SymplecticTransfer.norm_unif w)).1, iwahori_le_integralGL2 w, fun _ => rfl, fun h => absurd hw h,
        fun h => absurd hw h⟩
    by_cases h1 : (ρ w).Sph
    · exact ⟨SymplecticTransfer.IntegralGLSubgroup w (Fin 2), SymplecticTransfer.integralGLSubgroup_open, le_rfl, fun h => absurd h hw, fun _ => h1, fun _ _ => rfl⟩
    · obtain ⟨J, a, b, c⟩ := fix_open (hg w hw)
      exact ⟨J, a, b, fun h => absurd h hw, fun _ => c, fun _ h => absurd h h1⟩
  choose K h1 h2 h3 h4 h5 using h
  refine ⟨K, ⟨fun w => ⟨h1 w, h2 w⟩, ?_⟩, h3 u rfl, h5 v huv.symm hv, fun w hw => h4 w hw⟩
  filter_upwards [hs, eventually_cofinite_ne u] with w a b using h5 w b a
theorem exists_isHaarMeasure_finiteAdelic (hS : SimpleTraceFormula.AdelicGroupProperties) : ∃ mf : Measure (FiniteAdelicGL2 F), mf.IsHaarMeasure := by
  have := (hS F 2).lgF
  exact ⟨Measure.haar, inferInstance⟩
theorem exists_mu (hS : SimpleTraceFormula.AdelicGroupProperties) (v : Pl F) :
    ∃ μ : Measure (GLv (Fin 2) v), μ.IsHaarMeasure ∧ μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1 := by
  have := (hS F 2).hasCompactOpenSubgroupBasis_local v
  let K0 : TopologicalSpace.PositiveCompacts (GLv (Fin 2) v) :=
    ⟨⟨SymplecticTransfer.IntegralGLSubgroup v (Fin 2), SymplecticTransfer.integralGLSubgroup_compact⟩, by
      simp only [TopologicalSpace.Compacts.coe_mk]
      rw [SymplecticTransfer.integralGLSubgroup_open.interior_eq]; exact ⟨1, one_mem _⟩⟩
  exact ⟨Measure.haarMeasure K0, inferInstance, Measure.haarMeasure_self⟩
theorem step (hK : KeyProposition) (hI : SimpleTraceFormula.IwahoriBruhatDecomposition) (hS : SimpleTraceFormula.AdelicGroupProperties) {V₁ V₂ : Rp (FiniteAdelicGL2 F)} {ε : ℂ} (hε : ‖ε‖ = 1)
    (n1 : Nice V₁) (n2 : Nice V₂) (hT : TraceIdentityClause V₁ V₂ ε) {u v : Pl F} (huv : u ≠ v) (ρ : ∀ w, Rp (GLv (Fin 2) w))
    (hρ : ∀ w ≠ u, (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π) (hs : ∀ᶠ w in cofinite, (ρ w).Sph) (hv : (ρ v).Sph)
    {α : Fin 2 → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM (ρ v) α) (ha : ‖α 0 * α 1‖ = 1) (hb : ∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v) :
    ∃ n, Cnt V₁ u ρ n ∧ Cnt V₂ u ρ n := by
  obtain ⟨K, hL, hu, hKv, hf⟩ := exists_lev hI huv ρ (fun w h => (hρ w h).1) hs hv
  obtain ⟨mf, hmf⟩ := exists_isHaarMeasure_finiteAdelic (F := F) hS
  obtain ⟨μ, hμ, h1⟩ := exists_mu hS v
  obtain ⟨p, hp, hid, hop⟩ := hT mf u v K μ hmf hμ h1 huv hL hu hKv
  obtain ⟨n₁, n₂, c₁, c₂, e⟩ := hK F V₁ V₂ ε mf u v K μ p ρ n1 n2 hmf hμ h1 huv hL hu hKv hp
    (fun w h => ⟨(hρ w h).1, (hρ w h).2, hf w h⟩) (hop _ α (hρ v huv.symm).1 hα ha hb) hid
  have : n₁ = n₂ := by
    have := congrArg norm e
    rw [norm_mul, hε, one_mul, Complex.norm_natCast, Complex.norm_natCast] at this
    exact_mod_cast this
  exact ⟨n₁, c₁, this ▸ c₂⟩
theorem cnt_pos {V : Rp (FiniteAdelicGL2 F)} {u : Pl F} {ρ : ∀ w, Rp (GLv (Fin 2) w)} {n : ℕ} (c : Cnt V u ρ n)
    {W : Submodule ℂ V.Y} {b : Rp (GLv (Fin 2) u)} (hW : IsIrreducibleSubrep V W) (hl : ∀ w ≠ u, IsLocalComponentOfSubrep V W w (ρ w))
    (hb : IsLocalComponentOfSubrep V W u b) (hf : Fixes b (Iw u 2)) : 0 < n := by
  obtain ⟨I, _, τ, a, ind, h1, h2, h3, rfl⟩ := c
  have : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have := h2 W b hW hl hb hf
    rw [iSup_of_empty, le_bot_iff] at this
    exact hW.1 this
  obtain ⟨i⟩ := this
  exact Finset.sum_pos (fun i _ => h3 i) ⟨i, Finset.mem_univ i⟩
theorem cnt_get {V : Rp (FiniteAdelicGL2 F)} {u : Pl F} {ρ : ∀ w, Rp (GLv (Fin 2) w)} {n : ℕ} (c : Cnt V u ρ n) (h : 0 < n) :
    ∃ W, IsIrreducibleSubrep V W ∧ ∀ w ≠ u, IsLocalComponentOfSubrep V W w (ρ w) := by
  obtain ⟨I, _, τ, a, ind, h1, h2, h3, rfl⟩ := c
  have : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    simp at h
  obtain ⟨i⟩ := this
  exact ⟨τ i, (h1 i).1, (h1 i).2.1⟩
end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
section
open scoped Classical
open Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
variable {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F)

def eQ : AddCircle (1 : ℚ) →+ Additive Circle :=
  QuotientAddGroup.lift _ ({ toFun := fun q : ℚ => Additive.ofMul (Circle.exp (2 * Real.pi * q))
                             map_zero' := by simp
                             map_add' := fun a b => by
                               rw [← ofMul_mul, ← Circle.exp_add]; push_cast; ring_nf } : ℚ →+ Additive Circle)
    (by
      intro x hx
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      rw [AddMonoidHom.mem_ker]
      show Additive.ofMul (Circle.exp _) = 0
      rw [Circle.exp_eq_one.2 ⟨n, by rw [zsmul_one, Rat.cast_intCast]; ring⟩]; rfl)

theorem eQ_ne {q : ℚ} (h : (q : AddCircle (1 : ℚ)) ≠ 0) : eQ (q : AddCircle (1 : ℚ)) ≠ 0 := by
  intro e
  apply h
  change Additive.ofMul (Circle.exp (2 * Real.pi * q)) = 0 at e
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 e
  have : (q : ℝ) = n := by
    have := Real.pi_pos
    field_simp at hn; linarith
  have hq : q = n := by exact_mod_cast this
  rw [hq, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

def LocalIntegersAddSubgroup : AddSubgroup (AdelicSymplecticBasics.Fv F v) := (v.adicCompletionIntegers F).toSubring.toAddSubgroup

theorem mem_localIntegers_iff (x : AdelicSymplecticBasics.Fv F v) : x ∈ LocalIntegersAddSubgroup v ↔ ‖x‖ ≤ 1 := SymplecticTransfer.mem_int_iff x

def addCharModIntegers (c : CharacterModule (AdelicSymplecticBasics.Fv F v ⧸ LocalIntegersAddSubgroup v)) : AddChar (AdelicSymplecticBasics.Fv F v) Circle where
  toFun x := Additive.toMul (eQ (c (QuotientAddGroup.mk x)))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [QuotientAddGroup.mk_add]

theorem addCharModIntegers_apply (c : CharacterModule (AdelicSymplecticBasics.Fv F v ⧸ LocalIntegersAddSubgroup v)) (x) :
    addCharModIntegers v c x = Additive.toMul (eQ (c (QuotientAddGroup.mk x))) := rfl

theorem exists_psi : ∃ ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle, Continuous ψ ∧ ψ ≠ 1 := by
  set x0 : AdelicSymplecticBasics.Fv F v := ((SymplecticTransfer.unif v)⁻¹ : (AdelicSymplecticBasics.Fv F v)ˣ).val
  have hx0 : x0 ∉ LocalIntegersAddSubgroup v := by
    rw [mem_localIntegers_iff, not_le]
    have : ‖x0‖ = SymplecticTransfer.qv v := by
      simp only [x0, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, inv_inv]
    rw [this]; exact SymplecticTransfer.one_lt_residueCard₇ v
  have hne : (QuotientAddGroup.mk x0 : AdelicSymplecticBasics.Fv F v ⧸ LocalIntegersAddSubgroup v) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  have triv : ∀ z ∈ LocalIntegersAddSubgroup v, addCharModIntegers v c z = 1 := fun z hz => by
    rw [addCharModIntegers_apply, (QuotientAddGroup.eq_zero_iff z).2 hz, map_zero, map_zero]; rfl
  refine ⟨addCharModIntegers v c, continuous_iff_continuousAt.2 fun x => ?_, fun e => ?_⟩
  · refine (continuousAt_const (y := addCharModIntegers v c x)).congr ?_
    have hn : {y : AdelicSymplecticBasics.Fv F v | ‖y - x‖ ≤ 1} ∈ 𝓝 x :=
      ((SymplecticTransfer.isOpen_int v).preimage (continuous_sub_right x)).mem_nhds (by simp)
    filter_upwards [hn] with y hy
    have e1 : y = x + (y - x) := by ring
    rw [e1, AddChar.map_add_eq_mul, triv (y - x) ((mem_localIntegers_iff v _).2 hy), mul_one]
  · obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c (QuotientAddGroup.mk x0))
    have h1 : addCharModIntegers v c x0 = 1 := by rw [e]; rfl
    rw [addCharModIntegers_apply, ← hq] at h1
    have h2 : (q : AddCircle (1 : ℚ)) ≠ 0 := by
      change ((q : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0
      rw [hq]; exact hc
    exact eQ_ne h2 h1

end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (cv adj)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S1
theorem compactSupport_abelTransform (hS : RealGL2BasicProperties) {f : RealGL2 → ℂ} {m k : ℤ} (h : HasWeightType₂ m k f) : IsContinuousCompactSupport₈ fun x : ℝ × ℝ => AbelTransform₂ f x.1 x.2 :=
  (hS.2.2.2.2.2.2.2.2.1 f m k h).2
theorem slice_cc {A : ℝ × ℝ → ℂ} (hA : IsContinuousCompactSupport₈ A) (s : ℝ) : IsContinuousCompactSupport₈ fun r => A (s, r) := by
  obtain ⟨R, -, hR⟩ := exists_abs_fst_snd_le_of_hasCompactSupport hA.2
  refine ⟨hA.1.comp (Continuous.prodMk continuous_const continuous_id), HasCompactSupport.intro
    (isCompact_closedBall (0 : ℝ) R) fun r hr => ?_⟩
  by_contra h
  exact hr (mem_closedBall_zero_iff.2 (by rw [Real.norm_eq_abs]; exact (hR _ h).2))
theorem mass_cc (hS : RealGL2BasicProperties) {f : Bool → RealGL2 → ℂ} (hf : IsPair f) : IsContinuousCompactSupport₈ fun s => mass (f false) s := by
  obtain ⟨G, hG, hf⟩ := hf
  have A := compactSupport_abelTransform hS (hS.2.2.2.1 G hG false)
  rw [hf false]
  exact cc_int (H := fun s r => (Real.cosh r : ℂ) * AbelTransform₂ (fG G false) s r)
    ((Complex.continuous_ofReal.comp (Real.continuous_cosh.comp continuous_snd)).mul A.1) A.2.mul_left
theorem mt_continuous_compactSupport (hS : RealGL2BasicProperties) (κ : ℝ) {f : Bool → RealGL2 → ℂ} (hf : IsPair f) : IsContinuousCompactSupport₈ (QuaternionJacquetLanglands.mt κ f) :=
  ⟨continuous_const.mul (mass_cc hS hf).1, (mass_cc hS hf).2.mul_left⟩
theorem phi_int {A A' : ℝ × ℝ → ℂ} (hA : IsContinuousCompactSupport₈ A) (hA' : IsContinuousCompactSupport₈ A') (s : ℝ) :
    Integrable (Function.uncurry fun r s' => (Real.cosh r : ℂ) * ∫ r', A (s', r') * A' (s - s', r - r'))
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  obtain ⟨R, -, hR⟩ := exists_abs_fst_snd_le_of_hasCompactSupport hA.2
  obtain ⟨R', -, hR'⟩ := exists_abs_fst_snd_le_of_hasCompactSupport hA'.2
  have c := cc_int (H := fun (p : ℝ × ℝ) (r' : ℝ) => (Real.cosh p.1 : ℂ) * (A (p.2, r') * A' (s - p.2, p.1 - r')))
    ((Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_fst.comp continuous_fst))).mul
      ((hA.1.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
        (hA'.1.comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_fst.comp continuous_fst).sub continuous_snd)))))
    (HasCompactSupport.intro (isCompact_closedBall (0 : (ℝ × ℝ) × ℝ) (R + R')) fun q hq => by
      by_contra hne
      have h1 : A (q.1.2, q.2) ≠ 0 := fun h => hne (by simp [Function.uncurry, h])
      have h2 : A' (s - q.1.2, q.1.1 - q.2) ≠ 0 := fun h => hne (by simp [Function.uncurry, h])
      obtain ⟨a1, a2⟩ := hR _ h1
      obtain ⟨-, b2⟩ := hR' _ h2
      apply hq
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have := hR' _ h2
      exact max_le (max_le (ab3 b2 a2) (by linarith [abs_nonneg (q.1.1 - q.2)]))
        (by linarith [abs_nonneg (q.1.1 - q.2)]))
  have e : (Function.uncurry fun r s' => (Real.cosh r : ℂ) * ∫ r', A (s', r') * A' (s - s', r - r')) =
      fun p => ∫ r', (Real.cosh p.1 : ℂ) * (A (p.2, r') * A' (s - p.2, p.1 - r')) :=
    funext fun p => (integral_const_mul _ _).symm
  rw [e]
  exact c.1.integrable_of_hasCompactSupport c.2
theorem mass_convolution (hS : RealGL2BasicProperties) (hE : AbelTransformEquality) (hM : AbelMultiplicativity) (μ : Measure RealGL2) (hμ : μ.IsHaarMeasure) (κ : ℝ) (hP : Pol μ κ)
    {G G' : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (hG' : IsContinuousCompactSupport₈ G') (s : ℝ) :
    mass (cv μ (fG G false) (fG G' false)) s =
      κ / (2 * Real.pi) * ∫ s', mass (fG G false) s' * mass (fG G' false) (s - s') := by
  have M := (hM μ hμ κ hP false (fG G false) (fG G' false) (hS.2.2.2.1 G hG false) (hS.2.2.2.1 G' hG' false)).2.1
  have A := compactSupport_abelTransform hS (hS.2.2.2.1 G hG false)
  have A' := compactSupport_abelTransform hS (hS.2.2.2.1 G' hG' false)
  have key : ∫ r, (Real.cosh r : ℂ) * ∫ s', ∫ r', AbelTransform₂ (fG G false) s' r' * AbelTransform₂ (fG G' false) (s - s') (r - r') =
      ∫ s', mass (fG G false) s' * mass (fG G' false) (s - s') := by
    rw [show (fun r => (Real.cosh r : ℂ) * ∫ s', ∫ r', AbelTransform₂ (fG G false) s' r' * AbelTransform₂ (fG G' false) (s - s') (r - r')) =
      fun r => ∫ s', (Real.cosh r : ℂ) * ∫ r', AbelTransform₂ (fG G false) s' r' * AbelTransform₂ (fG G' false) (s - s') (r - r') from
      funext fun r => (integral_const_mul _ _).symm]
    rw [integral_integral_swap (phi_int (A := fun x => AbelTransform₂ (fG G false) x.1 x.2) (A' := fun x => AbelTransform₂ (fG G' false) x.1 x.2) A A' s)]
    congr 1
    funext s'
    exact cosh_conv (slice_cc A s') (slice_cc A' (s - s')) fun r => (hE G' hG').2.1 (s - s') r
  simp only [mass] at key ⊢
  simp_rw [M]
  rw [← key, ← integral_const_mul]
  congr 1
  funext r
  ring
theorem mt_convolution (hS : RealGL2BasicProperties) (hE : AbelTransformEquality) (hM : AbelMultiplicativity) (μ : Measure RealGL2) (hμ : μ.IsHaarMeasure) (κ : ℝ) (hP : Pol μ κ)
    {f f' : Bool → RealGL2 → ℂ} (hf : IsPair f) (hf' : IsPair f') (s : ℝ) :
    QuaternionJacquetLanglands.mt κ (fun b => cv μ (f b) (f' b)) s = ∫ s', QuaternionJacquetLanglands.mt κ f s' * QuaternionJacquetLanglands.mt κ f' (s - s') := by
  obtain ⟨G, hG, hf⟩ := hf
  obtain ⟨G', hG', hf'⟩ := hf'
  simp only [QuaternionJacquetLanglands.mt]
  rw [hf false, hf' false, mass_convolution hS hE hM μ hμ κ hP hG hG' s, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext s'
  ring
theorem mass_shift (f : RealGL2 → ℂ) (s₀ s : ℝ) : mass (fun g => f (dg s₀ 0 * g)) s = mass f (s₀ + s) := by
  simp only [mass, AbelTransform₂, ← mul_assoc, AbelTransform.diagonal_dg_mul, zero_add]
end QuaternionJacquetLanglands.S1
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (cv adj)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S1
theorem abelTransform_Ga_eq_conj (G : ℝ × ℝ → ℂ) (s r : ℝ) : AbelTransform₂ (fG (A1.ConjReflectFirstVariable G) false) s r = conj (AbelTransform₂ (fG G false) (-s) r) := by
  simp only [AbelTransform₂]
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  congr 1
  funext x
  have d : ∀ s, dg s r * nx x = dg s 0 * (dg 0 r * nx x) := fun s => by rw [← mul_assoc, AbelTransform.diagonal_dg_mul]; simp
  have h1 : 0 < (dg 0 r * nx x).val.det := by rw [A1.det_mul', A1.det_diagonalExp, A1.det_upperUnipotent]; simp
  have hl : ls (dg 0 r * nx x) = 0 := by rw [ls, A1.det_mul', A1.det_diagonalExp, A1.det_upperUnipotent]; simp
  have p : ∀ s, 0 < (dg s 0 * (dg 0 r * nx x)).val.det := fun s => by rw [A1.det_scalarExp_mul]; positivity
  rw [d s, d (-s), A1.profilePair_apply_of_det_pos (p s), A1.profilePair_apply_of_det_pos (p (-s)), A1.logDet_scalarExp_mul _ h1, A1.logDet_scalarExp_mul _ h1, A1.radialCoord_scalarExp_mul, A1.radialCoord_scalarExp_mul, hl]
  simp [A1.ConjReflectFirstVariable]
theorem eps_ex (hS : RealGL2BasicProperties) (hE : AbelTransformEquality) (hJ : AbelInjectivity) (hU : AbelSurjectivity) :
    ∃ ε, SmP ε ∧ (∀ b, adj (ε b) = ε b) ∧ ∫ s, mass (ε false) s ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb2 : b.rOut = 2 := rfl
  let β : ℝ → ℝ := fun s => b s
  let g : ℝ → ℝ := fun r => b (r - 3) + b (r + 3)
  have hβs : ContDiff ℝ (⊤ : ℕ∞) β := b.contDiff
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
    (b.contDiff.comp (contDiff_id.sub contDiff_const)).add (b.contDiff.comp (contDiff_id.add contDiff_const))
  have hgc : HasCompactSupport g :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight 3)).add
      (b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight 3))
  have hge : ∀ r, g (-r) = g r := fun r => by
    simp only [g]
    rw [show -r - 3 = -(r + 3) by ring, show -r + 3 = -(r - 3) by ring, b.neg, b.neg, add_comm]
  have hgv : ∀ r, |r| < 1 → g r = 0 := fun r hr => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hr
    have e1 : b (r - 3) = 0 := b.zero_of_le_dist (by
      rw [hb2, Real.dist_eq, sub_zero]; exact le_abs.2 (Or.inr (by linarith)))
    have e2 : b (r + 3) = 0 := b.zero_of_le_dist (by
      rw [hb2, Real.dist_eq, sub_zero]; exact le_abs.2 (Or.inl (by linarith)))
    simp [g, e1, e2]
  obtain ⟨f, ⟨G, hGs, hGc, hfG⟩, hAb⟩ := hU β g 1 hβs b.hasCompactSupport hgs hgc hge one_pos hgv
  have hG : IsContinuousCompactSupport₈ G := ⟨hGs.continuous, hGc⟩
  refine ⟨f, ⟨G, hGs, hGc, hfG⟩, fun bb => ?_, ?_⟩
  · have Ta := hS.2.2.2.1 G hG
    have Tb := hS.2.2.2.1 _ (A1.cc_Ga hG)
    have ab0 : AbelTransform₂ (fG (A1.ConjReflectFirstVariable G) false) = AbelTransform₂ (fG G false) := funext fun s => funext fun r => by
      rw [abelTransform_Ga_eq_conj, ← hfG false, hAb, hAb]
      simp only [β, b.neg]
      simp
    have e : ∀ G, IsContinuousCompactSupport₈ G → AbelTransform₂ (fG G true) = AbelTransform₂ (fG G false) := fun G hG =>
      funext fun s => funext fun r => (hE G hG).1 s r
    have ab1 : AbelTransform₂ (fG (A1.ConjReflectFirstVariable G) true) = AbelTransform₂ (fG G true) := by
      rw [e _ (A1.cc_Ga hG), ab0, e G hG]
    rw [hfG bb, A1.adj_profilePair]
    cases bb
    · exact hJ.1 false _ _ (Tb false) (Ta false) ab0
    · exact hJ.1 true _ _ (Tb true) (Ta true) ab1
  · set I := ∫ r, Real.cosh r * g r
    have ms : ∀ s, mass (f false) s = ((β s * I : ℝ) : ℂ) := fun s => by
      simp only [mass, hAb]
      have : ∀ r, (Real.cosh r : ℂ) * ((β s : ℂ) * (g r : ℂ)) = ((β s * (Real.cosh r * g r) : ℝ) : ℂ) := fun r => by
        push_cast; ring
      simp_rw [this]
      rw [integral_complex_ofReal, integral_const_mul]
    have hI : 0 < I := by
      have c : Continuous fun r => Real.cosh r * g r := Real.continuous_cosh.mul hgs.continuous
      refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero hgc.mul_left
        (fun r => mul_nonneg (Real.cosh_pos r).le (add_nonneg b.nonneg b.nonneg)) (x := 3) ?_
      have h0 : b (3 - 3) = 1 := b.one_of_mem_closedBall (by rw [sub_self, Metric.mem_closedBall, dist_self]; exact b.rIn_pos.le)
      have := b.nonneg (x := 3 + 3)
      simp only [g, h0]
      exact mul_ne_zero (Real.cosh_pos 3).ne' (by linarith)
    simp_rw [ms]
    rw [integral_complex_ofReal, integral_mul_const]
    exact_mod_cast mul_ne_zero (b.integral_pos (μ := volume)).ne' hI.ne'
theorem massConvolution_of_abelTransform (hS : RealGL2BasicProperties) (hE : AbelTransformEquality) (hJ : AbelInjectivity) (hU : AbelSurjectivity) (hM : AbelMultiplicativity) : MassConvolution :=
  fun μ hμ κ hP f f' hf hf' => ⟨mt_continuous_compactSupport hS κ hf, fun s => mt_convolution hS hE hM μ hμ κ hP hf hf' s,
    fun s₀ s => by simp only [QuaternionJacquetLanglands.mt]; rw [mass_shift], eps_ex hS hE hJ hU⟩
end QuaternionJacquetLanglands.S1
end
end
