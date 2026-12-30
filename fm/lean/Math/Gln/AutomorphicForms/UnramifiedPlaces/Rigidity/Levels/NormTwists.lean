import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.EulerProduct
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.InverseTranspose

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump muAt)
open GeneralLinearForms.Arcs.LocalHaarMeasure (det_ne)
open GeneralLinearForms.Proofs₂.DeterminantNormTwist₂
open Grand.Jacquet (RealMat square)

namespace Twist
variable {n r : ℕ} {u v w : Pl ℚ}

theorem norm_det_eq_one_of_mem_maximalCompact₇ {x : AdicGeneralLinear v r} (h : x ∈ KO v r) : ‖x.val.det‖ = 1 := Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ (adelic_analysis_basis_statement ℚ) v x h

theorem absPow_eq_exp_log (s : ℂ) (x : AdicGeneralLinear v r) : absPow₂ s x = cexp (s * Real.log ‖x.val.det‖) := by
  have h : 0 < ‖x.val.det‖ := norm_pos_iff.2 (det_ne x)
  rw [absPow₂, cpow_def_of_ne_zero (ofReal_ne_zero.2 h.ne'), ← ofReal_log h.le, mul_comm]

theorem isLocallyConstant_absPow₂ (s : ℂ) : IsLocallyConstant (absPow₂ s : AdicGeneralLinear v r → ℂ) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ (RamanujanBound.Statement.maximalCompact r v : Set (AdicGeneralLinear v r)) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (RamanujanBound.Cusp.Bounded.isOpen_maximalCompact.mem_nhds (by simp))
  filter_upwards [this] with y hy
  rw [← mul_inv_cancel_left x y, absPow₂, absPow₂, Units.val_mul, det_mul, norm_mul, norm_det_eq_one_of_mem_maximalCompact₇ hy, mul_one]

def lg (x : RealMat r r ℚ) : ℝ := (mixedEmbedding.norm (square x).det).log

theorem logNormDet_eq_add_sum (h : G ℚ r) {T : Finset (Pl ℚ)} (hT : ∀ v ∉ T, gv v h ∈ KO v r) : lnd h = lg (rm h) + ∑ v ∈ T, Real.log ‖(gv v h).val.det‖ := by
  have e (v) : pv v (GeneralLinearGroup.det h).val = (gv v h).val.det := RingHom.map_det ..
  have e' : pinf (GeneralLinearGroup.det h).val = (square (rm h)).det := RingHom.map_det ..
  have ne : mixedEmbedding.norm (pinf (GeneralLinearGroup.det h).val) ≠ 0 := (((GeneralLinearGroup.det h).isUnit.map pinf).map mixedEmbedding.norm).ne_zero
  have nv (v) : ‖(gv v h).val.det‖ ≠ 0 := norm_ne_zero_iff.2 (det_ne _)
  rw [lnd, ln]
  simp only [e]
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun c => hv (norm_det_eq_one_of_mem_maximalCompact₇ (hT v c)),
    Real.log_mul ne (Finset.prod_ne_zero_iff.2 fun v _ => nv v), Real.log_prod fun v _ => nv v, e', lg]

theorem bump_tw {B : BumpFunctionData r} (h : Bump B) (s : ℂ) : Bump fun x => B x * cexp (s * lg x) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, h.2.1.mul_right, fun x hx => h.2.2 x (tsupport_mul_subset_left hx)⟩
  by_cases m : x ∈ tsupport B
  · exact h.1.contDiffAt.mul (contDiffAt_const.mul (ofRealCLM.contDiff.comp_contDiffAt x ((Grand.Jacquet.contDiffAt_logNorm
      ((isUnit_iff_isUnit_det _).1 (h.2.2 x m))).comp x Grand.Jacquet.contDiff_square.contDiffAt))).cexp
  · exact contDiffAt_const.congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun y hy => mul_eq_zero_of_left hy _)

def cut (K : Cut r) (s : ℂ) : Cut r :=
  ⟨_, bump_tw K.bump s, fun v x => K.κ v x * absPow₂ s x, fun v => ⟨(K.step v).1.mul (isLocallyConstant_absPow₂ s), (K.step v).2.mul_right⟩⟩

theorem kv_mul_qs_eq_kv_mul_apow {c : ℕ → ℂ} {i : ℕ} (A : KvApi r v c i) (s : ℂ) (x : AdicGeneralLinear v r) : kv v (fun l => c l * qs v s) i x = kv v c i x * absPow₂ s x := by
  simp only [mul_comm (c _)]
  rw [A.scale, mul_comm]
  by_cases h : kv v c i x = 0
  · rw [h, zero_mul, zero_mul]
  · have : 0 ≤ ordDet x := Arcs.MatrixEulerProduct.ord_nonneg (det_ne x) (Arcs.LocalHaarMeasure.norm_det_le _ (A.supp x h))
    rw [← zpow_natCast, Int.toNat_of_nonneg this]
    exact congrArg _ (Arcs.MatrixEulerProduct.cpow_ord (det_ne x)).symm

theorem ker_tw (hkv : GodementJacquetKernelStatement) (hr : 1 ≤ r) (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) (s : ℂ) (h : G ℚ r) :
    ker S K (fun i v => c i v * qs v s) h = ker S (cut K (-s)) c h * cexp (s * lnd h) := by
  obtain ⟨T, hS, hT⟩ : ∃ T : Finset (Pl ℚ), S ⊆ T ∧ ∀ v ∉ T, gv v h ∈ KO v r :=
    ⟨S ∪ (eventually_cofinite.1 ((adelicAnalysis_aux_three_holds ℚ r).ae h)).toFinset, Finset.subset_union_left, fun v hv => by_contra fun c => hv (by simp [c])⟩
  have fin (K : Cut r) (c : Coef) : ker S K c h = K.B (rm h) * ∏ v ∈ T, if v ∈ S then K.κ v (gv v h) else kv v (c · v) (r + 1) (gv v h) := by
    rw [ker, finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun e => hv ?_]
    exact (ite_eq_right fun m => e (hS m)).trans ((hkv r hr v _ _).inv _ (hT v e)).1
  have one (x : ℝ) : cexp (-s * x) * cexp (s * x) = 1 := by rw [← Complex.exp_add]; simp
  rw [fin, fin, logNormDet_eq_add_sum h hT, ofReal_add, mul_add, Complex.exp_add, ofReal_sum, Finset.mul_sum, Complex.exp_sum, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun v _ => ?_)
  · show _ = K.B (rm h) * cexp (-s * lg (rm h)) * _
    rw [mul_assoc, one, mul_one]
  · split_ifs
    · show _ = K.κ v (gv v h) * absPow₂ (-s) (gv v h) * _
      rw [absPow_eq_exp_log, mul_assoc, one, mul_one]
    · rw [← absPow_eq_exp_log]; exact kv_mul_qs_eq_kv_mul_apow (hkv r hr v _ _) s _

theorem comm (h : w ≠ u) (g : G ℚ n) (y : AdicGeneralLinear w n) (x : AdicGeneralLinear u n) : g * finitePlaceEmbedding w y * finitePlaceEmbedding u x = g * finitePlaceEmbedding u x * finitePlaceEmbedding w y := by
  have C := adelicAnalysis_aux_three_holds ℚ n
  refine C.ext _ _ (by simp only [map_mul, (C.jF _ _).1]) fun v => ?_
  by_cases e : v = u
  · subst e; simp only [map_mul, (C.jF w y).2.2 _ h.symm, mul_one]
  · simp only [map_mul, (C.jF u x).2.2 _ e, mul_one]

def Keeps (w : Pl ℚ) (φ φ' : Fn n) : Prop :=
  (∀ y c, (∀ g, φ (g * finitePlaceEmbedding w y) = c * φ g) → ∀ g, φ' (g * finitePlaceEmbedding w y) = c * φ' g) ∧ ∀ a, Sat w φ a → Sat w φ' a
def Deep (u : Pl ℚ) (φ : Fn n) : Prop := ∀ᶠ m in atTop, IsFixedByLocalSet u (princ u n m) φ

theorem deep {φ : Fn n} {m : ℕ} (h : IsFixedByLocalSet u (princ u n m) φ) : Deep u φ := (eventually_ge_atTop m).mono fun _ l x hx =>
  h x ⟨hx.1, fun i j => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [(numberFieldPlaces_residueCard_holds ℚ).1 u]) l) (norm_nonneg _)).trans (hx.2 i j)⟩

theorem Keeps.fx {φ φ' : Fn n} (k : ∀ y c, (∀ g, φ (g * finitePlaceEmbedding w y) = c * φ g) → ∀ g, φ' (g * finitePlaceEmbedding w y) = c * φ' g) {U} (h : IsFixedByLocalSet w U φ) : IsFixedByLocalSet w U φ' :=
  fun x hx g => (k x 1 (fun g => (h x hx g).trans (one_mul _).symm) g).trans (one_mul _)

theorem average (lo : St_local) (H : HilbertSpaceProperties n) (u : Pl ℚ) {φ : Fn n} (h : Fa φ) (cu : IsCuspidalFunction₂ φ) (h0 : φ ≠ 0) :
    ∃ φ' : Fn n, Fa φ' ∧ IsCuspidalFunction₂ φ' ∧ φ' ≠ 0 ∧ Deep u φ' ∧ ∀ w ≠ u, Keeps w φ φ' := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  replace hg : 0 < ‖φ g₀‖ := norm_pos_iff.2 hg
  have ct (g y : G ℚ n) : Continuous fun x : AdicGeneralLinear u n => φ (g * finitePlaceEmbedding u x * y) :=
    h.cont.comp ((continuous_const.mul RamanujanBound.Cusp.continuous_matrixAt).mul continuous_const)
  obtain ⟨m, hm⟩ := lo.nhds u n {x | ‖φ (g₀ * finitePlaceEmbedding u x * 1) - φ g₀‖ < ‖φ g₀‖ / 2}
    ((isOpen_lt ((ct g₀ 1).sub continuous_const).norm continuous_const).mem_nhds (by simpa using norm_pos_iff.1 hg))
  obtain ⟨cp, op, -, vo⟩ := lo.grp u n m _ List.mem_cons_self
  have st : Step ((princ u n m).indicator (1 : AdicGeneralLinear u n → ℂ)) :=
    ⟨(LocallyConstant.indicator (1 : LocallyConstant (AdicGeneralLinear u n) ℂ) ⟨cp.isClosed, op⟩).isLocallyConstant, HasCompactSupport.intro' cp cp.isClosed fun x hx => Set.indicator_of_notMem hx _⟩
  have O := (H.op _ _ _ (H.opAt u _ (st.1.continuous.integrable_of_hasCompactSupport st.2))).keep φ
  obtain ⟨m', hm'⟩ := (lo.step u n _ st).1
  have e (g) : convolutionAt u ((princ u n m).indicator 1) φ g = ∫ x in princ u n m, φ (g * finitePlaceEmbedding u x) ∂muAt n u := by
    rw [convolutionAt, Arcs.LocalHaarMeasure.int, ← integral_indicator op.measurableSet]
    exact congrArg _ (funext fun x => by by_cases c : x ∈ princ u n m <;> simp [c])
  have it (g y) : IntegrableOn (fun x : AdicGeneralLinear u n => φ (g * finitePlaceEmbedding u x * y)) (princ u n m) (muAt n u) := (ct g y).continuousOn.integrableOn_compact cp
  refine ⟨_, O.2.2.1 h, O.2.2.2 h.toBc cu, fun z => ?_, deep (hm' φ), fun w hw => ?_⟩
  · have b := norm_setIntegral_le_of_norm_le_const (μ := muAt n u) cp.measure_lt_top fun x hx => le_of_lt (hm hx)
    have p : 0 < (muAt n u).real (princ u n m) := lt_of_le_of_ne measureReal_nonneg fun c => by rw [vol, ← c, zero_mul] at vo; linarith
    rw [integral_sub (it g₀ 1) (continuousOn_const.integrableOn_compact cp)] at b
    simp only [mul_one, ← e, z, Pi.zero_apply, zero_sub, norm_neg, setIntegral_const, norm_smul, Real.norm_of_nonneg p.le] at b
    nlinarith
  · have k (y c) (hy : ∀ g, φ (g * finitePlaceEmbedding w y) = c * φ g) (g) : convolutionAt u ((princ u n m).indicator 1) φ (g * finitePlaceEmbedding w y) = c * convolutionAt u ((princ u n m).indicator 1) φ g := by
      simp only [e, comm hw, hy, integral_const_mul]
    refine ⟨k, fun a s => ⟨s.1, Keeps.fx k (U := KO w n) s.2.1, fun ϖ hϖ i hi g => ?_⟩⟩
    have f := Proofs₂.AsaiPeriod.orbit_finite symmetric_functions_aux_one hi hϖ
    have s' := s.2.2 ϖ hϖ i hi
    simp only [hecke, finsum_mem_eq_finite_toFinset_sum _ f] at s' ⊢
    simp only [e, comm hw]
    rw [← integral_finsetSum _ fun y _ => it g _]
    simp only [s', integral_const_mul]

theorem level (lo : St_local) (H : HilbertSpaceProperties n) {φ : Fn n} (h : Fa φ) (cu : IsCuspidalFunction₂ φ) (h0 : φ ≠ 0) (T : Finset (Pl ℚ)) :
    ∃ φ' : Fn n, Fa φ' ∧ IsCuspidalFunction₂ φ' ∧ φ' ≠ 0 ∧ (∀ u ∈ T, Deep u φ') ∧ ∀ w ∉ T, Keeps w φ φ' := by
  induction T using Finset.induction_on with
  | empty => exact ⟨φ, h, cu, h0, by simp, fun _ _ => ⟨fun _ _ => id, fun _ => id⟩⟩
  | insert u T hu ih =>
    obtain ⟨ψ, a, b, c, d, e⟩ := ih
    obtain ⟨ψ', a', b', c', d', e'⟩ := average lo H u a b c
    refine ⟨ψ', a', b', c', Finset.forall_mem_insert .. |>.2 ⟨d', fun w hw => (d w hw).mono fun _ => Keeps.fx (e' w fun z => hu (z ▸ hw)).1⟩, fun w hw => ?_⟩
    rw [Finset.mem_insert, not_or] at hw
    exact ⟨fun y c k => (e' w hw.1).1 y c ((e w hw.2).1 y c k), fun a k => (e' w hw.1).2 a ((e w hw.2).2 a k)⟩

theorem logNormDet_realScalar_eq (x : ℝ) : lnd (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = n * x := by
  have L := adelic_analysis_logarithm_statement ℚ
  have (i : ℕ) : ln (zr ℚ x ^ i) = i * x := by
    induction i with
    | zero => simp [Proofs₂.LogNormDetLemmas.ideleLogNorm_one₆ L]
    | succ i ih => rw [pow_succ, L.mul, ih, (L.zr x).1]; push_cast; ring
  rw [lnd, Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, this]

end Twist
open Twist

theorem s_shift (hkv : GodementJacquetKernelStatement) : St_shift := by
  rintro r hr S c 𝒯 t ⟨C₁, h⟩
  refine ⟨C₁, fun K R A => (h (cut K (-(t * I))) R A).imp fun C h t' ht L Φ au arc => ?_⟩
  obtain ⟨Λ, ⟨d, σ, e⟩, b⟩ := h t' ht L Φ au arc
  have re (s : ℂ) : (s + t * I).re = s.re := by simp
  refine ⟨fun s => Λ (s + t * I), ⟨d.comp (differentiableOn_id.add_const _) fun s hs => lt_of_lt_of_eq hs (re s).symm, σ, fun s hs => ?_⟩, fun s hs => ?_⟩
  · beta_reduce
    rw [e _ ((re s).symm ▸ hs), zI, zI, zeta, zeta]
    refine congrArg _ (funext fun g => ?_)
    rw [ker_tw hkv hr, mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add]
    congr 3
    ring
  · simpa only [re] using b (s + t * I) ((re s).symm ▸ hs)

theorem s_flat (lo : St_local) (hil : HilbertPeterssonConvolutionStatement) (cl : St_class) : St_flat := by
  rintro ⟨n, pos, φ, cu⟩ v δ ϖ ef (n2 : 2 ≤ n) lv un (eq : ConverseTheoremPreliminaries.Eqv v δ ϖ φ)
  have L := adelic_analysis_logarithm_statement ℚ
  obtain ⟨η, hη, (cen : ∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g), -⟩ := (adelic_analysis_character_statement ℚ).1 ⟨n, pos, φ, cu⟩
  obtain ⟨x, hx⟩ := (adelic_analysis_character_statement ℚ).2 η hη
  obtain ⟨a, ha⟩ : ∃ a : Sys ℚ, ∀ᶠ w in cofinite, Sat w φ (a w) := ⟨fun w => Classical.epsilon (Sat w φ), ef.mono fun _ => Classical.epsilon_spec⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, x = t * n := ⟨x / n, (div_mul_cancel₀ _ (Nat.cast_ne_zero.2 pos.ne')).symm⟩
  have cu' := cusp_tw L cu t
  have c' := (adelicAnalysis_cusp_holds ℚ n _).1 cu'
  have fa : Fa fun g => φ g * cexp (t * I * lnd g) := ⟨⟨⟨cu'.cont, cu'.bdd⟩, c'.1⟩, fun y g => by
    beta_reduce
    rw [cen, hx, logNormDet_mul_eq_add₄ L, logNormDet_realScalar_eq, mul_comm _ (φ g), mul_assoc, ← Complex.exp_add, ht]
    congr 2
    push_cast
    ring⟩
  have sat (w) (s : Sat w φ (a w)) : Sat w (fun g => φ g * cexp (t * I * lnd g)) ((a w).map (· * qs w (t * I))) := by
    rw [← tw_eq φ t]
    exact Proofs₂.TwistsOfForms.tw_sat s_Ve_uniformiserAndDetCompatibility w s (satake_normPower numberFieldPlaces_residueCard_holds s_Ve_uniformiserAndDetCompatibility (adelic_analysis_basis_statement ℚ) (adelicAnalysis_aux_three_holds ℚ 1) L w t)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl ℚ), ∀ w ∉ T, Sat w φ (a w) := ⟨(eventually_cofinite.1 ha).toFinset, fun w hw => by_contra fun c => hw (by simpa using c)⟩
  obtain ⟨ψ, fψ, cψ, ψ0, dp, kp⟩ := level lo (hil n pos) fa c' cu'.ne (T.erase v)
  have eψ : ConverseTheoremPreliminaries.Eqv v δ ϖ ψ := fun z y g hy => (kp v (by simp)).1 y _ (fun g => by
    beta_reduce
    rw [eq z y g hy, logNormDet_mul_eq_add₄ L, Proofs₂.LogNormDetLemmas.lnd_jFin_eq_zero (adelicAnalysis_aux_three_holds ℚ n) L v y ((s_converseTheoremPreliminaries_St_ty1 ℚ n v δ).2.2 z y hy).1, add_zero, mul_assoc]) g
  have sψ (w) (hw : w ∉ T) : Sat w ψ ((a w).map (· * qs w (t * I))) := (kp w fun c => hw (Finset.mem_of_mem_erase c)).2 _ (sat w (hT w hw))
  have dv : Deep v ψ := by
    obtain ⟨m, hm⟩ := lo.nhds v n _ (s_converseTheoremPreliminaries_St_ty3 ℚ n v δ ϖ n2 lv un).2
    exact deep (m := m) fun y hy g => by rw [eψ 1 y g (hm hy).1, (hm hy).2, one_mul]
  obtain ⟨m, hm⟩ := ((eventually_all_finset T).2 fun w hw => show Deep w ψ from if e : w = v then e ▸ dv else dp w (Finset.mem_erase.2 ⟨e, hw⟩)).exists
  obtain ⟨π, has, e⟩ := (cl n pos).2 (fun w => (a w).map (· * qs w (t * I))) ψ ψ0
    ⟨fψ, cψ, (lo.lvl n ψ fψ.cont).2 ⟨T, m, fun w hw => (sψ w hw).2.1, hm⟩, T.eventually_cofinite_notMem.mono sψ⟩
  refine ⟨π, -t, ψ, ψ0, has, eψ, ?_⟩
  filter_upwards [e, ha] with w e s
  have q0 : (q w : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [(numberFieldPlaces_residueCard_holds ℚ).1 w])
  have : qs w (t * I) * qs w ((-t : ℝ) * I) = 1 := by rw [qs, qs, ← cpow_add _ _ q0]; simp
  rw [e, Multiset.map_map]
  simpa only [Function.comp_def, mul_assoc, this, mul_one, Multiset.map_id'] using s

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
