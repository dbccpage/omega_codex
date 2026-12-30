import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.BlockMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.BaseCase
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries GeneralLinearForms.Proofs₂.CellWordDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem contDiff_rclike_re₂ : ContDiff ℝ tp (fun x : 𝕜 => RCLike.re x) := (RCLike.reCLM (K := 𝕜)).contDiff
theorem contDiff_rclike_im₂ : ContDiff ℝ tp (fun x : 𝕜 => RCLike.im x) := (RCLike.imCLM (K := 𝕜)).contDiff
theorem contDiff_rclike_star : ContDiff ℝ tp (fun x : 𝕜 => star x) := (RCLike.conjCLE (K := 𝕜)).contDiff
theorem contDiff_rclike_ofReal : ContDiff ℝ tp (fun x : ℝ => (x : 𝕜)) := (RCLike.ofRealCLM (K := 𝕜)).contDiff

theorem contDiff_sumSq : ContDiff ℝ tp (ss : 𝕜 × 𝕜 → ℝ) := by
  have : (ss : 𝕜 × 𝕜 → ℝ) = fun v => (RCLike.re v.1 * RCLike.re v.1 + RCLike.im v.1 * RCLike.im v.1) + (RCLike.re v.2 * RCLike.re v.2 + RCLike.im v.2 * RCLike.im v.2) := by
    funext v; simp only [ss, RCLike.norm_sq_eq_def]
  rw [this]
  have a1 := (contDiff_rclike_re₂ (𝕜 := 𝕜)).comp (contDiff_fst (𝕜 := ℝ) (E := 𝕜) (F := 𝕜) (n := tp))
  have a2 := (contDiff_rclike_im₂ (𝕜 := 𝕜)).comp (contDiff_fst (𝕜 := ℝ) (E := 𝕜) (F := 𝕜) (n := tp))
  have a3 := (contDiff_rclike_re₂ (𝕜 := 𝕜)).comp (contDiff_snd (𝕜 := ℝ) (E := 𝕜) (F := 𝕜) (n := tp))
  have a4 := (contDiff_rclike_im₂ (𝕜 := 𝕜)).comp (contDiff_snd (𝕜 := ℝ) (E := 𝕜) (F := 𝕜) (n := tp))
  exact ((a1.mul a1).add (a2.mul a2)).add ((a3.mul a3).add (a4.mul a4))

theorem contDiffAt_blockMatrix (p q : Fin n) {α β γ δ : 𝕜 × 𝕜 → 𝕜} {v : 𝕜 × 𝕜} (ha : ContDiffAt ℝ tp α v) (hb : ContDiffAt ℝ tp β v) (hc : ContDiffAt ℝ tp γ v)
    (hd : ContDiffAt ℝ tp δ v) : ContDiffAt ℝ tp (fun w => blk p q (α w) (β w) (γ w) (δ w)) v := by
  refine contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b => ?_
  simp only [blk]
  split_ifs <;> first | assumption | exact contDiffAt_const

theorem contDiffAt_div_sumSq {v : 𝕜 × 𝕜} (hv : ss v ≠ 0) {α : 𝕜 × 𝕜 → 𝕜} (ha : ContDiffAt ℝ tp α v) : ContDiffAt ℝ tp (fun w => α w / (ss w : 𝕜)) v :=
  by
  simp only [div_eq_mul_inv]
  have h0 : ((ss v : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hv
  have h1 : ContDiffAt ℝ tp (fun w : 𝕜 × 𝕜 => ((ss w : ℝ) : 𝕜)) v := ((contDiff_rclike_ofReal (𝕜 := 𝕜)).comp contDiff_sumSq).contDiffAt
  exact ha.mul (h1.inv h0)

theorem contDiffAt_completedBlockMatrix (p q : Fin n) {v : 𝕜 × 𝕜} (hv : ss v ≠ 0) : ContDiffAt ℝ tp (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v :=
  contDiffAt_blockMatrix p q (contDiffAt_div_sumSq hv (contDiff_rclike_star.comp contDiff_snd).contDiffAt) (contDiffAt_div_sumSq hv (contDiff_rclike_star.comp contDiff_fst).neg.contDiffAt) contDiffAt_fst contDiffAt_snd

theorem contDiffAt_Bm_of_ss_ne_zero (p q : Fin n) {v : 𝕜 × 𝕜} (hv : ss v ≠ 0) : ContDiffAt ℝ tp (CompletedBlockInverse p q : 𝕜 × 𝕜 → Mx n 𝕜) v :=
  contDiffAt_blockMatrix p q contDiffAt_snd (contDiffAt_div_sumSq hv (contDiff_rclike_star.comp contDiff_fst).contDiffAt) contDiffAt_fst.neg (contDiffAt_div_sumSq hv (contDiff_rclike_star.comp contDiff_snd).contDiffAt)

def IsSmoothAnnulusCutoff (c : 𝕜 × 𝕜 → ℂ) : Prop := ContDiff ℝ tp c ∧ ∀ v, c v ≠ 0 → 1 / 4 ≤ ss v ∧ ss v ≤ 4

theorem IsSmoothAnnulusCutoff.near {c : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) {v : 𝕜 × 𝕜} (hv : ss v = 0) : ∀ᶠ w in 𝓝 v, c w = 0 := by
  have : ∀ᶠ w in 𝓝 v, ss w < 1 / 4 := (contDiff_sumSq.continuous.tendsto v).eventually (gt_mem_nhds (by rw [hv]; norm_num))
  filter_upwards [this] with w hw
  by_contra h
  linarith [(hc.2 w h).1]

theorem IsSmoothAnnulusCutoff.mul {c h : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) (hh : ∀ v, ss v ≠ 0 → ContDiffAt ℝ tp h v) : IsSmoothAnnulusCutoff (fun v => c v * h v) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun v => ?_, fun v hv => hc.2 v (left_ne_zero_of_mul hv)⟩
  by_cases hv : ss v = 0
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.near hv] with w hw
    rw [hw, zero_mul]
  · exact hc.1.contDiffAt.mul (hh v hv)

theorem IsSmoothAnnulusCutoff.fd {c : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) (w : 𝕜 × 𝕜) : IsSmoothAnnulusCutoff (fun v => fderiv ℝ c v w) := by
  refine ⟨(hc.1.fderiv_right (m := tp) le_rfl).clm_apply contDiff_const, fun v hv => ?_⟩
  have h1 : v ∈ tsupport c := support_fderiv_subset ℝ (by
    intro h0
    exact hv (by show fderiv ℝ c v w = 0; rw [h0]; rfl))
  have cl : IsClosed {v : 𝕜 × 𝕜 | 1 / 4 ≤ ss v ∧ ss v ≤ 4} :=
    (isClosed_le continuous_const contDiff_sumSq.continuous).inter (isClosed_le contDiff_sumSq.continuous continuous_const)
  exact closure_minimal (fun x hx => hc.2 x hx) cl h1

theorem IsSmoothAnnulusCutoff.add {c c' : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) (hc' : IsSmoothAnnulusCutoff c') : IsSmoothAnnulusCutoff (fun v => c v + c' v) := by
  refine ⟨hc.1.add hc'.1, fun v hv => ?_⟩
  by_cases h : c v = 0
  · exact hc'.2 v (by
      have hv' : c v + c' v ≠ 0 := hv
      rw [h, zero_add] at hv'; exact hv')
  · exact hc.2 v h

def hv (p q : Fin n) (g : GL (Fin n) 𝕜 → ℂ) (v : 𝕜 × 𝕜) : ℂ := g (iv p q v.1 v.2)

theorem ne_near {v : 𝕜 × 𝕜} (h : ss v ≠ 0) : ∀ᶠ w in 𝓝 v, ss w ≠ 0 := (contDiff_sumSq.continuous.tendsto v).eventually (isOpen_ne.mem_nhds h)

theorem hv_eventuallyEq_comp_Am {p q : Fin n} (hpq : p ≠ q) {g : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep g Φ) {v : 𝕜 × 𝕜} (h : ss v ≠ 0) :
    hv p q g =ᶠ[𝓝 v] Φ ∘ CompletedBlockMatrix p q := by
  filter_upwards [ne_near h] with w hw
  simp only [hv, Function.comp, H.eq, blockUnit_eq_completedBlockMatrix hpq w hw]
  rfl

theorem Am_U {p q : Fin n} (hpq : p ≠ q) {v : 𝕜 × 𝕜} (h : ss v ≠ 0) : CompletedBlockMatrix p q v ∈ U 𝕜 n := by
  have := mem_U (iv p q v.1 v.2)
  rw [blockUnit_eq_completedBlockMatrix hpq v h] at this
  exact this

theorem contDiffAt_comp_completedBlock_of_smooth {p q : Fin n} (hpq : p ≠ q) {g : GL (Fin n) 𝕜 → ℂ} (hg : Sm g) (v : 𝕜 × 𝕜) (h : ss v ≠ 0) : ContDiffAt ℝ tp (hv p q g) v := by
  obtain ⟨Φ, H⟩ := rep_one hg
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hv_eventuallyEq_comp_Am hpq H h)
  exact (H.sm.contDiffAt (U_open.mem_nhds (Am_U hpq h))).comp v (contDiffAt_completedBlockMatrix p q h)

def maurerCartanCoefficient (p q : Fin n) (w : 𝕜 × 𝕜) (r : Fin n × Fin n × Bool) (v : 𝕜 × 𝕜) : ℝ := cf r (of (CompletedBlockInverse p q v) * of (fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w))

theorem contDiffAt_xq_of_ss_ne_zero (p q : Fin n) (w : 𝕜 × 𝕜) (r : Fin n × Fin n × Bool) (v : 𝕜 × 𝕜) (h : ss v ≠ 0) : ContDiffAt ℝ tp (fun v => (maurerCartanCoefficient p q w r v : ℂ)) v := by
  have h1 : ContDiffAt ℝ tp (fun v => fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w) v :=
    ((contDiffAt_completedBlockMatrix p q h).fderiv_right (m := tp) le_rfl).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ tp (fun v => (of (CompletedBlockInverse p q v) * of (fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w) : Matrix (Fin n) (Fin n) 𝕜) r.1 r.2.1) v := by
    simp only [Matrix.mul_apply, of_apply]
    refine ContDiffAt.sum fun c _ => ?_
    exact (contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_Bm_of_ss_ne_zero p q h) r.1) c).mul (contDiffAt_pi.1 (contDiffAt_pi.1 h1 c) r.2.1)
  suffices h3 : ContDiffAt ℝ tp (fun v => maurerCartanCoefficient p q w r v) v from (Complex.ofRealCLM.contDiff.contDiffAt (n := tp)).comp v h3
  by_cases hr : r.2.2 = true
  · have : (fun v => maurerCartanCoefficient p q w r v) = fun v => RCLike.im ((of (CompletedBlockInverse p q v) * of (fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w) : Matrix (Fin n) (Fin n) 𝕜) r.1 r.2.1) := by
      funext v; simp only [maurerCartanCoefficient, cf]; rw [if_pos hr]
    rw [this]; exact contDiff_rclike_im₂.contDiffAt.comp v h2
  · have : (fun v => maurerCartanCoefficient p q w r v) = fun v => RCLike.re ((of (CompletedBlockInverse p q v) * of (fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w) : Matrix (Fin n) (Fin n) 𝕜) r.1 r.2.1) := by
      funext v; simp only [maurerCartanCoefficient, cf]; rw [if_neg hr]
    rw [this]; exact contDiff_rclike_re₂.contDiffAt.comp v h2

theorem fderiv_hv_eq_sum_xq_mul (k1b : LieDerivativeRules) {p q : Fin n} (hpq : p ≠ q) {g : GL (Fin n) 𝕜 → ℂ} (hg : Sm g) (v : 𝕜 × 𝕜) (h : ss v ≠ 0) (w : 𝕜 × 𝕜) :
    fderiv ℝ (hv p q g) v w = ∑ r, (maurerCartanCoefficient p q w r v : ℂ) * hv p q (fld r g) v := by
  obtain ⟨Φ, H⟩ := rep_one hg
  have hA : DifferentiableAt ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v := (contDiffAt_completedBlockMatrix p q h).differentiableAt (by simp [tp])
  have hΦ : DifferentiableAt ℝ Φ (CompletedBlockMatrix p q v) := (H.sm.contDiffAt (U_open.mem_nhds (Am_U hpq h))).differentiableAt (by simp)
  rw [(hv_eventuallyEq_comp_Am hpq H h).fderiv_eq, fderiv_comp v hΦ hA]
  have e1 := congrFun (li_eq_sum_cf_smul_fld k1b hg (of (CompletedBlockInverse p q v) * of (fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w))) (iv p q v.1 v.2)
  rw [H.lieDerivative_eq_fderiv_of_rep] at e1
  have e2 : (iv p q v.1 v.2).val * (of (CompletedBlockInverse p q v) * of (fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w)) = of (fderiv ℝ (CompletedBlockMatrix p q : 𝕜 × 𝕜 → Mx n 𝕜) v w) := by
    rw [blockUnit_eq_completedBlockMatrix hpq v h, ← mul_assoc]
    show of (CompletedBlockMatrix p q v) * of (CompletedBlockInverse p q v) * _ = _
    rw [completedBlockMatrix_mul_inverse_eq_one hpq v h, one_mul]
  have e3 : vl (iv p q v.1 v.2) = CompletedBlockMatrix p q v := by rw [blockUnit_eq_completedBlockMatrix hpq v h]; rfl
  rw [e2, e3] at e1
  simp only [ContinuousLinearMap.comp_apply]
  refine Eq.trans ?_ (e1.trans ?_)
  · rfl
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, maurerCartanCoefficient, hv]

theorem H_fd (k1b : LieDerivativeRules) {p q : Fin n} (hpq : p ≠ q) {c : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) {g : GL (Fin n) 𝕜 → ℂ} (hg : Sm g) (w v : 𝕜 × 𝕜) :
    fderiv ℝ (fun v => c v * hv p q g v) v w = fderiv ℝ c v w * hv p q g v + ∑ r, (c v * (maurerCartanCoefficient p q w r v : ℂ)) * hv p q (fld r g) v := by
  by_cases h : ss v = 0
  · have z1 : (fun v => c v * hv p q g v) =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [hc.near h] with x hx
      rw [hx, zero_mul]
    have z2 : c =ᶠ[𝓝 v] fun _ => 0 := hc.near h
    have z3 : c v = 0 := z2.self_of_nhds
    rw [z1.fderiv_eq, z2.fderiv_eq]
    simp [z3]
  · have d1 : DifferentiableAt ℝ c v := hc.1.contDiffAt.differentiableAt (by simp [tp])
    have d2 : DifferentiableAt ℝ (hv p q g) v := (contDiffAt_comp_completedBlock_of_smooth hpq hg v h).differentiableAt (by simp [tp])
    rw [fderiv_fun_mul d1 d2]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [fderiv_hv_eq_sum_xq_mul k1b hpq hg v h w, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun r _ => by ring

end GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
