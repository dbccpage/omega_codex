import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.GermsOnLine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Stalks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LocalCochainCalculus
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.Hole
open Form
open AnalyticGerms₂ (val germs forms)
variable {p : ℕ} [Fact p.Prime] {I J : Type} {g : ℂ_[p] → ℂ_[p]} {F G : CylinderFunction ℂ_[p] I} {u : I → ℂ_[p]} {ε ε' s : ℝ} {t : ℂ_[p]} {l : Filter (I → ℂ_[p])}

def un (U : CylinderFunction ℂ_[p] Unit) (F : CylinderFunction ℂ_[p] I) : CylinderFunction ℂ_[p] I := AnalyticGerms₂.cylSubstitution (fun _ => F) U
theorem univariateComp_apply (U) : un U F u = U fun _ => F u := rfl

theorem hasDerivAt_unit_variable (U : CylinderFunction ℂ_[p] Unit) (t) : HasDerivAt (fun t => U fun _ => t) (U.pd () fun _ => t) t := by
  exact (U.hasDerivAt_partialDeriv () fun _ => t).congr_of_eventuallyEq (.of_forall fun t => congrArg U (by ext; simp [Function.update]))

theorem differential_univariateComp (U) : dFn (un U F) = fn (un (U.pd ()) F) * dFn F := by
  obtain ⟨s, a, b⟩ := ((AnalyticGerms₂.dFn_ev (F := un U F)).and (AnalyticGerms₂.dFn_ev (F := F))).exists
  have (i : I) : (un U F).pd i = un (U.pd ()) F * F.pd i := CylinderFunction.ext fun u =>
    ((un U F).hasDerivAt_partialDeriv i u).unique ((hasDerivAt_unit_variable U (F u)).comp_of_eq _ (F.hasDerivAt_partialDeriv i u) (by simp) :)
  simp only [a, b, this, map_mul, Finset.mul_sum, mul_assoc]

theorem val_dFn_un_eq_smul {U : CylinderFunction ℂ_[p] Unit} (h : HasDerivAt g t (F u)) (e : (fun t => U fun _ => t) =ᶠ[𝓝 (F u)] g) :
    val u (dFn (un U F)) = t • val u (dFn F) := by
  rw [differential_univariateComp, map_mul, AnalyticGerms₂.val_fn, univariateComp_apply, (hasDerivAt_unit_variable U _).unique (h.congr_of_eventuallyEq e), Algebra.smul_def]

def cutoffInverse (ε : ℝ) (F : CylinderFunction ℂ_[p] I) : CylinderFunction ℂ_[p] I := un (.inv ε ()) F
theorem cutoffInverse_apply (e0 : 0 < ε) (h : ε < ‖F u‖) : cutoffInverse ε F u = (F u)⁻¹ := if_pos ⟨e0, h⟩
theorem cinv_mem_germs (h : ⇑F ∈ germs l) (t : Tendsto (‖F ·‖) l (𝓝 s)) (e0 : 0 < ε) (lt : ε < s) : ⇑(cutoffInverse ε F) ∈ germs l :=
  AnalyticGerms₂.germs_congr (AnalyticGerms₂.germs_inv h e0 (t.eventually (le_mem_nhds lt))) ((t.eventually (lt_mem_nhds lt)).mono fun _ h => (cutoffInverse_apply e0 h).symm)

def dl (ε : ℝ) (F : CylinderFunction ℂ_[p] I) : Form ℂ_[p] I := fn (cutoffInverse ε F) * dFn F
theorem dlog_mem_deg_one : dl ε F ∈ deg 1 := by simpa only [zero_add, dl] using deg_mul (fn_deg (cutoffInverse ε F)) (dFn_deg F)

@[simp] theorem d_dlog_eq_zero : d (dl ε F) = 0 := by
  have : (2 : ℂ_[p]) • (dFn F * dFn F) = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg, ← neg_mul, ← sign_dFn, ← dFn_comm]
  rw [dl, d_mul, d_fn, cutoffInverse, differential_univariateComp, mul_assoc, (smul_eq_zero_iff_right two_ne_zero).1 this, ← d_fn, d_d]; simp

theorem rename_dlog (f : I → J) : rename f (dl ε F) = dl ε (F.rename f) := by rw [dl, map_mul, ← d_fn, ← d_rename, rename_fn, rename_fn, d_fn]; rfl

variable (p) in
theorem exists_log : ∃ U : CylinderFunction ℂ_[p] Unit, ∀ t, ‖t‖ < 1 → U (fun _ => t) = prim 1 t := by
  refine ⟨.unary (fun t => if ‖t‖ < 1 then prim 1 t else 0) (fun t => ?_) (), fun t h => if_pos h⟩
  by_cases h : ‖t‖ < 1
  swap
  · exact (analyticAt_const (v := 0)).congr (eventually_of_mem ((IsUltrametricDist.isClosed_ball (0 : ℂ_[p]) 1).compl_mem_nhds (by simpa using h))
      fun z m => (if_neg (by simpa using m)).symm)
  obtain ⟨θ, a, b⟩ := exists_between (show ‖t‖₊ < 1 from h)
  let P := FormalMultilinearSeries.ofScalars ℂ_[p] fun n : ℕ => (n : ℂ_[p])⁻¹
  have lt : ‖t‖ₑ < P.radius := (ENNReal.coe_lt_coe.2 a).trans_le <| P.le_radius_of_summable_norm <| (summable_nat_add_iff 1).1 <|
    (summable_prim θ.2 b 1).of_nonneg_of_le (fun _ => by positivity) fun n => by
      rw [FormalMultilinearSeries.ofScalars_norm, mul_one]
      exact mul_le_mul_of_nonneg_right (by simpa using prim_le (p := p) norm_one.le norm_one.le n) (by positivity)
  refine ((P.hasFPowerSeriesOnBall (pos_of_gt lt)).analyticAt_of_mem (by simpa)).congr ((tendsto_norm.eventually (gt_mem_nhds h)).mono fun z h => ?_)
  simp only [h, if_true, prim, FormalMultilinearSeries.sum, P, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [← Nat.succ_injective.tsum_eq (by rintro (_ | n) <;> simp)]; simp

variable {R : Type} [CommRing R] [Algebra ℂ_[p] R]

theorem dlog_eq_form_dlog_X (a : R) : (AlexanderSpanierDeRhamCochain.dlog ε a : AlexanderSpanierDeRhamCochain p R) = AlexanderSpanierDeRhamCochain.form (dl ε (.X a)) := by rw [AlexanderSpanierDeRhamCochain.dlog_eq, dl, dFn_X]; rfl

theorem exact_dlog_sub_dlog {Z : Set (Pt p R)} (c : IsCompact Z) {F G : CylinderFunction ℂ_[p] R} (e0 : 0 < ε) (e0' : 0 < ε') (h : ∀ x ∈ Z, x.IsAnalyticNear F ∧ x.IsAnalyticNear G ∧
    ∃ s t, Tendsto (‖F ·‖) x.near (𝓝 s) ∧ Tendsto (fun u => ‖F u - G u‖) x.near (𝓝 t) ∧ t < s ∧ ε < s ∧ ε' < s) :
    deRhamComplex.Exact Z 1 (AlexanderSpanierDeRhamCochain.form (dl ε F) - AlexanderSpanierDeRhamCochain.form (dl ε' G)) := by
  obtain ⟨U, hU⟩ := exists_log p
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - G * cutoffInverse ε F := ⟨_, rfl⟩
  suffices k : ∀ x ∈ Z, x.IsAnalyticNear (un U q) ∧ dl ε F - dl ε' G - dFn (un U q) ∈ x.nullForms from
    ⟨sub_mem (AlexanderSpanierDeRhamCochain.deg_form dlog_mem_deg_one) (AlexanderSpanierDeRhamCochain.deg_form dlog_mem_deg_one), AlexanderSpanierDeRhamCochain.form (fn (un U q)), ⟨AlexanderSpanierDeRhamCochain.deg_fn _, fun x m => AlexanderSpanierDeRhamCochain.reg_fn (k x m).1, Z, le_rfl, c, fun _ h => (h.2 h.1).elim⟩,
      fun x m => by rw [AnalyticGerms₂.d_form, d_fn, ← map_sub, ← map_sub]; exact Calc.loc_form (k x m).2⟩
  intro x m
  obtain ⟨aF, aG, s, t, ts, tt, lt, l, l'⟩ := h x m
  rw [Pt.isAnalytic_iff_mem_germs] at aF aG ⊢
  have tq : Tendsto (‖q ·‖) x.near (𝓝 (t / s)) := (tt.div ts (e0.trans l).ne').congr' ((ts.eventually (lt_mem_nhds l)).mono fun u h => by
    simp [hq, cutoffInverse_apply e0 h, ← div_eq_mul_inv, one_sub_div (norm_pos_iff.1 (e0.trans h))])
  have l1 := (div_lt_one (e0.trans l)).2 lt
  have ev := tq.eventually (gt_mem_nhds l1)
  refine ⟨AnalyticGerms₂.germs_congr (prim_mem (A := 1) univ_mem (fun _ => one_mem _) (fun _ _ _ => norm_one.le)
    (by rw [hq]; exact sub_mem (one_mem _) (mul_mem aG (cinv_mem_germs aF ts e0 l))) tq l1) (ev.mono fun u h => (hU _ h).symm), AnalyticGerms₂.mem_nullForms.2 ?_⟩
  filter_upwards [ev, ts.eventually (lt_mem_nhds l), ts.eventually (lt_mem_nhds l'), tt.eventually_lt ts lt] with u h l l' lt
  rw [← norm_eq_of (c := G u) lt] at l'
  have F0 := norm_pos_iff.1 (e0.trans l)
  have G0 := norm_pos_iff.1 (e0'.trans l')
  have di : val u (dFn (cutoffInverse ε F)) = _ := val_dFn_un_eq_smul (hasDerivAt_inv F0) ((tendsto_norm.eventually (lt_mem_nhds l)).mono fun _ h => if_pos ⟨e0, h⟩)
  rw [map_sub, val_dFn_un_eq_smul (hasDerivAt_prim (A := 1) (fun _ => norm_one.le) h) ((tendsto_norm.eventually (gt_mem_nhds h)).mono hU)]
  simp only [ser, Pi.one_apply, mul_one, tsum_geometric_of_norm_lt_one h]
  simp only [hq, dl, map_sub, dFn_one, dFn_mul, ← (fn_comm _ (dFn G)).eq, map_add, map_mul, map_zero, AnalyticGerms₂.val_fn, di, ← Algebra.smul_def, cutoffInverse_apply e0 l, cutoffInverse_apply e0' l',
    CylinderFunction.sub_apply, CylinderFunction.one_apply, CylinderFunction.mul_apply, sub_sub_cancel]
  match_scalars <;> field_simp <;> ring

end ArtinSoluble.L.BerkovichSpaces.Hole
