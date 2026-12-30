import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.ContinuationLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.BoundedInStrips
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump zInf archMatrixCharacterTwist intAt muAt FarRight FinOrder IsLocal IsStd placeNormNegPow pol eulerTw)
open Grand.Jacquet (realMat)

namespace VoronoiContinuation
variable {r : ℕ} {v w : Pl ℚ}

abbrev Ent (F : ℂ → Fn r) : Prop := Arcs.ZetaIntegralContinuation.Tame F

theorem convolutionAt_eq_integral (κ : AdicGeneralLinear v r → ℂ) (f : Fn r) (g : G ℚ r) : convolutionAt v κ f g = ∫ x, κ x * f (g * finitePlaceEmbedding v x) ∂muAt r v := Arcs.LocalHaarMeasure.int _
theorem cont_j : Continuous (finitePlaceEmbedding v : AdicGeneralLinear v r → G ℚ r) := RamanujanBound.Cusp.continuous_matrixAt
theorem open_K : IsOpen (KO v r : Set (AdicGeneralLinear v r)) := RamanujanBound.Cusp.Bounded.isOpen_maximalCompact
theorem compact_K : IsCompact (KO v r : Set (AdicGeneralLinear v r)) := RamanujanBound.Cusp.Bounded.isCompact_maximalCompact
theorem nhds_K : (KO v r : Set (AdicGeneralLinear v r)) ∈ 𝓝 1 := open_K.mem_nhds (one_mem _)
theorem vol_K : vol (KO v r : Set (AdicGeneralLinear v r)) = 1 := congrArg ENNReal.toReal Arcs.LocalHaarMeasure.one
theorem q_two (v : Pl ℚ) : 2 ≤ q v := (numberFieldPlaces_residueCard_holds ℚ).1 v

theorem apow_mul_invariant_of_mem_KO {u : AdicGeneralLinear v r} (h : u ∈ KO v r) (s : ℂ) (x : AdicGeneralLinear v r) : absPow₂ s (u * x) = absPow₂ s x ∧ absPow₂ s (x * u) = absPow₂ s x := by
  have : ‖u.val.det‖ = 1 := (Arcs.LocalHaarMeasure.mem_K.1 h).2
  simp only [absPow₂, Units.val_mul, det_mul, norm_mul, this, one_mul, mul_one, and_self]
theorem isLocallyConstant_absPow (s : ℂ) : IsLocallyConstant (absPow₂ s : AdicGeneralLinear v r → ℂ) := const_of_right nhds_K fun _ h x => (apow_mul_invariant_of_mem_KO h s x).2
theorem isLocallyConstant_localKernel {c : ℕ → ℂ} {i : ℕ} (A : KvApi r v c i) : IsLocallyConstant (kv v c i : AdicGeneralLinear v r → ℂ) := const_of_right nhds_K fun u h x => ((A.inv u h).2 x).2
theorem det_pos (x : AdicGeneralLinear v r) : 0 < ‖x.val.det‖ := norm_pos_iff.2 (Arcs.LocalHaarMeasure.det_ne x)
theorem apow_eq_exp_log_norm_det (s : ℂ) (x : AdicGeneralLinear v r) : absPow₂ s x = cexp (s * (Real.log ‖x.val.det‖ : ℝ)) := by
  rw [absPow₂, cpow_def_of_ne_zero (ofReal_ne_zero.2 (det_pos x).ne'), ofReal_log (det_pos x).le, mul_comm]
theorem step_mul {κ f : AdicGeneralLinear v r → ℂ} (h : Step κ) (hf : IsLocallyConstant f) : Step fun x => κ x * f x := ⟨h.1.mul hf, h.2.mul_right⟩
theorem step_int {κ : AdicGeneralLinear v r → ℂ} (h : Step κ) : Integrable κ (muAt r v) := h.1.continuous.integrable_of_hasCompactSupport h.2

theorem fixed_convolutionAt_of_left_invariant {κ : AdicGeneralLinear v r → ℂ} {U : Set (AdicGeneralLinear v r)} (h : ∀ u ∈ U, ∀ x, κ (u * x) = κ x) (f : Fn r) : IsFixedByLocalSet v U (convolutionAt v κ f) := fun u hu g => by
  rw [convolutionAt_eq_integral, convolutionAt_eq_integral, ← integral_mul_left_eq_self (fun x => κ x * f (g * finitePlaceEmbedding v x)) u]
  simp only [h u hu, map_mul, mul_assoc]
theorem comm_of {x : G ℚ r} (h : gv w x = 1) (u : AdicGeneralLinear w r) : Commute x (finitePlaceEmbedding w u) := by
  have C := adelicAnalysis_aux_three_holds ℚ r
  refine C.ext _ _ (by rw [map_mul, map_mul, (C.jF w u).1, one_mul, mul_one]) fun p => ?_
  rw [map_mul, map_mul]
  by_cases e : p = w
  · subst e; rw [h, one_mul, mul_one]
  · rw [(C.jF w u).2.2 p e, one_mul, mul_one]
theorem fixed_convolutionAt_of_ne (κ : AdicGeneralLinear v r → ℂ) {U : Set (AdicGeneralLinear w r)} {f : Fn r} (h : w ≠ v) (hf : IsFixedByLocalSet w U f) : IsFixedByLocalSet w U (convolutionAt v κ f) := fun u hu g => by
  simp only [convolutionAt_eq_integral]
  congr 1
  funext x
  rw [mul_assoc g, ← (comm_of (((adelicAnalysis_aux_three_holds ℚ r).jF v x).2.2 w h) u).eq, ← mul_assoc g, hf u hu]
theorem convolutionAt_smul (κ : AdicGeneralLinear v r → ℂ) (c : ℂ) (f : Fn r) : convolutionAt v κ (c • f) = c • convolutionAt v κ f := by
  funext g
  simp only [convolutionAt_eq_integral, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext x
  ring
theorem norm_convolutionAt_le (H : HilbertSpaceProperties r) {κ : AdicGeneralLinear v r → ℂ} (h : Step κ) {f : Fn r} (hf : Fa f) : nrm (convolutionAt v κ f) ≤ (∫ x, ‖κ x‖ ∂muAt r v) * nrm f :=
  (H.op _ _ _ (H.opAt v κ (step_int h))).nrm_le f hf
theorem nrm_nonneg (f : Fn r) : 0 ≤ nrm f := Real.sqrt_nonneg _

theorem entire_convolutionAt_mul_exp {κ : AdicGeneralLinear v r → ℂ} (hκ : Step κ) {t : AdicGeneralLinear v r → ℝ} (ht : Continuous t) {F : ℂ → Fn r} (hF : ∀ s, Continuous (F s)) (h : Ent F) :
    Ent fun s => convolutionAt v (fun x => κ x * cexp (s * t x)) (F s) := by
  have e : (fun s => convolutionAt v (fun x => κ x * cexp (s * t x)) (F s)) = fun s g => ∫ x, κ x * cexp (s * t x) * F s (g * finitePlaceEmbedding v x) ∂muAt r v := by
    funext s g
    exact convolutionAt_eq_integral _ _ _
  have c := hκ.1.continuous
  rw [Ent, e]
  refine Arcs.ZetaIntegralContinuation.tame_integral (fun s x => ?_) (fun x z => ?_) fun A => ?_
  · exact ((c.mul (continuous_const.mul (continuous_ofReal.comp ht)).cexp).mul ((hF s).comp (continuous_const.mul cont_j))).aestronglyMeasurable
  · exact ((differentiable_id.mul_const _).cexp.const_mul _).mul (h.1 _)
  · obtain ⟨C, hC⟩ := h.2 A
    refine ⟨fun z => ‖κ z‖ * Real.exp (A * |t z|) * C, ((c.norm.mul (continuous_const.mul ht.abs).rexp).integrable_of_hasCompactSupport hκ.2.norm.mul_right).mul_const C,
      .of_forall fun z s hs x => ?_⟩
    rw [norm_mul, norm_mul, norm_exp, re_mul_ofReal]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)) (hC s hs _) (norm_nonneg _) (by positivity)
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
theorem tame_cv' {κ : AdicGeneralLinear v r → ℂ} (hκ : Step κ) {F : ℂ → Fn r} (hF : ∀ s, Continuous (F s)) (h : Ent F) : Ent fun s => convolutionAt v κ (F s) := by
  simpa only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using entire_convolutionAt_mul_exp hκ (continuous_const (y := (0 : ℝ))) hF h

theorem ev_add (x y : v.adicCompletion ℚ) : RankinSelbergDefinitions.ev v (x + y) = RankinSelbergDefinitions.ev v x + RankinSelbergDefinitions.ev v y := Proofs₂.TwistedLevelCut.ev_add (adelic_analysis_basis_statement ℚ) v x y
theorem psi_ev {x : v.adicCompletion ℚ} (h : ‖x‖ ≤ 1) : psi (RankinSelbergDefinitions.ev v x) = 1 := Proofs₂.TwistedLevelCut.psi_ev (adelic_analysis_basis_statement ℚ) adelic_analysis_additive_character v h
theorem lc_psi : IsLocallyConstant fun z : v.adicCompletion ℚ => psi (RankinSelbergDefinitions.ev v z) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with z hz
  rw [← add_sub_cancel x z, ev_add, (adelic_analysis_additive_character ℚ).1, psi_ev (mem_closedBall_iff_norm.1 hz), mul_one]
theorem lastRow_eq_of_succ_eq {R : Type} [CommRing R] {a : Fin r} (h : a.val + 1 = r) (g : GL (Fin r) R) : lastRow₄ g = g.val a := by
  unfold lastRow₄ RankinSelbergDefinitions.lastEntry
  refine (Finset.sum_eq_single a (fun b _ e => ?_) fun n => (n (Finset.mem_univ a)).elim).trans (if_pos h)
  exact if_neg fun c => e (Fin.ext (by omega))
def lastRowCharacter₂ (y : Fin r → v.adicCompletion ℚ) (x : AdicGeneralLinear v r) : ℂ := psi (RankinSelbergDefinitions.ev v (lastRow₄ x ⬝ᵥ y))
theorem norm_lastRowCharacter₂ (y : Fin r → v.adicCompletion ℚ) (x : AdicGeneralLinear v r) : ‖lastRowCharacter₂ y x‖ = 1 := (adelic_analysis_additive_character ℚ).2.1 _
theorem isLocallyConstant_wave_uncurry : IsLocallyConstant fun p : AdicGeneralLinear v r × (Fin r → v.adicCompletion ℚ) => lastRowCharacter₂ p.2 p.1 :=
  lc_psi.comp_continuous ((Proofs₂.ConverseWeightClass.continuous_lastRow₂.comp continuous_fst).dotProduct continuous_snd)
theorem isLocallyConstant_additiveCharacter (y : Fin r → v.adicCompletion ℚ) : IsLocallyConstant fun x => lastRowCharacter₂ y x :=
  lc_psi.comp_continuous (Proofs₂.ConverseWeightClass.continuous_lastRow₂.dotProduct continuous_const)
theorem dot_le (hr : 1 ≤ r) {x : AdicGeneralLinear v r} {y : Fin r → v.adicCompletion ℚ} (hx : IsIntegralAt₂ x) (hy : ‖y‖ ≤ 1) : ‖lastRow₄ x ⬝ᵥ y‖ ≤ 1 := by
  rw [lastRow_eq_of_succ_eq (a := ⟨r - 1, by omega⟩) (by simp only; omega)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hx _ _) (norm_nonneg _) ((norm_le_pi_norm y i).trans hy)
theorem kv_mul_additiveCharacter_of_norm_le_one (hr : 1 ≤ r) {c : ℕ → ℂ} {i : ℕ} (A : KvApi r v c i) {y : Fin r → v.adicCompletion ℚ} (hy : ‖y‖ ≤ 1) (x : AdicGeneralLinear v r) : kv v c i x * lastRowCharacter₂ y x = kv v c i x := by
  by_cases h : kv v c i x = 0
  · rw [h, zero_mul]
  · rw [lastRowCharacter₂, psi_ev (dot_le hr (A.supp x h) hy), mul_one]

def Nice (U : Set (AdicGeneralLinear v r)) : Prop := IsOpen U ∧ U ⊆ KO v r ∧ 0 < vol U
theorem vol_pos {U : Set (AdicGeneralLinear v r)} {m : ℕ} (h : 1 ≤ vol U * q v ^ m) : 0 < vol U :=
  (pos_iff_pos_of_mul_pos (one_pos.trans_le h)).2 (pow_pos (two_pos.trans_le (q_two v)) m)

structure IsContinuedLocalOperator (τ : Class r) (U : Set (AdicGeneralLinear v r)) (κ : AdicGeneralLinear v r → ℂ) (P : ℂ → ℂ) (A : ℕ) (b : ℂ → ℝ) (Y : ℂ → Fn r → Fn r) : Prop where
  has : ∀ s φ, τ.Has φ → τ.Has (Y s φ) ∧ IsFixedByLocalSet v U (Y s φ)
  keep : ∀ s φ w U', w ≠ v → IsFixedByLocalSet w U' φ → IsFixedByLocalSet w U' (Y s φ)
  tame : ∀ F : ℂ → Fn r, (∀ s, Continuous (F s)) → Ent F → Ent fun s => Y s (F s)
  eq : ∀ (s : ℂ) φ, r + 1 ≤ s.re → τ.Has φ → P s • convolutionAt v (fun x => κ x * absPow₂ (s + (r - 1) / 2) x) φ = Y s φ
  le : ∀ (s s' : ℂ) φ, s.re = 1 / 2 - A → s'.re = s.re → τ.Has φ → nrm (Y s φ) ≤ b s' * nrm φ

theorem fold {τ : Class r} {U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v r)} {κ : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ} {P : Pl ℚ → ℂ → ℂ} {A : ℕ} {b : Pl ℚ → ℂ → ℝ} {Y : Pl ℚ → ℂ → Fn r → Fn r}
    (h : ∀ v, IsContinuedLocalOperator τ (U v) (κ v) (P v) A (b v) (Y v)) (b0 : ∀ v s, 0 ≤ b v s) {φ : Fn r} (hφ : τ.Has φ) (l : List (Pl ℚ)) :
    (∀ s, τ.Has (l.foldr (Y · s) φ) ∧ (∀ v ∈ l, IsFixedByLocalSet v (U v) (l.foldr (Y · s) φ)) ∧ ∀ v ∉ l, Sph v φ → Sph v (l.foldr (Y · s) φ)) ∧ (Ent fun s => l.foldr (Y · s) φ) ∧
    (∀ s : ℂ, r + 1 ≤ s.re → (l.map (P · s)).prod • l.foldr (fun v => convolutionAt v fun x => κ v x * absPow₂ (s + (r - 1) / 2) x) φ = l.foldr (Y · s) φ) ∧
    ∀ s s' : ℂ, s.re = 1 / 2 - A → s'.re = s.re → nrm (l.foldr (Y · s) φ) ≤ (l.map (b · s')).prod * nrm φ := by
  induction l with
  | nil =>
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨fun s => ⟨hφ, by simp, fun _ _ h => h⟩, ⟨fun _ => differentiable_const _, fun _ => ⟨C, fun _ _ => hC⟩⟩, by simp, by simp⟩
  | cons w l ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    refine ⟨fun s => ⟨((h w).has s _ (i1 s).1).1, fun v hv => ?_, fun v hv e => ?_⟩, (h w).tame _ (fun s => (i1 s).1.cont) i2, fun s hs => ?_, fun s s' hs hs' => ?_⟩
    · by_cases e : v = w
      · subst e; exact ((h v).has s _ (i1 s).1).2
      · exact (h w).keep s _ v _ e ((i1 s).2.1 v ((List.mem_cons.1 hv).resolve_left e))
    · rw [List.mem_cons, not_or] at hv
      exact (h w).keep s _ v _ hv.1 ((i1 s).2.2 v hv.2 e)
    · rw [mul_smul, ← convolutionAt_smul _ (List.prod _), i3 s hs, (h w).eq s _ hs (i1 s).1]
    · rw [mul_assoc]
      exact ((h w).le s s' _ hs hs' (i1 s).1).trans (mul_le_mul_of_nonneg_left (i4 s s' hs hs') (b0 w s'))

theorem op_S (hr : 1 ≤ r) (hloc : St_local) (H : HilbertSpaceProperties r) (hcl : ∀ σ : Class r, CuspidalClassProperties σ) (hlow : St_low) {κ : AdicGeneralLinear v r → ℂ} (hκ : Step κ) (R : ℝ) {A : ℕ} (hA : r + 3 ≤ A) :
    ∃ (U : Set (AdicGeneralLinear v r)) (b : ℝ), Nice U ∧ 0 ≤ b ∧ ∀ y : Fin r → v.adicCompletion ℚ, (∀ i, ‖y i‖ ≤ R) → ∀ (τ : Class r) β g, IsLocal v τ.al β g →
      ∃ Y, IsContinuedLocalOperator τ U (fun x => κ x * lastRowCharacter₂ y x) 1 A (fun s' => b * √(vol U) * ‖g (placeNormNegPow v s')‖ ^ (r + 1)) Y := by
  obtain ⟨m, hm⟩ := hloc.nhds v r _ (tube (Φ := fun p : AdicGeneralLinear v r × (Fin r → v.adicCompletion ℚ) => κ p.1 * lastRowCharacter₂ p.2 p.1)
    ((hκ.1.comp_continuous continuous_fst).mul isLocallyConstant_wave_uncurry) hκ.2 (isCompact_closedBall 0 |R|) (a := 0)
    fun x hx y => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  obtain ⟨c, c0, hc⟩ := hlow r hr v m A hA
  obtain ⟨-, o, -, p⟩ := hloc.grp v r m (princ v r m) (by simp)
  have p := vol_pos p
  have p' := Real.sqrt_pos.2 p
  set L := ∫ x : AdicGeneralLinear v r, ‖κ x‖ * ‖x.val.det‖ ^ (1 / 2 - A + (((r : ℂ) - 1) / 2).re) ∂muAt r v with hL
  have L0 : 0 ≤ L := integral_nonneg fun x => by positivity
  refine ⟨princ v r m, L / (√(vol (princ v r m)) * c ^ (r + 1)), ⟨o, fun _ h => h.1, p⟩, by positivity, fun y hy τ β g hl => ?_⟩
  have st (s : ℂ) : Step fun x => κ x * lastRowCharacter₂ y x * absPow₂ s x := step_mul (step_mul hκ (isLocallyConstant_additiveCharacter y)) (isLocallyConstant_absPow s)
  have has (s : ℂ) (φ) (hφ : τ.Has φ) : τ.Has (convolutionAt v (fun x => κ x * lastRowCharacter₂ y x * absPow₂ s x) φ) ∧ IsFixedByLocalSet v (princ v r m) (convolutionAt v (fun x => κ x * lastRowCharacter₂ y x * absPow₂ s x) φ) := by
    refine ⟨((hcl τ).keep φ hφ).2.2.2 v _ (st s), fixed_convolutionAt_of_left_invariant (fun u hu x => ?_) φ⟩
    have : κ (u * x) * lastRowCharacter₂ y (u * x) = κ x * lastRowCharacter₂ y x :=
      hm hu x y (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i => (hy i).trans (le_abs_self R)))
    rw [this, (apow_mul_invariant_of_mem_KO hu.1 s x).1]
  refine ⟨fun s => convolutionAt v fun x => κ x * lastRowCharacter₂ y x * absPow₂ (s + (r - 1) / 2) x, fun s => has _, fun s φ w U' => fixed_convolutionAt_of_ne _, fun F hF h => ?_, fun s φ _ _ => one_smul _ _,
    fun s s' φ hs hs' hφ => ?_⟩
  · have := entire_convolutionAt_mul_exp (st ((r - 1) / 2)) (t := fun x => Real.log ‖x.val.det‖) (Units.continuous_val.matrix_det.norm.log fun x => (det_pos x).ne') hF h
    simpa only [apow_eq_exp_log_norm_det, add_mul, Complex.exp_add, mul_assoc, mul_comm (cexp (((r : ℂ) - 1) / 2 * _))] using this
  · by_cases z : convolutionAt v (fun x => κ x * lastRowCharacter₂ y x * absPow₂ (s + (r - 1) / 2) x) φ = 0
    · have := nrm_nonneg φ
      refine le_trans (le_of_eq ?_) (by positivity)
      rw [z]
      simp [nrm]
    have d := hc τ β g s' hl ⟨_, z, has _ φ hφ⟩ (hs'.trans hs)
    refine (norm_convolutionAt_le H (st _) hφ.toFa).trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg φ))
    have e : ∫ x, ‖κ x * lastRowCharacter₂ y x * absPow₂ (s + (r - 1) / 2) x‖ ∂muAt r v = L := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [norm_mul, norm_lastRowCharacter₂, mul_one, absPow₂, norm_cpow_eq_rpow_re_of_pos (det_pos x), add_re, hs]
    rw [e]
    calc L = L / (√(vol (princ v r m)) * c ^ (r + 1)) * √(vol (princ v r m)) * c ^ (r + 1) := by field_simp
      _ ≤ _ := by gcongr

theorem norm_eq_pow {y : Fin r → v.adicCompletion ℚ} (h : 1 < ‖y‖) : ∃ e : ℕ, ‖y‖ = q v ^ e := by
  obtain ⟨i, hi⟩ : ∃ i, ‖y‖ ≤ ‖y i‖ := by
    by_contra c
    exact lt_irrefl _ ((pi_norm_lt_iff (one_pos.trans h)).2 fun i => not_le.1 fun e => c ⟨i, e⟩)
  have e := le_antisymm hi (norm_le_pi_norm y i)
  rw [e] at h ⊢
  have z : Valued.v (y i) ≠ 0 := (Valuation.ne_zero_iff _).2 (norm_pos_iff.1 (one_pos.trans h))
  have := (((adelic_analysis_basis_statement ℚ).nrm v (y i)).2.1 (-WithZero.log (Valued.v (y i)))).1 (by rw [neg_neg, WithZero.exp_log z])
  rw [neg_neg] at this
  rw [this] at h ⊢
  have q1 : 1 < q v := one_lt_two.trans_le (q_two v)
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg ((one_lt_zpow_iff_right₀ q1).1 h).le]⟩

theorem op_den (hr : 1 ≤ r) (hloc : St_local) (hcl : ∀ σ : Class r, CuspidalClassProperties σ) (hg : St_gauss) : ∃ C₀ ≥ (1 : ℝ), ∀ (v : Pl ℚ) (y : Fin r → v.adicCompletion ℚ), 1 < ‖y‖ →
    ∃ U : Set (AdicGeneralLinear v r), Nice U ∧ ∀ (c : ℕ → ℂ) (A : ℕ), (∀ i, ‖c i‖ = 1) → r + 3 ≤ A → ∀ (τ : Class r) β g, IsLocal v τ.al β g →
      ∃ Y, IsContinuedLocalOperator τ U (fun x => kv v c (r + 1) x * lastRowCharacter₂ y x) (fun s => ∏ i ∈ Finset.range (r + 1), pol β (c i * placeNormNegPow v s)) A
        (fun s' => C₀ * ‖y‖ ^ ((r + 1) * A) * √(vol U) * ‖g (placeNormNegPow v s')‖ ^ (r + 1)) Y := by
  obtain ⟨C₀, h₀⟩ := hg r hr
  refine ⟨max 1 C₀, le_max_left _ _, fun v y hy => ?_⟩
  obtain ⟨e, he⟩ := norm_eq_pow hy
  obtain ⟨-, o, -, p⟩ := hloc.grp v r e (lastRowCongruence v r e) (by simp)
  refine ⟨lastRowCongruence v r e, ⟨o, fun _ h => h.1, vol_pos p⟩, fun c A hc hA τ β g hl => ?_⟩
  obtain ⟨N, κ, st, h⟩ := h₀ v τ β g c y e hl hc he.le
  obtain ⟨V, hV⟩ := (hcl τ).sub
  have fx (s : ℂ) (φ : Fn r) (w U') (k : ∀ j < N, IsFixedByLocalSet w U' (convolutionAt v (κ j) φ)) : IsFixedByLocalSet w U' (∑ j ∈ Finset.range N, placeNormNegPow v s ^ j • convolutionAt v (κ j) φ) := fun u hu x => by
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j hj => by rw [k j (Finset.mem_range.1 hj) u hu]
  refine ⟨fun s φ => ∑ j ∈ Finset.range N, placeNormNegPow v s ^ j • convolutionAt v (κ j) φ, fun s φ hφ => ⟨?_, fx s φ v _ (h φ hφ).1⟩, fun s φ w U' a b => fx s φ w U' fun j _ => fixed_convolutionAt_of_ne _ a b,
    fun F hF t => ?_, fun s φ hs hφ => (h φ hφ).2.1 s hs, fun s s' φ hs hs' hφ => ((h φ hφ).2.2 A hA s s' hs hs').trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg φ))⟩
  · exact (hV _).1 (V.sum_mem fun j _ => V.smul_mem _ ((hV _).2 (((hcl τ).keep φ hφ).2.2.2 v _ (st j))))
  · have := Arcs.ZetaIntegralContinuation.tame_sum (Finset.range N) fun j : ℕ => (Arcs.ZetaIntegralContinuation.tame_zpow v 1 j).mul (tame_cv' (st j) hF t)
    convert this using 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, zpow_natCast]
  · have q0 : 0 < q v := two_pos.trans_le (q_two v)
    have := index_le (a := (r + 1) * A) q0 (hloc.row v r e)
    push_cast at this
    rw [he, mul_right_comm C₀, mul_assoc (max 1 C₀)]
    gcongr
    exact le_max_right _ _

theorem op_K (hr : 1 ≤ r) (H : HilbertSpaceProperties r) (hcl : ∀ σ : Class r, CuspidalClassProperties σ) (hkv : GodementJacquetKernelStatement) (ht : TamagawaIdentity) {y : Fin r → v.adicCompletion ℚ} (hy : ‖y‖ ≤ 1)
    {c : ℕ → ℂ} (hc : ∀ i, ‖c i‖ = 1) (A : ℕ) (τ : Class r) (β g) (hl : IsLocal v τ.al β g) :
    ∃ Y, IsContinuedLocalOperator τ (KO v r : Set (AdicGeneralLinear v r)) (fun x => kv v c (r + 1) x * lastRowCharacter₂ y x) (fun s => ∏ i ∈ Finset.range (r + 1), pol β (c i * placeNormNegPow v s)) A 1 Y := by
  have A0 := hkv r hr v c 0
  have A1 := hkv r hr v c (r + 1)
  have su (x : AdicGeneralLinear v r) (h : x ∉ KO v r) : kv v c 0 x = 0 := if_neg h
  have st : Step (kv v c 0 : AdicGeneralLinear v r → ℂ) := ⟨isLocallyConstant_localKernel A0, HasCompactSupport.intro' (K := (KO v r : Set (AdicGeneralLinear v r))) compact_K ((KO v r).isClosed_of_isOpen open_K) fun x h => su x h⟩
  have e1 : (kv v c 0 : AdicGeneralLinear v r → ℂ) = (KO v r : Set (AdicGeneralLinear v r)).indicator fun _ => 1 := funext fun x => by
    by_cases h : x ∈ KO v r
    · rw [(A0.inv x h).1, Set.indicator_of_mem h]
    · rw [su x h, Set.indicator_of_notMem h]
  have k : (muAt r v).real (KO v r : Set (AdicGeneralLinear v r)) = 1 := vol_K
  have i1 : ∫ x, kv v c 0 x ∂muAt r v = 1 := by rw [e1, integral_indicator_const _ open_K.measurableSet, k, one_smul]
  have i2 : ∫ x, ‖kv v c 0 x‖ ∂muAt r v = 1 := by
    simp only [e1, norm_indicator_eq_indicator_norm, norm_one]
    rw [integral_indicator_const _ open_K.measurableSet, k, one_smul]
  have has (φ) (hφ : τ.Has φ) : τ.Has (convolutionAt v (kv v c 0) φ) ∧ Sph v (convolutionAt v (kv v c 0) φ) :=
    ⟨((hcl τ).keep φ hφ).2.2.2 v _ st, fixed_convolutionAt_of_left_invariant (fun u hu x => ((A0.inv u hu).2 x).1) φ⟩
  refine ⟨fun _ => convolutionAt v (kv v c 0), fun _ => has, fun s φ w U' => fixed_convolutionAt_of_ne _, fun F => tame_cv' st, fun s φ hs hφ => ?_, fun s s' φ _ _ hφ => ?_⟩
  · refine Eq.trans ?_ (ht r hr v τ β g c _ s hl hc (has φ hφ).1 (has φ hφ).2 hs)
    simp only [kv_mul_additiveCharacter_of_norm_le_one hr A1 hy]
    congr 1
    funext x
    obtain ⟨C, hC⟩ := hφ.bdd
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have := mean_right (muAt r v) (W := fun z => φ (x * finitePlaceEmbedding v z)) (A1.int (fun i => (hc i).le) (s + (r - 1) / 2) (by simp; linarith)).1 (step_int st) i1
      (fun u hu z => by
        have m : u ∈ KO v r := by_contra fun n => hu (su u n)
        rw [((A1.inv u m).2 z).2, (apow_mul_invariant_of_mem_KO m _ z).2]) (hφ.cont.comp (continuous_const.mul cont_j)) fun _ => hC _
    simp only [convolutionAt_eq_integral, ← this, map_mul, mul_assoc x]
  · have := norm_convolutionAt_le H st hφ.toFa
    rwa [i2] at this

end VoronoiContinuation
end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
