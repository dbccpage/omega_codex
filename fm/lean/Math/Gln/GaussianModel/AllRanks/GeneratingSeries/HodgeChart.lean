import Gln.GaussianModel.AllRanks.GeneratingSeries.Faces
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.FibreMultiples

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset Filter Topology
open Zero (HasSharp Mat value)
open scoped SchwartzMap

variable {n k M M' : ℕ} [HasField n] {P ι : Type} [Setting n P] [NeZero n] [NeZero M] [NeZero M'] {p : P} {U : Chart n (.sym M)} {U' : Chart n (.sym M')} {D : P → ℂ}

theorem exists_jet (b : Box n) {F : Mat n → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) : ∃ w : Jet 2 (Mat n), ∀ x ∈ b, w (Matrix.of.symm x.g) = F (Matrix.of.symm x.g) := by
  let β : ContDiffBump (0 : Mat n) := ⟨_, _, mul_pos three_pos b.height_pos, lt_add_one _⟩
  obtain ⟨G, e⟩ : ∃ G : 𝓢(Mat n, ℂ), ∀ g, G g = (β g * F g : ℝ) :=
    ⟨((β.hasCompactSupport.mul_right (f' := F)).toSchwartzMap (β.contDiff.mul h)).postcompCLM Complex.ofRealCLM, fun _ => rfl⟩
  refine ⟨.mk G (G.smooth 2) (Schwartz.decays G 2).bound.le, fun x m => (e _).trans ?_⟩
  have p := (mul_pos three_pos b.height_pos).le
  rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg p).2 fun i => (pi_norm_le_iff_of_nonneg p).2 fun j =>
    show |Matrix.of.symm x.g i j| ≤ _ from (x.abs_g_le i j).trans (b.norm_le m.2))), one_mul]

theorem exists_volJet (b : Box n) (f) : ∃ w : Jet 2 (Mat n), (¬HasSharp b → w = 0) ∧ ∀ g, .mk g 0 0 ∈ b → w (Matrix.of.symm g) = volOf f g := by
  by_cases s : HasSharp b
  swap
  · exact ⟨0, fun _ => rfl, fun _ m => (s ⟨_, m, by simp⟩).elim⟩
  cases f
  · exact (exists_jet b (contDiff_const (c := 1))).imp fun _ e => ⟨(absurd s ·), fun _ m => by simpa [volOf] using e _ m⟩
  have r := hasTemperateGrowth_recip.1
  have d : ContDiff ℝ (⊤ : ℕ∞) fun g : Mat n => (Matrix.of g).det := by simp only [Matrix.det_apply', Matrix.of_apply]; fun_prop
  have p := pow_pos (mul_pos two_pos b.height_pos) n
  refine (exists_jet b (F := fun g => (2 * b.height) ^ n * (recip ((2 * b.height) ^ n * (Matrix.of g).det) + recip ((2 * b.height) ^ n * -(Matrix.of g).det)))
    (contDiff_const.mul ((r.comp (contDiff_const.mul d)).add (r.comp (contDiff_const.mul d.neg))))).imp fun _ e => ⟨(absurd s ·), fun g m => ?_⟩
  have l := (Box.heightLE m).density_le
  have := e _ m
  rw [Coord.density_sharp (Coord.q_mk ..) (Coord.q'_mk ..), Coord.g_mk, inv_le_iff_one_le_mul₀ (abs_pos.2 (det_ne_zero m))] at l
  rw [Coord.g_mk, Equiv.apply_symm_apply] at this
  rw [this, volOf, cond_true, Complex.ofReal_inj]
  generalize (2 * b.height) ^ n = A at *
  rcases abs_choice g.det with q | q <;> rw [q] at l ⊢ <;> rw [recip_eq l, recip_eq_zero (by linarith)] <;> field_simp [det_ne_zero m] <;> ring

theorem value_sheet (s : U'.IsSheet U) (h : U'.Supports D) (w) : value U' w * D = value U w * D := mul_congr_patch h fun p m => by rw [value, s.g_eq m, value]

theorem Parts.eq_part {D'} (h : Parts (timeOf P U) D (U.sheets (.sym M')) (timeOf P) D') (s : U'.IsSheet U) (m : chain p ∈ U'.patch) (o : z p ≠ 0) : D' U' p = D p := by
  rw [h.sum p o, Finset.sum_apply, sum_eq_single_of_mem U' (Chart.mem_sheets.2 s) fun V k ne =>
    (h.part V k).eq_zero (V.E_of_notMem (fun q => ne ((Chart.mem_sheets.1 k).unique s (z_pos o) q m)) _)]

theorem dualMass_sharp (s : U.IsSharp (chain p)) (φ : 𝓢(Euc (Fin n), ℝ)) : (U.ball (chain p)).dualMass φ = φ 0 * (U.ball (chain p)).density := by
  obtain ⟨t, m⟩ := exists_between s.enter_lt
  have a : U.Adapted (U.index - 1) := U.adapted (by omega) (by omega)
  have b : U.Adapted (U.index + 2) := U.adapted (by omega) (by omega)
  have := hodge'_sub (M := M) (Chart.inTube s.mem) (U.index - 1) (U.index + 2) φ
  rw [hodge'_eq s a m, hodge'_eq s b m, s.cutTime_eq_enter (by omega), s.cutTime_eq_leave le_rfl, s.total_eq fun B z => ?_, exactCut_zero, exactCut_zero, Chart.ball,
    Chart.stepAt_eq_one s.point_mem le_rfl, Chart.stepAt_eq_zero s.point_mem (by omega), ← Chart.ball] at this
  · exact mul_left_cancel₀ (sub_pos.2 s.enter_lt).ne' (by linarith)
  have := U.density_pos
  simp only [exactCut_zero] at z
  constructor <;> refine not_lt.1 fun l => z ?_
  · rw [stepAt_eq_one (by linarith [b.2]), stepAt_eq_one (by linarith [a.2]), sub_self, zero_mul]
  · rw [stepAt_eq_zero (by linarith [b.1]), stepAt_eq_zero (by linarith [a.1]), sub_self, zero_mul]

variable (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) (j : ℤ)

def hodgeJet (U : Chart n (.sym M)) : Jet 2 (Mat n) := torsOf f U.datum • (φ 0 : ℂ) • (exists_volJet U.box f).choose

theorem torsOf_clean (h : U.datum.Clean) : torsOf f U.datum = 1 := by simp [torsOf, h.1]

theorem hodgeJet_sheet (s : U'.IsSheet U) : hodgeJet f φ U' = hodgeJet f φ U := by simp only [hodgeJet, torsOf_clean f s.clean, torsOf_clean f s.clean_base, s.box]

theorem value_hodgeJet (s : U.IsSharp (chain p)) : value U (hodgeJet f φ U) p = φ 0 * bif f then ((U.ball (chain p)).density : ℂ) else 1 := by
  simp only [value, hodgeJet, Jet.coe_smul, Pi.smul_apply, (exists_volJet U.box f).choose_spec.2 _ s.point_mem, s.density_ball]
  cases f <;> simp [torsOf, volOf, div_eq_mul_inv, mul_left_comm]

theorem eAt_hodge (U : Chart n (.sym M)) (o : z p = 0) : weightedExceptionalDivisor U j (hodgeMass f φ) p = value U (hodgeJet f φ U) p * weightedExceptionalDivisor U j 1 p := by
  by_cases m : chain p ∈ U.patch
  · have s : U.IsSharp (chain p) := ⟨m, o⟩
    rw [eAt_sharp U j _ o, sharpBallLabel_eq s, value_hodgeJet f φ s]
    cases f <;> simp [hodgeMass, dualMass_sharp s, zeroMass_sharp s.isSharp_ball]
  · simp [weightedExceptionalDivisor, U.E_of_notMem m]

theorem slant_hodge (U : Chart n (.sym M)) : Slant (timeOf P U) (value U (hodgeJet f φ U)) (cls (hodgeFun U f φ j)) (xCls P U j) := by
  rw [← cls_ofReal]
  refine slant_of (Zero.isLabel_value U _) (tame_hodgeFun U f φ j).ofReal (tame_xFun U j) ?_
  cases f
  · exact .of_zero fun p s => by simp [hodgeFun_eq s.mem, hodgeAt, s.hodge_eq (adapted_clamp U j), value_hodgeJet _ φ s, xFun_sharp s]
  · exact ((Chart.isTrivial_hodge' (adapted_clamp U j) φ).mul (-1)).congr fun p s => by
      simp [hodgeFun_eq s.mem, hodgeAt, value_hodgeJet _ φ s, xFun_sharp s]; ring

theorem hodgeFun_sheet (s : U'.IsSheet U) (m : chain p ∈ U'.patch) :
    (hodgeFun U' f φ j p - hodgeFun U f φ j p : ℂ) = value U' (hodgeJet f φ U') p * (xFun U' j p - xFun U j p) := by
  rw [hodgeFun_eq m, hodgeFun_eq (s.patch_subset m), clamp_sheet s]
  by_cases o : z p = 0
  · have k : U'.IsSharp (chain p) := ⟨m, o⟩
    rw [value_hodgeJet f φ k, xFun_eq m, xFun_eq (s.patch_subset m), clamp_sheet s]
    cases f
    · simp [hodgeAt, k.hodge_eq (s.adapted (adapted_clamp U j)), (s.isSharp k).hodge_eq (adapted_clamp U j), mul_sub]
    · simp only [hodgeAt, ite_true, cond]
      exact_mod_cast by linear_combination -hodge'_sheet s (adapted_clamp U j) m (fun _ => rfl) (unitFn_zero (n := n)) φ
  · simp [xFun_sheet s m o, hodgeAt, hodge_level (z_pos o) (.sym M) (.sym M'), hodge'_level (Chart.inTube m) (z_pos o) (.sym M) (.sym M')]

theorem shift_hodge (s : U'.IsSheet U) :
    Shift (timeOf P U') (value U (hodgeJet f φ U)) (cls (hodgeFun U f φ j)) (xCls P U j) (cls (hodgeFun U' f φ j)) (xCls P U' j) := by
  simpa only [cls_ofReal] using shift_of (P := P) s (by simpa only [cls_ofReal] using slant_hodge f φ j U) (Zero.isLabel_value U' _) (tame_hodgeFun U f φ j).ofReal
    (tame_hodgeFun U' f φ j).ofReal (w := value U (hodgeJet f φ U)) (fun p m => by rw [hodgeJet_sheet f φ s, value, s.g_eq m, value]) fun p => hodgeFun_sheet f φ j s

variable (P) in
def twice (k : ℕ) (θ w : Jet 2 (Mat n)) (U : Chart n (.sym M)) : Class P := cls (value U w * (value U θ * weightedExceptionalDivisor U j 1)) * powers (k + 1 + 1) P U j

theorem hodge_level (dv : M ∣ M') (U : Chart n (.sym M)) (θ) :
    ∑ U' ∈ U.sheets (.sym M'), (cls (hodgeFun U' f φ j) * (weightedDivisorKind k P j).S U' θ + cls (value U' θ * weightedExceptionalDivisor U' j (hodgeMass f φ)) * xCls P U' (j + 1) ^ (k + 1) -
      twice P j k θ (hodgeJet f φ U) U') =
    cls (hodgeFun U f φ j) * (weightedDivisorKind k P j).S U θ + cls (value U θ * weightedExceptionalDivisor U j (hodgeMass f φ)) * xCls P U (j + 1) ^ (k + 1) - twice P j k θ (hodgeJet f φ U) U := by
  have mul {D D'} (h : Parts (timeOf P U) D (U.sheets (.sym M')) (timeOf P) D') (w) :=
    h.mul (acts_of (Zero.isLabel_value U w)) fun _ m => acts_sheet (Chart.mem_sheets.1 m) w
  have E := mul (parts_jump dv U j) θ
  have a (i : Fin (k + 1)) := E.level (mul E (hodgeJet f φ U)) ((slant_hodge f φ j U).mul (.prod (s := univ.erase i) fun _ _ => .one))
    (fun _ m => (shift_hodge f φ j (Chart.mem_sheets.1 m)).mul (.prod fun i' _ => shift_x (Chart.mem_sheets.1 m) (cutAt j i i'))) (by simp) (by simp)
  have b := (mul (parts_eAt dv j (supports_hodgeMass U f φ j) (supports_hodgeMass · f φ j) fun s _ _ => by simp only [hodgeMass, s.zeroMass, s.dualMass]) θ).level
    (mul E (hodgeJet f φ U)) (.prod (s := range (k + 1)) fun _ _ => .one) (fun _ m => .prod fun _ _ => shift_x (Chart.mem_sheets.1 m) (j + 1))
    (fun p o => by simp [eAt_hodge f φ j U o, mul_left_comm]) fun U' m p o => by
      rw [← value_sheet (Chart.mem_sheets.1 m) (E.part U' m)]
      simp [eAt_hodge f φ j U' o, hodgeJet_sheet f φ (Chart.mem_sheets.1 m), mul_left_comm]
  replace a := sum_comm.trans (sum_congr (s₁ := univ) rfl fun i _ => a i)
  simp only [sum_sub_distrib (s := univ), ← mul_sum univ] at a
  simp only [prod_const, card_range] at b
  refine Eq.trans (sum_congr rfl fun U' m => ?_) (sum_add_distrib.trans (congr($a + $b).trans ?_)) <;> rw [twice, powers_succ] <;> simp only [Kind.S, weightedDivisorKind, powers]
  · have s := Chart.mem_sheets.1 m
    rw [value_sheet s (supports_jump U' j), value_sheet s (E.part U' m), value_sheet s (supports_hodgeMass U' f φ j)]; ring
  · ring

variable {C : NNReal} {D : P → ℝ} (t : Tame D)

theorem hodge_eq (dv : M ∣ M') (clip : truncateDivisorAt U C D = weightedExceptionalDivisor U j (hodgeMass f φ)) {ψ : Fin (k + 1) → Test (Fin n) ℝ} (l : ∀ a, (ψ a).level ∣ M') :
    cls (hodgeFun U f φ j) * (weightedDivisorKind k P j).W M' U (prodTest ψ) + (restricted k C t (j + 1)).W M' U (prodTest ψ) =
      twice P j k (Θ U.box (prodTest ψ)) (hodgeJet f φ U) U + ∑ U' ∈ U.sheets (.sym M'), (singleStepPoly P U' j 0 (fun a => chartToAdeleGL U' • ψ a) * cls (hodgeFun U' f φ j) +
        cls (weightedExceptionalDivisor U' j (hodgeMass f φ)) * ∏ a, aCls P U' (j + 1) 0 (chartToAdeleGL U' • ψ a) - twice P j k (Θ U.box (prodTest ψ)) (hodgeJet f φ U) U') := by
  have e := (sum_congr rfl (f := fun U' => singleStepPoly P U' j 0 (fun a => chartToAdeleGL U' • ψ a) * cls (hodgeFun U' f φ j) +
    cls (weightedExceptionalDivisor U' j (hodgeMass f φ)) * ∏ a, aCls P U' (j + 1) 0 (chartToAdeleGL U' • ψ a) - twice P j k (Θ U.box (prodTest ψ)) (hodgeJet f φ U) U' -
    (cls (hodgeFun U f φ j) * (weightedDivisorKind k P j).V U' (chartTestFunction U' (prodTest ψ)) + (restricted k C t (j + 1)).V U' (chartTestFunction U' (prodTest ψ)))) fun U' m => ?_).trans
      (hodge_level (k := k) f φ j dv U (Θ U.box (prodTest ψ)))
  · rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← clip, Kind.S] at e
    rw [Kind.W, Kind.W, show (restricted k C t (j + 1)).D U = truncateDivisorAt U C D from rfl, show (restricted k C t (j + 1)).X U = xCls P U (j + 1) ^ (k + 1) from rfl]
    linear_combination -e
  have s := Chart.mem_sheets.1 m
  have lev (a) : (chartToAdeleGL U' • ψ a).level ∣ M' := level_act _ (l a)
  have q : chartTestFunction U' (prodTest ψ) = prodTest fun a => chartToAdeleGL U' • ψ a := chartTestFunction_prod (isLift_sheet m) l
  have θ : ∏ a, slopeOf (P := P) U' (chartToAdeleGL U' • ψ a) = value U' (Θ U.box (prodTest ψ)) := by
    rw [← label_prodTest, ← q, lab, pull_chartTestFunction s.clean (level_prodTest l), s.box]
  have a := mul_stepPoly2_eq_of_mem_avoid (cls_mem_avoid (E := timeOf P U') (δ := fun p => hodgeFun U' f φ j p - hodgeFun U f φ j p) fun p h o => Complex.ofReal_injective <| by
    simpa [xFun_sheet s (U'.mem_patch h) o] using hodgeFun_sheet f φ j s (U'.mem_patch h)) lev j
  have b := (Slant.prod (s := univ) fun a _ => slant_half U' (j + 1) (lev a)).congr (supports_hodgeMass U' f φ j) (supports_truncateDivisorAt U' C t) fun p o => by
    by_cases h : chain p ∈ U'.patch
    · rw [(parts_truncateDivisorAt dv U C t).eq_part s h o, clip]
      exact (parts_eAt dv j (supports_hodgeMass U f φ j) (supports_hodgeMass · f φ j) fun s _ _ => by simp only [hodgeMass, s.zeroMass, s.dualMass]).eq_part s h o
    · rw [(supports_hodgeMass U' f φ j).eq_zero (U'.E_of_notMem h _), (supports_truncateDivisorAt U' C t).eq_zero (U'.E_of_notMem h _)]
  rw [cls_sub (tame_hodgeFun U' f φ j) (tame_hodgeFun U f φ j), θ] at a
  rw [Fin.prod_const, θ] at b
  rw [q, Kind.V_prod _ _ lev, Kind.V_prod _ _ lev, θ]
  simp only [Kind.S, weightedDivisorKind, restricted, Pi.zero_apply]
  linear_combination a + b

end Grand.Series
