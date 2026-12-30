import Gln.GaussianModel.AllRanks.Heights.FarCycle.Variety
import Gln.GaussianModel.AllRanks.ShtukaField.FarValues
import Gln.GaussianModel.AllRanks.Heights.FarCycle.GenericDirections
import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycles

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Far Lower Finset 𝔸
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {N m : ℕ} [HasField N] [rank : Fact (frank N = m + 1)] {κ : Type} [Finite κ]

variable (N) in
def side (r : ℝ) : ℝ := r ^ (N : ℝ)⁻¹

theorem side_pow {r : ℝ} (p : 0 < r) : side N r ^ N = r := Real.rpow_inv_natCast_pow p.le (HasField.pos N).ne'

omit [HasField N] in
theorem one_le_side {r : ℝ} (p : 1 ≤ r) : 1 ≤ side N r := Real.one_le_rpow p (by positivity)

theorem tendsto_side : Tendsto (side N) atTop atTop := tendsto_rpow_atTop (by simpa using HasField.pos N)

theorem eventually_of_densities {P : ℝ → Prop} (h : ∀ d : Densities, ∀ᶠ n in d.𝒰, P (d.r n)) : ∀ᶠ r in atTop, P r := by_contra fun n => by
  obtain ⟨r, t, a⟩ := exists_seq_forall_of_frequently ((not_eventually.1 n).and_eventually (eventually_ge_atTop 1))
  obtain ⟨n, p⟩ := (h ⟨_, Nat.hyperfilter_le_atTop, r, fun n => (a n).2, t.mono_left Nat.hyperfilter_le_atTop⟩).exists
  exact (a n).1 p

namespace Base
variable (C : Base W (embeddingInAlgebraicClosure₂ N) (Fin m)) (i : Fin m) (g : GL (Fin N) 𝔸)

def coeff : SitedFieldEmbedding (Const L) C.Φ := C.const.comp (constants L).incl

theorem comp_coeff : ((C.limit i).toUProd.comp (C.emb i)).comp C.coeff = .ulim (C.𝒱 i) fun _ => (constants L).incl :=
  SitedFieldEmbedding.ext fun _ _ _ => (C.limit i).to_iff.1 (C.to_const _ i)

variable [NeZero m]

theorem exists_model (w l) : C.IsFun fun k => (C.point g k).model W w l :=
  ⟨_, ((Rep.const (((levels W).frame (w * density g)).polys Unit (l.2 / w))).inf (.finsetInf (s := vectors g l.1) fun t _ =>
    C.rep_kernel (form (clearedCoords N m t)) (mul_pos w.2 (density_pos g)) (l.1 (address g t) / (w * density g)))).congr fun i => by
      filter_upwards [C.eventually_injOn i g (vectors g l.1).finite_toSet, (vectors g l.1).eventually_all.2 fun t _ => C.ev_form i (clearedCoords N m t)] with k inj e
      refine ((Acts.model_eq_finsetInf _ (by simp) fun _ a _ b n => distinct_adm.2 (inj.ne a b n)).trans (congrArg _ (inf_congr rfl fun t m => ?_))).symm
      rw [e t m, site_point]; rfl⟩

def model : FarModel C.Φ N := fun w l => (C.exists_model g w l).choose

theorem emb_model (w l) : (C.limit i).toUProd.comp (C.emb i) (C.model g w l) = ulim (C.𝒱 i) fun k => (C.point g k).model W w l :=
  (C.limit i).to_iff.1 ((C.exists_model g w l).choose_spec i)

variable {g} in
theorem value_model (lin : g ∈ linearGL N) (t : FarTest L N) : t.value C.coeff (C.model g) = leastCount W t g := by
  rw [← t.value_map _ _ ((C.limit 0).toUProd.comp (C.emb 0)), comp_coeff]
  simp only [emb_model]
  exact tendsto_nhds_unique (t.tendsto_value (C.𝒱 0) _ fun k => (C.point g k).model W) (C.tendsto_least 0 lin t)

theorem tendsto_gap {y} {Y : C.Φ.Sub κ} (h : (C.limit i).To y (C.emb i Y)) (e : FarFormula L N κ) :
    Tendsto (fun k => e.gap (constants L).incl ((C.point g k).model W) (y k)) (C.𝒱 i) (𝓝 (e.gap C.coeff (C.model g) Y)) := by
  rw [← e.gap_emb _ _ _ ((C.limit i).toUProd.comp (C.emb i)), comp_coeff, show (C.limit i).toUProd.comp (C.emb i) Y = _ from (C.limit i).to_iff.1 h]
  simp only [emb_model]
  exact e.tendsto_gap (C.𝒱 i) _ (fun k => (C.point g k).model W) y

theorem model_act (h) : (C.model g).act h = C.model (h⁻¹ * g) := funext₂ fun w l =>
  Rep.unique (C.exists_model g _ _).choose_spec <| (C.exists_model _ w l).choose_spec.congr fun _ => .of_forall fun k =>
    (congrFun₂ (FarPoint.model_act W (C.point g k) h) w l).symm

def modelAt (r : ℝ) : FarModel C.Φ N := C.model (shrink _ (side N r))

theorem isGeneric (d : Densities) : IsGeneric W (.ulim d.𝒰 fun _ => C.coeff) fun w l => ulim d.𝒰 fun n => C.modelAt (d.r n) w l :=
  isGeneric_ultralimit fun t => by simpa only [modelAt, C.value_model (shrink_mem _)] using! (tendsto_leastCount W t).comp (tendsto_shrink_stableRecedingFilter.comp (tendsto_side.comp d.tendsto))

variable [HasCopies L] (A : (Sht W N).Sub κ)

theorem exists_val : ∃ Y : ℝ → C.Φ.Sub κ, (Sht.consts W _ A → ∀ r, C.k (Y r)) ∧ ∀ d, (C.isGeneric d).emb A = ulim d.𝒰 (Y <| d.r ·) := by
  by_cases c : Sht.consts W _ A
  · obtain ⟨X, -, rfl⟩ := c
    exact ⟨fun _ => C.coeff X, fun _ _ => ⟨_, trivial, rfl⟩, fun d => (C.isGeneric d).emb_const X⟩
  choose e small using fun j : ℕ => Sht.exists_gap_lt A (ε := 1 / 2 ^ j) (by positivity)
  choose V _ near using fun j r => (e j).exists_invariant C.coeff (C.modelAt r)
  have close (d : Densities) (j) : dist ((C.isGeneric d).emb A) (ulim d.𝒰 (V j <| d.r ·)) < 5 / 2 ^ j := by
    have v (t : FarTest L N) := t.tendsto_value d.𝒰 (fun _ => C.coeff) (C.modelAt <| d.r ·)
    have r (e : FarFormula L N κ) : Tendsto (fun n => e.rank C.coeff (C.modelAt (d.r n))) d.𝒰
      (𝓝 (e.rank (.ulim d.𝒰 fun _ => C.coeff) fun w l => ulim d.𝒰 fun n => C.modelAt (d.r n) w l)) := ((v _).sub (v _)).add_const _
    have a := le_of_tendsto_of_tendsto' ((e j).tendsto_gap d.𝒰 (fun _ => C.coeff) (C.modelAt <| d.r ·) (V j <| d.r ·))
      ((((r _).add (r _)).sub ((r _).const_mul 2)).const_mul 2) fun _ => near ..
    replace a := a.trans (mul_le_mul_of_nonneg_left ((e j).apart_le_gap (e j) _ _ ((C.isGeneric d).emb A)) zero_le_two)
    replace a := ((e j).dist_le_gap _ _ ((C.isGeneric d).emb A) _).trans (add_le_add le_rfl a)
    rw [(C.isGeneric d).gap_emb] at a
    rw [← mul_one_div]; linarith [small j]
  obtain ⟨Y, -, lim⟩ := exists_stopped V (C := 15) (by simp) fun j => eventually_of_densities fun d => (tendsto_dist_ultralimit d.𝒰 _ _).eventually_le_const
    ((dist_triangle_left ..).trans_lt ((add_lt_add (close d j) (close d (j + 1))).trans_eq (by ring)))
  exact ⟨Y, (c · |>.elim), fun d => dist_le_zero.1 <| ge_of_tendsto' ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (20 : ℝ)) fun j =>
    (dist_triangle ..).trans ((add_le_add (close d j).le (le_of_tendsto (tendsto_dist_ultralimit d.𝒰 _ _) (d.tendsto.eventually (lim j)))).trans_eq (by ring))⟩

def val : ℝ → C.Φ.Sub κ := (C.exists_val A).choose

theorem emb_val (d) : (C.isGeneric d).emb A = ulim d.𝒰 (C.val A <| d.r ·) := (C.exists_val A).choose_spec.2 d

theorem tendsto_gap_val (e : FarFormula L N κ) : Tendsto (fun r => e.gap C.coeff (C.modelAt r) (C.val A r)) atTop (𝓝 (Sht.gap A e)) := fun U h =>
  eventually_of_densities fun d => e.tendsto_gap d.𝒰 _ (C.modelAt <| d.r ·) (C.val A <| d.r ·) (by rwa [← emb_val, (C.isGeneric d).gap_emb])

theorem tendsto_val_act {R : ℝ} (p : 0 < R) : Tendsto (fun r => dist (C.val (Sht.act W (shrink _ R)⁻¹ A) r) (C.val A (R ^ N * r))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨e, l⟩ := Sht.exists_gap_lt A (half_pos pos)
  filter_upwards [eventually_ge_atTop 1, ((C.tendsto_gap_val A e).comp (tendsto_id.const_mul_atTop (pow_pos p N))).eventually_lt_const l,
    (C.tendsto_gap_val (Sht.act W (shrink _ R)⁻¹ A) (e.act (shrink _ R)⁻¹)).eventually_lt_const (by rwa [Sht.gap_act _ (inv_mem (shrink_mem R))])] with r one a b
  rw [e.gap_act, modelAt, model_act, inv_inv, ← shrink_mul p.ne' (one_pos.trans_le (one_le_side one)).ne',
    show R * side N r = side N (R ^ N * r) by rw [side, side, Real.mul_rpow (by positivity) (by linarith), Real.pow_rpow_inv_natCast p.le (HasField.pos N).ne']] at b
  simpa using (e.dist_le_gap _ _ _ _).trans_lt (add_lt_add b a)

@[reducible] def cycle : Cycle (Sht.consts W N) (Fin m) where
  Φ := C.Φ
  V := C.variety
  top := rfl
  val r _ _ A := C.val A r
  const r h := (C.exists_val _).choose_spec.1 h r
  emb d := ⟨_, fun A => C.emb_val A d⟩

end Base
end Grand.FarCycle
