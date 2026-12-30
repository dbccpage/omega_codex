import Gln.GaussianModel.AllRanks.GeneratingSeries.ArchimedeanParts
import Gln.GaussianModel.AllRanks.Chart.Product

noncomputable section
namespace Grand.Series
open Limit Tube Label Ample Finset Filter Topology
variable {n k M : ℕ} [HasField n] {P ι : Type} [Setting n P] {N : Window} {j : ℤ} {R : ℝ}

theorem summable_of_support {E : Type} [NormedAddCommGroup E] {R S : ι → ℝ} {f : ι → E} (c : Counted S) (h : Negligible R f)
    (b : Bounded (fun i : {i // f i ≠ 0} => R i) (S ·)) : Summable fun i => ‖f i‖ :=
  (Subtype.val_injective (p := (f · ≠ 0)).summable_iff (by simp)).1 (((h.comp _).trans b).summable_norm (c.comp Subtype.val_injective))

def stepSize (x : ℤ × Index n N) : ℝ := max ((11 / 10) ^ x.1.natAbs) ((atlas n).box x.2.1).height

theorem bounded_exponent (m : ι → ℕ) : Bounded (fun i => (11 / 10) ^ m i) fun i => (m i : ℝ) := ((Bounded.const 10).mul .self).of_le fun i => by
  rw [Real.norm_natCast]; linarith [one_add_mul_sub_le_pow (a := (11 / 10 : ℝ)) (by norm_num) (m i)]

theorem counted_stepSize : Counted (stepSize (n := n) (N := N)) := by
  have : Counted fun j : ℤ => (j.natAbs : ℝ) := counted_nat.imp fun _ s => .of_nat_of_neg (by simpa using s) (by simpa using s)
  exact (this.mono (bounded_exponent _)).prod counted_index (Bounded.self.of_nonneg (fun _ => by positivity) fun _ => le_max_left ..)
    (Bounded.self.of_nonneg (fun _ => (Box.height_pos _).le) fun _ => le_max_right ..)

theorem isBounded_of (h : 3 ≤ N.size) {R : ι → ℝ} (x : ι → Index n N) (b : Bounded R fun i => ((atlas n).box (x i).1).height) :
    Chart.IsBounded R fun i => .of h (x i) := (Chart.isBounded_of h).reindex x b

theorem summable_steps {E : Type} [NormedAddCommGroup E] (h : 3 ≤ N.size) {τ : ℤ × Index n N → E} (neg : Negligible (fun x => (Chart.of h x.2).height) τ)
    (z : ∀ x, τ x ≠ 0 → (Chart.of h x.2).Adapted x.1) : Summable fun x => ‖τ x‖ :=
  summable_of_support counted_stepSize neg (((isBounded_of h _ .self).adapted fun x => z _ x.2).max .self)

theorem heightLE_move {B : AtomicBall n N} {a A : ℝ} (h : B.HeightLE R) (l : Real.exp (2 * |a|) ≤ A) : (B.move a).HeightLE (A * R) := by
  obtain ⟨f, rfl, h⟩ := h
  exact ⟨f.move a, (AtomicBall.move_ball ..).symm, (BallForms.coords_flow ..).symm ▸ h.flow (Real.exp_pos _) ((exp_le_abs a).1.trans l) ((exp_le_abs a).2.trans l)⟩

theorem stepOf_eq_zero {U : Chart n N} (h : ¬(U.Adapted j ∧ U.Adapted (j + 1))) (a B) : stepOf U j a B = 0 := by_contra fun ne => by
  obtain ⟨x, p, e, z⟩ := Datum.exists_of_sum_ne (left_ne_zero_of_mul ne)
  exact h (adapted_of_rise (U.box.mem_of_ne p.1 z) (by rw [rise, ← e]; exact right_ne_zero_of_mul ne))

theorem cls_halfAt_zero {χ : AtomicBall n N → ℝ} (h : ∀ B, χ B = 0) (φ) : cls (halfAt (P := P) χ φ) = 0 :=
  (cls_congr fun _ => by simp [halfAt, half, Chain.total, h]).trans (cls_zero (𝕜 := ℂ))

theorem basic_fixed (N : Window) (R j a) : Basic id (fun _ => N) fun _ => basicCut (n := n) N R j a := basic_basicCut (.const _) (.const R) (.const _) (.const _)

theorem basic_plateau (U : Chart n N) (R j a) : Basic id (fun _ => N) fun _ B => plateau N R B * stepOf U j a B :=
  ((exceptional_plateau (.const _) (.const R)).mul (basic_stepOf U j a).weight).basic

variable (P) in
def telescopingClass (j : ℤ) (s : Fin k → AtomicBall n N → ℝ) (χ : ℤ → Fin k → AtomicBall n N → ℝ) (Ψ : Test (Fin n × Fin k) ℂ) : Class P :=
  ∑ c, product P (fun c' => if c' = c then s c else χ (cutAt j c c') c') Ψ

variable [NeZero M] {Ψ : Test (Fin n × Fin (k + 1)) ℂ} {φ : Fin (k + 1) → Test (Fin n) ℝ} {a : Fin (k + 1) → ℝ} {ℓ : Fin 2 → ℕ}

section
variable {s : Fin (k + 1) → AtomicBall n (.sym M) → ℝ} {χ : ℤ → Fin (k + 1) → AtomicBall n (.sym M) → ℝ} (bs : ∀ c, Basic id (fun _ => .sym M) fun _ => s c)
  (bχ : ∀ j c, Basic id (fun _ => .sym M) fun _ => χ j c)
include bs

theorem lin_product : Lin M (product P s) := linearAt_product (M := fun _ => M) P bs 0

theorem product_prodTest (l : ∀ c, (φ c).level ∣ M) : product P s (prodTest φ) = ∏ c, cls (halfAt (s c) (φ c)) := by
  have := (Multi.prod (P := P) fun c => linearAt_halfAt (bs c)).extension_prod l
  unfold halfAt at this ⊢
  simpa only [cls_ofReal, product] using this

include bχ

theorem tele_lin (j) : Lin M (telescopingClass P j s χ) := .sum fun _ _ => lin_product fun _ => by split_ifs; exacts [bs _, bχ ..]

theorem tele_prodTest_eq_telescope (l : ∀ c, (φ c).level ∣ M) (j) :
    telescopingClass P j s χ (prodTest φ) = telescope j (fun c => cls (halfAt (s c) (φ c))) fun j c => cls (halfAt (χ j c) (φ c)) := sum_congr rfl fun c m => by
  rw [product_prodTest (fun _ => by split_ifs; exacts [bs _, bχ ..]) l, ← mul_prod_erase _ _ m]
  exact congrArg₂ _ (by simp) (prod_congr rfl fun _ m => by simp [ne_of_mem_erase m])

end

variable (P) in
def whole (M : ℕ) [NeZero M] (a : Fin k → ℝ) (R : ℝ) (j : ℤ) : Test (Fin n × Fin k) ℂ → Class P := product P fun c => basicCut (.sym M) R j (a c)

variable (P) in
def piece (U : Chart n N) (a : Fin k → ℝ) (R : ℝ) (j : ℤ) : Test (Fin n × Fin k) ℂ → Class P :=
  telescopingClass P j (fun c B => plateau N R B * stepOf U j (a c) B) fun j c => basicCut N R (clamp U j) (a c)

theorem whole_step (h : 3 ≤ (Window.sym M).size) (l : Ψ.level ∣ M) (small : ∀ c, Real.exp (2 * |a c|) ≤ (Window.sym M).size) {S}
    (le : 2 * ((Window.sym M).size * (2 * coverHeight n (.sym M) R)) ≤ S) (j) :
    whole P M a R (j + 1) Ψ - whole P M a R j Ψ = ∑ i ∈ indices n (.sym M) S, piece P (.of h i) a R j Ψ := by
  have b (j c) := basic_fixed (n := n) (.sym M) R j (a c)
  have s (i c) := basic_plateau (n := n) (.of h i) R j (a c)
  refine ((lin_product (b _)).sub (lin_product (b _))).ext (.sum fun i _ => tele_lin (s i) (fun _ => b _) j) (fun φ l => ?_) l
  have e (c) : cls (halfAt (P := P) (basicCut (.sym M) R (j + 1) (a c)) (φ c)) - cls (halfAt (basicCut (.sym M) R j (a c)) (φ c)) =
      ∑ i ∈ indices n (.sym M) S, cls (halfAt (fun B => plateau (.sym M) R B * stepOf (.of h i) j (a c) B) (φ c)) := by
    have f := fits_sym (l c)
    rw [← cls_sub (tame_halfAt (b ..) f) (tame_halfAt (b ..) f), ← cls_sum fun i _ => tame_halfAt (s i c) f]
    refine cls_congr fun p => ?_
    simp only [halfAt]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sum, ← half_sub_cut ((b ..).converges_half 0 p f) ((b ..).converges_half 0 p f)]
    refine congrArg _ (.trans (congrArg ((chain p).total _) (funext fun B => ?_)) (total_sum fun i _ => (s i c).converges_half 0 p f).2)
    simp only [basicCut_sub, stepOf, Chart.step, ← sum_mul, ← mul_sum, ← cover_eq_sum]
    by_cases z : plateau (.sym M) R B = 0
    · simp [z]
    · rw [cover_eq_one (heightLE_move (heightLE_of_plateau z) (small c)) le, one_mul, exactCut_zero, exactCut_zero]; rfl
  simp only [product_prodTest (b _) l, fun i => tele_prodTest_eq_telescope (P := P) (s i) (fun j => b (clamp (.of h i) j)) l]
  rw [← telescope_sub j fun j c => cls (halfAt (P := P) (basicCut (.sym M) R j (a c)) (φ c))]
  simp only [telescope, e, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_)
  by_cases A : (Chart.of h i).Adapted j ∧ (Chart.of h i).Adapted (j + 1)
  · exact congrArg _ (prod_congr rfl fun c' _ => by rw [clamp_eq (by unfold cutAt; split_ifs; exacts [A.2, A.1])])
  · rw [cls_halfAt_zero (by simp [stepOf_eq_zero A]), zero_mul, zero_mul]

variable [NeZero n]

theorem flux_prodTest_eq_telescope (U : Chart n (.sym M)) (l : ∀ c, (φ c).level ∣ M) (j a) :
    (weightedDivisorKind k P j).T U a (prodTest φ) = telescope j (fun c => cls (halfAt (stepOf U j (a c)) (φ c))) fun j c => cls (halfAt (cutOf U j (a c)) (φ c)) := Kind.T_prod _ U l a

theorem flux_eq_tele_stepOf_cutOf (U : Chart n (.sym M)) (l : Ψ.level ∣ M) (j a) : (weightedDivisorKind k P j).T U a Ψ = telescopingClass P j (fun c => stepOf U j (a c)) (fun j c => cutOf U j (a c)) Ψ :=
  ((weightedDivisorKind k P j).lin_T U a).ext (tele_lin (fun _ => basic_stepOf ..) (fun _ _ => basic_cutOf ..) j)
    (fun _ l => (flux_prodTest_eq_telescope U l j a).trans (tele_prodTest_eq_telescope (fun _ => basic_stepOf ..) (fun _ _ => basic_cutOf ..) l j).symm) l

theorem flux_eq_zero_of_not_adapted {U : Chart n (.sym M)} (A : ¬U.Adapted j) (l : Ψ.level ∣ M) (a) : (weightedDivisorKind k P j).T U a Ψ = 0 :=
  ((weightedDivisorKind k P j).lin_T U a).ext .zero (fun _ l => (flux_prodTest_eq_telescope U l j a).trans (sum_eq_zero fun _ _ =>
    mul_eq_zero_of_left (cls_halfAt_zero (stepOf_eq_zero (mt And.left A) _) _) _)) l

theorem mul_basicCut {U : Chart n (.sym M)} {D : P → ℂ} {a φ} (on : ∀ p, D p ≠ 0 → chain p ∈ U.patch) (le : U.height ≤ R)
    (small : Real.exp (2 * |a|) ≤ (Window.sym M).size) (l : φ.level ∣ M) (j) :
    cls D * cls (halfAt (basicCut (.sym M) R (clamp U j) a) φ) = cls D * aCls P U j a φ :=
  cls_mul_congr (tame_halfAt (basic_fixed ..) (fits_sym l)) (tame_halfAt (basic_cutOf ..) (fits_sym l)) fun p ne => by
    rw [halfAt_cut (on p ne) small, halfAt, InReach.half_eq ⟨((adapted_clamp U j).inReach le).1, small.trans size_le_reach⟩ (Chart.mem_reach (on p ne) le)]

theorem plateau_mul {U : Chart n N} {a} (le : U.height ≤ R) (small : Real.exp (2 * |a|) ≤ N.size) (j B) : plateau N R B * stepOf U j a B = stepOf U j a B := by
  by_cases z : stepOf U j a B = 0
  · rw [z, mul_zero]
  have := heightLE_move (a := -a) (U.box.heightLE_of_sum (left_ne_zero_of_mul z)) (by simpa only [abs_neg] using small)
  rw [AtomicBall.move_move, add_neg_cancel, AtomicBall.move_zero] at this
  have o := mul_le_mul (two_le_big R) (one_le_big N.size) zero_le_one (big_pos _).le
  have p := mul_le_mul (le.trans (le_big R)) (le_big N.size) (by positivity) (big_pos _).le
  rw [plateau_eq_one (this.mono (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ NeZero.one_le)))), one_mul]

theorem mem_patch_of_stepOf {U : Chart n N} {a φ} (p : P) (ne : halfAt (stepOf U j a) φ p ≠ 0) : chain p ∈ U.patch := by_contra fun m => ne <| by
  have z (t) (time : t ∈ (chain p).times N.mod) : U.ω (((chain p).ball N t).move a) = 0 := by
    rw [move_ball_eq]
    exact by_contra fun z => (Chart.exists_meets ((move_mem_times a).2 time) z).elim fun _ k => m k.patch
  rw [halfAt, half, total_congr (W' := 0) (by simp [stepOf_origin]) fun t time => by simp [stepOf, Chart.step, z t time]]
  simp [Chain.total]

theorem piece_eq {U : Chart n (.sym M)} (le : U.height ≤ R) (l : Ψ.level ∣ M) (small : ∀ c, Real.exp (2 * |a c|) ≤ (Window.sym M).size) (j) :
    piece P U a R j Ψ = (weightedDivisorKind k P j).T U a Ψ := by
  have b (j c) := basic_fixed (n := n) (.sym M) R (clamp U j) (a c)
  have s (c) := basic_plateau U R j (a c)
  refine (tele_lin s b j).ext ((weightedDivisorKind k P j).lin_T U a) (fun φ l => ?_) l
  rw [tele_prodTest_eq_telescope s b l, flux_prodTest_eq_telescope U l]
  simp only [plateau_mul le (small _)]
  exact sum_congr rfl fun c _ => mul_prod_congr fun c' _ => mul_basicCut mem_patch_of_stepOf le (small c') (l c') _

variable (h : 3 ≤ (Window.sym M).size) (adm : Admissible ℓ Ψ) (l : Ψ.level ∣ M) (small : ∀ c, Real.exp (2 * |a c|) ≤ (Window.sym M).size)
include adm l small

theorem negligible_tele_basicCut {R : ι → ℝ} (x : ι → ℤ × Index n (.sym M)) (R0 : ∀ i, 0 ≤ R i) (b : Bounded R fun i => (Chart.of h (x i).2).height)
    (far : Bounded (fun i => (Chart.of h (x i).2).height) R) {s : Fin (k + 1) → ι → AtomicBall n (.sym M) → ℝ} (bs : ∀ c, Basic R (fun _ => .sym M) (s c))
    (on : ∀ c i B, s c i B ≠ 0 → (Chart.of h (x i).2).ω (B.move (a c)) ≠ 0) :
    Negligible R fun i => telescopingClass P (x i).1 (s · i) (fun j c => basicCut (.sym M) (R i) (clamp (.of h (x i).2) j) (a c)) Ψ := .sum fun c _ => by
  refine negligible_chart P (S := R) (A := 2 * (Window.sym M).size ^ (n + 1)) (three := h) (U := (x · |>.2))
    (χ := fun c' i => if c' = c then s c i else basicCut _ (R i) (clamp (.of h (x i).2) (cutAt (x i).1 c c')) (a c'))
    adm l (fun c' => ?_) (fun c' i => ?_) .self R0 (fun _ => rfl) (fun i => ⟨c, a c, by simpa using on c i⟩) far <;> split_ifs
  · exact bs c
  · exact basic_basicCut (.const _) .self (bounded_clamp (isBounded_of h _ b) _) (.const _)
  · exact falls_chart (NeZero.ne n) (small c) (on c i)
  have A := adapted_clamp (.of h (x i).2) (cutAt (x i).1 c c')
  have t : (3 / 2 : ℝ) ≤ (Window.sym M).size := le_trans (by norm_num) (Nat.cast_le.2 h)
  have := (Chart.of h (x i).2).density_pos
  exact falls_basicCut (NeZero.ne n) le_reach (small c') (A.1.trans (by gcongr)) (A.2.trans (by gcongr))

variable (P) in
theorem negligible_height_flux : Negligible (fun x : ℤ × Index n (.sym M) => (Chart.of h x.2).height) fun x => (weightedDivisorKind k P x.1).T (.of h x.2) a Ψ :=
  (negligible_tele_basicCut h adm l small id (fun _ => (Box.height_pos _).le) .self .self
    (fun c => (exceptional_stepOf (isBounded_of h _ .self) Prod.fst (.const (Real.exp (2 * |a c|)))).basic) fun _ _ _ => left_ne_zero_of_mul).congr
      fun _ => (flux_eq_tele_stepOf_cutOf _ l ..).symm

variable (P) in
theorem tendsto_whole {j : ℕ → ℤ} (e : ∀ m, (j m).natAbs = m) : Tendsto (fun m => whole P M a ((11 / 10) ^ m) (j m) Ψ) atTop (𝓝 0) := by
  have o (m) : (11 / 10 : ℝ) ^ j m ≤ (Window.sym M).size * (11 / 10) ^ j m := le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 NeZero.one_le)
  have far : Bounded (fun m => max ((11 / 10 : ℝ) ^ j m) ((11 / 10) ^ j m)⁻¹) fun m => (11 / 10 : ℝ) ^ m :=
    Bounded.self.of_nonneg (fun _ => by positivity) fun m => by rcases Int.natAbs_eq_iff.1 (e m) with e | e <;> simp [e]
  have := negligible_ends P (R := fun m : ℕ => (11 / 10) ^ m) (S := fun m : ℕ => (11 / 10) ^ m) (Δ := fun m => (11 / 10) ^ j m)
    (χ := fun c m => basicCut (.sym M) ((11 / 10) ^ m) (j m) (a c)) adm l
    (fun c => basic_basicCut (.const _) .self (by simpa only [e] using Bounded.self) (.const (Real.exp (2 * |a c|))))
    (fun c m => falls_basicCut (NeZero.ne n) le_reach (small c) (o m) (o m)) .self (fun _ => by positivity) (fun _ => by positivity) far
  exact this.tendsto (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem hasSum_weightedDivisorKind_of_tendsto {p : ℤ → Class P} {C} (b : ∀ j, ‖p j‖ ≤ C) {S}
    (t : Tendsto (fun m : ℕ => ∑ j ∈ Ico (-m : ℤ) m, p j * (whole P M a ((11 / 10) ^ m) (j + 1) Ψ - whole P M a ((11 / 10) ^ m) j Ψ)) atTop (𝓝 S)) :
    HasSum (fun x : ℤ × Index n (.sym M) => p x.1 * (weightedDivisorKind k P x.1).T (.of h x.2) a Ψ) S := by
  have neg := negligible_height_flux P h adm l small
  have top := tendsto_pow_atTop_atTop_of_one_lt (r := (11 / 10 : ℝ)) (by norm_num)
  have sum := (((summable_steps h neg fun _ => not_imp_comm.1 (flux_eq_zero_of_not_adapted · l a)).mul_left C).of_norm_bounded fun x => norm_mul_le_of_le (b x.1) le_rfl).hasSum
  obtain ⟨H, bH, lH, top'⟩ : ∃ H : ℕ → ℝ, Bounded (fun m : ℕ => (11 / 10) ^ m) H ∧ (∀ m, 2 * ((Window.sym M).size * (2 * coverHeight n (.sym M) ((11 / 10) ^ m))) ≤ H m) ∧
      Tendsto H atTop atTop := ⟨_, ((Bounded.const _).mul ((Bounded.const _).mul ((Bounded.const _).mul (bounded_coverHeight (.const _) .self)))).max .self,
    fun _ => le_max_left .., tendsto_atTop_mono (fun _ => le_max_right ..) top⟩
  let s (m : ℕ) := Ico (-m : ℤ) m ×ˢ indices n (.sym M) (H m)
  have all : Tendsto s atTop atTop := tendsto_atTop.2 fun u => (eventually_all_finset u).2 fun x _ => by
    filter_upwards [eventually_gt_atTop x.1.natAbs, top'.eventually_ge_atTop (Chart.of h x.2).height] with m _ o
    exact mem_product.2 ⟨mem_Ico.2 (by omega), mem_indices.2 o⟩
  have err : Negligible (fun x : Σ m, s m => (11 / 10) ^ x.1) fun x => (weightedDivisorKind k P x.2.1.1).T (.of h x.2.1.2) a Ψ - piece P (.of h x.2.1.2) a ((11 / 10) ^ x.1) x.2.1.1 Ψ := by
    refine .by_cases (fun x => (Chart.of h x.2.1.2).height ≤ (11 / 10) ^ x.1) (Negligible.zero.congr fun x => by rw [piece_eq x.2 l small, sub_self]) ?_
    set I := {x : Σ m, s m // ¬(Chart.of h x.2.1.2).height ≤ (11 / 10) ^ x.1}
    have far : Bounded (fun x : I => (Chart.of h x.1.2.1.2).height) fun x => (11 / 10 : ℝ) ^ x.1.1 := Bounded.self.of_nonneg (fun _ => by positivity) fun x => (not_le.1 x.2).le
    have near : Bounded (fun x : I => (11 / 10) ^ x.1.1) fun x => (Chart.of h x.1.2.1.2).height :=
      (bH.comp _).of_nonneg (fun _ => (Box.height_pos _).le) fun x => mem_indices.1 (mem_product.1 x.1.2.2).2
    exact ((neg.comp _).trans far).sub <| negligible_tele_basicCut h adm l small (fun x : I => x.1.2.1) (fun _ => by positivity) near far
      (fun c => ((exceptional_plateau (.const _) .self).mul (exceptional_stepOf (isBounded_of h _ near) _ (.const (Real.exp (2 * |a c|)))).weight).basic)
      fun _ _ _ z => left_ne_zero_of_mul (right_ne_zero_of_mul z)
  replace err := Negligible.sum_finset (R := fun m : ℕ => (11 / 10) ^ m) (s := s)
    (f := fun m x => p x.1 * ((weightedDivisorKind k P x.1).T (.of h x.2) a Ψ - piece P (.of h x.2) a ((11 / 10) ^ m) x.1 Ψ))
    ((((bounded_exponent id).add (bounded_exponent id)).mul (bounded_indices (n := n) (N := fun _ => .sym M) (.const _) bH)).congr fun m => by simp [s, Int.toNat_add])
    (err.of_le_mul (.const C) fun x => (norm_mul_le_of_le ((b _).trans (le_abs_self C)) le_rfl).trans (mul_comm ..).le)
  convert sum
  refine tendsto_nhds_unique (add_zero S ▸ (t.add (err.tendsto top)).congr fun m => ?_) (sum.comp all)
  simp only [whole_step h l small (lH m), Function.comp_apply, s, sum_product, mul_sum, ← sum_add_distrib, ← mul_add, add_sub_cancel]

omit adm l small in
theorem sum_Ico_steps {A : Type} [AddCommGroup A] (f : ℤ → A) {i j : ℤ} (o : i ≤ j) : ∑ j ∈ Ico i j, (f (j + 1) - f j) = f j - f i := by
  induction j, o using Int.leInduction with
  | base => simp
  | succ j o ih => rw [← insert_Ico_right_eq_Ico_add_one o, sum_insert (by simp), ih, sub_add_sub_cancel]

variable (P) in
theorem hasSum_weightedDivisorKind_zero : HasSum (fun x : ℤ × Index n (.sym M) => (weightedDivisorKind k P x.1).T (.of h x.2) a Ψ) 0 := by
  simpa using hasSum_weightedDivisorKind_of_tendsto h adm l small (p := fun _ => (1 : Class P)) (fun _ => le_rfl) <|
    ((tendsto_whole P adm l small Int.natAbs_natCast).sub (tendsto_whole P adm l small (j := fun m => -m) (by simp))).congr fun m => by
      simp only [one_mul, sum_Ico_steps (whole P M a ((11 / 10) ^ m) · Ψ) (show (-m : ℤ) ≤ m by omega)]

theorem hasSum_restricted {U : Chart n (.sym M)} (A : U.Adapted j) (C) {D : P → ℝ} (t : Tame D) :
    HasSum (fun x : ℤ × Index n (.sym M) => (if x.1 < j then cls (truncateDivisorAt U C D) else 0) * (weightedDivisorKind k P x.1).T (.of h x.2) a Ψ) ((restricted k C t j).T U a Ψ) := by
  refine hasSum_weightedDivisorKind_of_tendsto h adm l small (p := fun i => if i < j then cls (truncateDivisorAt U C D) else 0) (C := ‖cls (truncateDivisorAt U C D)‖) (fun _ => by split_ifs <;> simp) ?_
  have := ((tendsto_whole P adm l small (j := fun m => -m) (by simp)).const_mul (cls (truncateDivisorAt U C D))).const_sub ((restricted k C t j).T U a Ψ)
  rw [mul_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop j.natAbs, (tendsto_pow_atTop_atTop_of_one_lt (r := (11 / 10 : ℝ)) (by norm_num)).eventually_ge_atTop U.height] with m _ o
  simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
  rw [Ico_filter_lt, min_eq_right (by omega), sum_Ico_steps (whole P M a _ · Ψ) (by omega), mul_sub, sub_left_inj]
  refine ((restricted k C t j).lin_T U a).ext ((lin_product fun _ => basic_fixed ..).mul_left _) (fun φ l => (Kind.T_prod _ U l a).trans ?_) l
  rw [product_prodTest (fun _ => basic_fixed ..) l]
  exact mul_prod_congr fun c _ => by rw [← mul_basicCut (fun p ne => U.mem_patch (mt (supports_truncateDivisorAt U C t).eq_zero ne)) o (small c) (l c), clamp_eq A]

end Grand.Series
