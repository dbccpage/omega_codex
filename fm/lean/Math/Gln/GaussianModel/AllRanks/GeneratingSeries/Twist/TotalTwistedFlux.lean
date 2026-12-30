import Gln.GaussianModel.AllRanks.GeneratingSeries.TotalFlux
import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.TwistedWeights

noncomputable section

namespace Grand.Series.Twist
open Limit Tube Label Ample Finset Filter Topology

variable {n k M : ℕ} {P ι : Type} {N N' : Window} {j : ℤ} {R K : ℝ}

namespace Partner
variable {c : P → Chain n} {σ : Partner c N N'} {S Δ A : ℝ}

theorem FactorLE.pos (l : σ.FactorLE K) : 0 < K := (σ.factor_pos 0).trans_le (l 0).1

theorem falls_cut [NeZero n] (l : σ.FactorLE K) (u : 2 * K * (11 / 10) ^ j ≤ A * Δ) (v : 2 * K * Δ ≤ A * (11 / 10) ^ j) (o : 0 ≤ A) : Falls R Δ A (σ.cut R j) where
  upper {B} z s := by
    have := not_le.1 (mt (stepAt_eq_zero (k := j) (Δ := σ.factor B * B.density)) fun e => z (by simp [cut, exact, e, plateau_eq_cut (.inl (s.mono le_reach))]))
    nlinarith [mul_le_mul_of_nonneg_right (l B).2 B.density_nonneg, mul_lt_mul_of_pos_left this l.pos, mul_pos l.pos (by positivity : (0 : ℝ) < (11 / 10) ^ j)]
  lower {B} z s b := by
    have := not_le.1 (mt (stepAt_eq_one (k := j) (Δ := σ.factor B * B.density)) fun e => z (by
      rw [cut_origin]; simp [cut, exact, e, cut_of_spaced (s.mono le_reach) (b.mono le_reach)]))
    have : (11 / 10) ^ j ≤ 2 * K * B.density := by linarith [mul_le_mul_of_nonneg_right (l B).1 B.density_nonneg, (by positivity : (0 : ℝ) < (11 / 10) ^ j)]
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left this o]) l.pos

theorem near_of_bit (l : σ.FactorLE K) {U V B} (z : σ.bit R j U V B ≠ 0) : (11 / 10) ^ (j + 1) ≤ 2 * K * V.density ∧ V.density ≤ 2 * K * (11 / 10) ^ j := by
  obtain ⟨x, p, rfl, w⟩ := Datum.exists_of_sum_ne (show V.datum.sum (fun x => V.box.ω x * σ.coef U V x) B ≠ 0 from left_ne_zero_of_mul (b := σ.cut R (j + 1) B - σ.cut R j B) z)
  obtain ⟨a, b⟩ := Chart.density_near (V.box.mem_of_ne p.1 (left_ne_zero_of_mul w))
  generalize V.datum.ball x = B at *
  rw [bit, cut_sub] at z
  replace z := sub_ne_zero.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z))
  have e : (11 / 10 : ℝ) ^ (j + 1) = (11 / 10) ^ j * (11 / 10) := zpow_add_one₀ (by norm_num) j
  have o : (0 : ℝ) < (11 / 10) ^ j := by positivity
  have u : 25 / 26 * (11 / 10) ^ j < σ.factor B * B.density := not_le.1 fun h => z ((stepAt_eq_one (by linarith)).trans (stepAt_eq_one h).symm)
  have v : σ.factor B * B.density < 6 / 5 * (11 / 10) ^ j := not_le.1 fun h => z ((stepAt_eq_zero (by linarith)).trans (stepAt_eq_zero (by linarith)).symm)
  constructor
  · linarith [mul_le_mul_of_nonneg_right (l B).1 B.density_nonneg, mul_le_mul_of_nonneg_left a l.pos.le]
  · linarith [mul_le_mul_of_nonneg_right (l B).2 B.density_nonneg, mul_lt_mul_of_pos_left v l.pos, V.density_pos]

end Partner

variable [HasField n] [Setting n P] [NeZero M] (σ : Fin (k + 1) → Partner (chain : P → Chain n) N (.sym M)) (h' : 3 ≤ (Window.sym M).size)
  {Ψ : Test (Fin n × Fin (k + 1)) ℂ} {φ : Fin (k + 1) → Test (Fin n) ℝ} {ℓ : Fin 2 → ℕ}

theorem Partner.half_step (σ : Partner (chain : P → Chain n) N (.sym M)) {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) (R j U) (p : P) :
    (Converges (chain p) _ fun B => σ.step h' R j U B * B.mass φ) ∧ halfAt (σ.step h' R j U) φ p = ∑ i ∈ σ.near U, halfAt (σ.bit R j U (.of h' i)) φ p := by
  simpa only [halfAt, half, Partner.step, sum_mul, ← Complex.ofReal_sum, Complex.ofReal_inj] using
    total_sum (s := σ.near U) fun i _ => (σ.basic_pair R j U (.of h' i)).converges_half 0 p (fits_sym l)

theorem Partner.tame_step (σ : Partner (chain : P → Chain n) N (.sym M)) {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) (R j U) : Tame (halfAt (P := P) (σ.step h' R j U) φ) := by
  rw [funext fun p => (σ.half_step h' l R j U p).2]
  exact .sum fun i _ => tame_halfAt (σ.basic_pair ..) (fits_sym l)

def whole (R : ℝ) (j : ℤ) : Test (Fin n × Fin (k + 1)) ℂ → Class P := product P fun c => (σ c).cut R j

def piece (R : ℝ) (j : ℤ) (U : Chart n N) (Ψ : Test (Fin n × Fin (k + 1)) ℂ) : Class P :=
  ∑ c, ∑ i ∈ (σ c).near U, product P (fun c' => if c' = c then (σ c).bit R j U (.of h' i) else (σ c').cut R (cutAt j c c')) Ψ

theorem lin_whole (R j) : Lin M (whole σ R j) := lin_product fun c => (σ c).basic_fixed R j

theorem lin_piece (R j U) : Lin M (piece σ h' R j U) :=
  .sum fun _ _ => .sum fun _ _ => lin_product fun _ => by split_ifs; exacts [Partner.basic_pair .., Partner.basic_fixed ..]

theorem whole_prodTest (l : ∀ c, (φ c).level ∣ M) (R j) : whole σ R j (prodTest φ) = ∏ c, cls (halfAt ((σ c).cut R j) (φ c)) :=
  product_prodTest (fun c => (σ c).basic_fixed R j) l

theorem piece_prodTest (l : ∀ c, (φ c).level ∣ M) (R j U) : piece σ h' R j U (prodTest φ) =
    telescope j (fun c => cls (halfAt ((σ c).step h' R j U) (φ c))) fun j c => cls (halfAt ((σ c).cut R j) (φ c)) := sum_congr rfl fun c m => by
  dsimp only
  rw [funext fun p => ((σ c).half_step h' (l c) R j U p).2, cls_sum fun i _ => tame_halfAt (Partner.basic_pair ..) (fits_sym (l c)), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [product_prodTest (fun _ => by split_ifs; exacts [Partner.basic_pair .., Partner.basic_fixed ..]) l, ← mul_prod_erase _ _ m]
  exact congrArg₂ _ (by simp) (prod_congr rfl fun _ m => by simp [ne_of_mem_erase m])

theorem product_eq_zero_of_bit_eq_zero {c U V} (z : ∀ B, (σ c).bit R j U V B = 0) (l : Ψ.level ∣ M) :
    product P (fun c' => if c' = c then (σ c).bit R j U V else (σ c').cut R (cutAt j c c')) Ψ = 0 := by
  have b (c') : Basic id (fun _ => .sym M) fun _ => if c' = c then (σ c).bit R j U V else (σ c').cut R (cutAt j c c') := by
    split_ifs; exacts [Partner.basic_pair .., Partner.basic_fixed ..]
  exact (lin_product b).ext .zero (fun φ l => (product_prodTest b l).trans (prod_eq_zero (mem_univ c) (cls_halfAt_zero (by simpa using z) _))) l

variable [NeZero n] (h : 3 ≤ N.size)

theorem whole_step (l : Ψ.level ∣ M) : Beyond fun R S => ∀ j, whole σ R (j + 1) Ψ - whole σ R j Ψ = ∑ i ∈ indices n N S, piece σ h' R j (.of h i) Ψ := by
  filter_upwards [eventually_all.2 fun c => (σ c).beyond_step h' h] with C st R S le j
  refine ((lin_whole ..).sub (lin_whole ..)).ext (.sum fun i _ => lin_piece ..) (fun φ l => ?_) l
  have e (c) : cls (halfAt (P := P) ((σ c).cut R (j + 1)) (φ c)) - cls (halfAt ((σ c).cut R j) (φ c)) =
      ∑ i ∈ indices n N S, cls (halfAt ((σ c).step h' R j (.of h i)) (φ c)) := by
    have f := fits_sym (l c)
    have b := (σ c).basic_fixed R
    rw [← cls_sub (tame_halfAt (b _) f) (tame_halfAt (b _) f), ← cls_sum fun i _ => (σ c).tame_step h' (l c) R j _]
    refine cls_congr fun p => ?_
    simp only [halfAt]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sum, ← half_sub_cut ((b _).converges_half 0 p f) ((b _).converges_half 0 p f)]
    refine congrArg _ (.trans (total_congr ?_ fun t m => ?_) (total_sum fun i _ => ((σ c).half_step h' (l c) R j (.of h i) p).1).2)
    · simp [Partner.cut_origin, Partner.step_origin]
    · simp only [st c R S le j p t m, sum_mul]
  simp only [whole_prodTest σ l, piece_prodTest σ h' l]
  rw [← telescope_sub j fun j c => cls (halfAt (P := P) ((σ c).cut R j) (φ c))]
  simp only [telescope, e, sum_mul]
  exact sum_comm

variable (adm : Admissible ℓ Ψ) (l : Ψ.level ∣ M)
include adm l

theorem negligible_bit {R : ι → ℝ} (j : ι → ℤ) {U : ι → Chart n N} (x : ι → Index n (.sym M)) (R0 : ∀ i, 0 ≤ R i) (u : Chart.IsBounded R U)
    (b : Bounded R fun i => (Chart.of h' (x i)).height) (far : Bounded (fun i => (Chart.of h' (x i)).height) R) (c)
    (ne : ∀ i, ∃ B, (σ c).bit (R i) (j i) (U i) (.of h' (x i)) B ≠ 0) :
    Negligible R fun i => product P (fun c' => if c' = c then (σ c).bit (R i) (j i) (U i) (.of h' (x i)) else (σ c').cut (R i) (cutAt (j i) c c')) Ψ := by
  obtain ⟨K, le, one⟩ := ((eventually_all.2 fun c => (σ c).eventually_factorLE).and (eventually_ge_atTop 1)).exists
  have v := isBounded_of h' x b
  have near (i c') : (11 / 10) ^ cutAt (j i) c c' ≤ 2 * K * (Chart.of h' (x i)).density ∧ (Chart.of h' (x i)).density ≤ 2 * K * (11 / 10) ^ cutAt (j i) c c' := by
    refine (Partner.near_of_bit (le c) (ne i).choose_spec).imp (le_trans ?_) (le_trans' ?_) <;> gcongr <;> first | norm_num; done | (unfold cutAt; omega)
  have hj (c') : Bounded R fun i => (11 / 10 : ℝ) ^ (cutAt (j i) c c').natAbs := by
    refine ((Bounded.const (4 * K)).mul (bounded_clamp v 0)).of_nonneg (fun _ => by positivity) fun i => ?_
    obtain ⟨a, b⟩ := near i c'
    obtain ⟨a', b'⟩ := adapted_clamp (.of h' (x i)) 0
    obtain ⟨y, y'⟩ := zpow_le_abs (clamp (.of h' (x i)) 0)
    have pos := (Chart.of h' (x i)).density_pos
    rw [← zpow_natCast, Pi.zero_apply]
    rcases Int.natAbs_eq (cutAt (j i) c c') with e | e
    · rw [← e]; nlinarith
    · rw [← neg_eq_iff_eq_neg.2 e, zpow_neg]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left y' (by positivity))
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
  have big : (2 * K) ^ 2 ≤ 2 * ((2 * K) ^ 2) ^ (n + 1) := (le_self_pow₀ (by nlinarith) n.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have on (i B) (z : (σ c).bit (R i) (j i) (U i) (.of h' (x i)) B ≠ 0) : (Chart.of h' (x i)).ω (B.move 0) ≠ 0 := B.move_zero.symm ▸ omega_ne_zero (left_ne_zero_of_mul z)
  refine negligible_chart P (S := R) (A := 2 * ((2 * K) ^ 2) ^ (n + 1)) (three := h') (U := x)
    (χ := fun c' i => if c' = c then (σ c).bit (R i) (j i) (U i) (.of h' (x i)) else (σ c').cut (R i) (cutAt (j i) c c'))
    adm l (fun c' => ?_) (fun c' i => ?_) .self R0 (fun _ => rfl) (fun i => ⟨c, 0, by simpa using on i⟩) far <;> split_ifs
  · exact (σ c).basic_bit u v .self (by simpa [cutAt] using hj c)
  · exact (σ c').basic_cut .self (hj c')
  · exact falls_chart (NeZero.ne n) (by simp only [abs_zero, mul_zero, Real.exp_zero]; nlinarith) (on i)
  have := (Chart.of h' (x i)).density_pos
  exact Partner.falls_cut (le c') (le_trans (by nlinarith [(near i c').1]) (mul_le_mul_of_nonneg_right big this.le))
    (le_trans (by nlinarith [(near i c').2]) (mul_le_mul_of_nonneg_right big (by positivity))) (by positivity)

theorem negligible_piece {R : ι → ℝ} (x : ι → ℤ × Index n N) (R0 : ∀ i, 0 ≤ R i) (b : Bounded R fun i => (Chart.of h (x i).2).height)
    (far : Bounded (fun i => (Chart.of h (x i).2).height) R) : Negligible R fun i => piece σ h' (R i) (x i).1 (.of h (x i).2) Ψ := .sum fun c _ => by
  let Q (y : Σ i, (σ c).near (.of h (x i).2)) := ∃ B, (σ c).bit (R y.1) (x y.1).1 (.of h (x y.1).2) (.of h' y.2.1) B ≠ 0
  refine .sum_finset ((bounded_indices (n := n) (N := fun _ => .sym M) (.const _) ((σ c).bounded_bound b)).of_nonneg (fun _ => Nat.cast_nonneg _)
    fun _ => Nat.cast_le.2 (card_filter_le ..)) (.by_cases Q ?_ (Negligible.zero.congr fun y => (product_eq_zero_of_bit_eq_zero σ (by simpa [Q] using y.2) l).symm))
  exact negligible_bit σ h' adm l (R := fun y : Subtype Q => R y.1.1) (fun y => (x y.1.1).1) (fun y => y.1.2.1) (fun y => R0 y.1.1)
    (isBounded_of h (fun y : Subtype Q => (x y.1.1).2) (b.comp _))
    ((((σ c).bounded_bound b).comp _).of_nonneg (fun _ => (Box.height_pos _).le) fun y => mem_indices.1 (mem_filter.1 y.1.2.2).1)
    ((far.comp fun y : Subtype Q => y.1.1).trans (((σ c).bounded_bound .self).of_nonneg (fun _ => (Box.height_pos _).le) fun y => (mem_filter.1 y.1.2.2).2)) c fun y => y.2

theorem tendsto_whole {j : ℕ → ℤ} (e : ∀ m, (j m).natAbs = m) : Tendsto (fun m => whole σ ((11 / 10) ^ m) (j m) Ψ) atTop (𝓝 0) := by
  obtain ⟨K, le⟩ := (eventually_all.2 fun c => (σ c).eventually_factorLE).exists
  have far : Bounded (fun m => max ((11 / 10 : ℝ) ^ j m) ((11 / 10) ^ j m)⁻¹) fun m => (11 / 10 : ℝ) ^ m :=
    Bounded.self.of_nonneg (fun _ => by positivity) fun m => by rcases Int.natAbs_eq_iff.1 (e m) with e | e <;> simp [e]
  have := negligible_ends P (R := fun m : ℕ => (11 / 10) ^ m) (S := fun m : ℕ => (11 / 10) ^ m) (Δ := fun m => (11 / 10) ^ j m)
    (χ := fun c m => (σ c).cut ((11 / 10) ^ m) (j m)) adm l (fun c => (σ c).basic_cut .self (by simpa only [e] using Bounded.self))
    (fun c m => Partner.falls_cut (le c) le_rfl le_rfl (by linarith [(le c).pos])) .self (fun _ => by positivity) (fun _ => by positivity) far
  exact this.tendsto (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

variable {f : ℤ × Index n N → Class P} (eq : Beyond fun H R => ∀ x : ℤ × Index n N, (Chart.of h x.2).height = H → piece σ h' R x.1 (.of h x.2) Ψ = f x)
  (dead : ∀ x, f x ≠ 0 → (Chart.of h x.2).Adapted x.1)
include eq dead

theorem hasSum_mul_of_tendsto {p : ℤ → Class P} {C} (b : ∀ j, ‖p j‖ ≤ C) {S}
    (t : Tendsto (fun m : ℕ => ∑ j ∈ Ico (-m : ℤ) m, p j * (whole σ ((11 / 10) ^ m) (j + 1) Ψ - whole σ ((11 / 10) ^ m) j Ψ)) atTop (𝓝 S)) :
    HasSum (fun x => p x.1 * f x) S := by
  obtain ⟨E, eq, st, one⟩ := (eq.and ((whole_step σ h' h l).and (eventually_ne_atTop 0))).exists
  have le (R : ℝ) : R ≤ big R ^ E := (le_big R).trans (le_self_pow₀ (one_le_big R) one)
  have self : Bounded (fun x : ℤ × Index n N => big (Chart.of h x.2).height ^ E) fun x => (Chart.of h x.2).height :=
    Bounded.self.of_nonneg (fun _ => (Box.height_pos _).le) fun _ => le _
  have neg : Negligible (fun x => (Chart.of h x.2).height) f := ((negligible_piece σ h' h adm l id (fun _ => (pow_pos (big_pos _) _).le) self
    (Bounded.self.big.pow E)).trans self).congr fun x => eq _ _ le_rfl x rfl
  have top := tendsto_pow_atTop_atTop_of_one_lt (r := (11 / 10 : ℝ)) (by norm_num)
  have sum := (((summable_steps h neg dead).mul_left C).of_norm_bounded fun x => norm_mul_le_of_le (b x.1) le_rfl).hasSum
  have bH := (Bounded.self (R := fun m : ℕ => (11 / 10 : ℝ) ^ m)).big.pow E
  let s (m : ℕ) := Ico (-m : ℤ) m ×ˢ indices n N (big ((11 / 10) ^ m) ^ E)
  have all : Tendsto s atTop atTop := tendsto_atTop.2 fun u => (eventually_all_finset u).2 fun x _ => by
    filter_upwards [eventually_gt_atTop x.1.natAbs, top.eventually_ge_atTop (Chart.of h x.2).height] with m _ o
    exact mem_product.2 ⟨mem_Ico.2 (by omega), mem_indices.2 (o.trans (le _))⟩
  have err : Negligible (fun x : Σ m, s m => (11 / 10) ^ x.1) fun x => f x.2.1 - piece σ h' ((11 / 10) ^ x.1) x.2.1.1 (.of h x.2.1.2) Ψ := by
    refine .by_cases (fun x => big (Chart.of h x.2.1.2).height ^ E ≤ (11 / 10) ^ x.1) (Negligible.zero.congr fun x => by rw [eq _ _ x.2 _ rfl, sub_self]) ?_
    set I := {x : Σ m, s m // ¬big (Chart.of h x.2.1.2).height ^ E ≤ (11 / 10) ^ x.1}
    have far : Bounded (fun x : I => (Chart.of h x.1.2.1.2).height) fun x => (11 / 10 : ℝ) ^ x.1.1 :=
      (Bounded.self.big.pow E).of_nonneg (fun _ => by positivity) fun x => (not_le.1 x.2).le
    exact ((neg.comp _).trans far).sub <| negligible_piece σ h' h adm l (fun x : I => x.1.2.1) (fun _ => by positivity)
      ((bH.comp _).of_nonneg (fun _ => (Box.height_pos _).le) fun x => mem_indices.1 (mem_product.1 x.1.2.2).2) far
  replace err := Negligible.sum_finset (R := fun m : ℕ => (11 / 10) ^ m) (s := s) (f := fun m x => p x.1 * (f x - piece σ h' ((11 / 10) ^ m) x.1 (.of h x.2) Ψ))
    ((((bounded_exponent id).add (bounded_exponent id)).mul (bounded_indices (n := n) (N := fun _ => N) (.const _) bH)).congr fun m => by simp [s, Int.toNat_add])
    (err.of_le_mul (.const C) fun x => (norm_mul_le_of_le ((b _).trans (le_abs_self C)) le_rfl).trans (mul_comm ..).le)
  convert sum
  refine tendsto_nhds_unique (add_zero S ▸ (t.add (err.tendsto top)).congr fun m => ?_) (sum.comp all)
  simp only [st _ _ le_rfl, Function.comp_apply, s, sum_product, mul_sum, ← sum_add_distrib, ← mul_add, add_sub_cancel]

theorem hasSum_twisted_zero : HasSum f 0 := by
  simpa using hasSum_mul_of_tendsto σ h' h adm l eq dead (p := fun _ => (1 : Class P)) (fun _ => le_rfl) <|
    ((tendsto_whole σ adm l Int.natAbs_natCast).sub (tendsto_whole σ adm l (j := fun m => -m) (by simp))).congr fun m => by
      simp only [one_mul, sum_Ico_steps (whole σ ((11 / 10) ^ m) · Ψ) (show (-m : ℤ) ≤ m by omega)]

theorem hasSum_restricted {D X : Class P} (e : ∀ᶠ R in atTop, D * whole σ R j Ψ = X) : HasSum (fun x => (if x.1 < j then D else 0) * f x) X := by
  refine hasSum_mul_of_tendsto σ h' h adm l eq dead (p := fun i => if i < j then D else 0) (C := ‖D‖) (fun _ => by split_ifs <;> simp) ?_
  have := ((tendsto_whole σ adm l (j := fun m => -m) (by simp)).const_mul D).const_sub X
  rw [mul_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop j.natAbs, (tendsto_pow_atTop_atTop_of_one_lt (r := (11 / 10 : ℝ)) (by norm_num)).eventually e] with m _ o
  simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
  rw [Ico_filter_lt, min_eq_right (by omega), sum_Ico_steps (whole σ _ · Ψ) (by omega), mul_sub, o]

end Grand.Series.Twist
