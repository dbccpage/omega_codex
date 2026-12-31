import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPowerFamily.Exponential

open NormedSpace Filter Topology
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
variable {p : ℕ} [hp : Fact p.Prime]

theorem surjective_of_isometry {X : Type} [MetricSpace X] [CompactSpace X] {f : X → X} (h : Isometry f) : Function.Surjective f := fun x => by
  have cl : IsClosed (Set.range f) := (isCompact_range h.continuous).isClosed
  rw [← Set.mem_range, ← cl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hit : ∀ n, Isometry f^[n] := fun n => by
    induction n with
    | zero => exact isometry_id
    | succ n ih => rw [Function.iterate_succ]; exact ih.comp h
  obtain ⟨a, φ, hφ, t⟩ := CompactSpace.tendsto_subseq fun n => f^[n] x
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε hε
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hφ N.lt_succ_self : φ N + 1 ≤ φ (N + 1))
  have hd := hN N le_rfl (N + 1) (by omega)
  simp only [Function.comp_apply] at hd
  rw [hk, show (φ N).succ + k = φ N + (k + 1) by omega, Function.iterate_add_apply, (hit (φ N)).dist_eq,
    Function.iterate_succ_apply'] at hd
  exact ⟨_, ⟨_, rfl⟩, hd⟩

def rho (r : ℂ_[p]) : ℚ_[p] × ℚ_[p] →ₗ[ℚ_[p]] ℂ_[p] :=
  (Algebra.linearMap ℚ_[p] ℂ_[p]).coprod ((LinearMap.id).smulRight r)

theorem rho_apply (r : ℂ_[p]) (z : ℚ_[p] × ℚ_[p]) : rho r z = algebraMap ℚ_[p] ℂ_[p] z.1 + algebraMap ℚ_[p] ℂ_[p] z.2 * r := by
  simp [rho, Algebra.smul_def]

structure IsInertSquareRoot (r : ℂ_[p]) (d : ℕ) : Prop where
  sq : r ^ 2 = -(d : ℂ_[p])
  inert : ¬ IsSquare (-(d : ZMod p))
  seven : 7 ≤ p

theorem dvd_of_toZMod {a : ℤ_[p]} (h : PadicInt.toZMod a = 0) : ‖a‖ ≤ (p : ℝ)⁻¹ := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) c.norm_le_one

theorem toZMod_of_lt {a : ℤ_[p]} (h : ‖a‖ < 1) : PadicInt.toZMod a = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
  exact h

def zc : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

theorem norm_padicInt_to_padicComplex (a : ℤ_[p]) : ‖zc a‖ = ‖a‖ := by
  rw [zc, RingHom.comp_apply, norm_algebraMap']; rfl

namespace IsInertSquareRoot
variable {r : ℂ_[p]} {d : ℕ} (hr : IsInertSquareRoot r d)
include hr

theorem d_ne : (d : ZMod p) ≠ 0 := fun h => hr.inert (by simp [h])

theorem norm_r : ‖r‖ = 1 := by
  have h : ‖r‖ ^ 2 = 1 := by
    rw [← norm_pow, hr.sq, norm_neg, ← map_natCast (zc (p := p)), norm_padicInt_to_padicComplex]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun l => hr.d_ne (by simpa using toZMod_of_lt l))
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_int_le (a b : ℤ_[p]) : ‖zc a + zc b * r‖ ≤ 1 := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_padicInt_to_padicComplex]; exact a.norm_le_one
  · rw [norm_mul, norm_padicInt_to_padicComplex, hr.norm_r, mul_one]; exact b.norm_le_one

theorem int_lt {a b : ℤ_[p]} (h : ‖zc a + zc b * r‖ < 1) : ‖a‖ < 1 ∧ ‖b‖ < 1 := by
  have k : ‖a ^ 2 + (d : ℤ_[p]) * b ^ 2‖ < 1 := by
    rw [← norm_padicInt_to_padicComplex, show zc (a ^ 2 + (d : ℤ_[p]) * b ^ 2) = (zc a + zc b * r) * (zc a + zc (-b) * r) by
      simp only [map_add, map_mul, map_pow, map_natCast, map_neg]; linear_combination (zc b) ^ 2 * hr.sq, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr.norm_int_le a (-b))).trans_lt h
  have e : PadicInt.toZMod a ^ 2 + (d : ZMod p) * PadicInt.toZMod b ^ 2 = 0 := by simpa using toZMod_of_lt k
  have hb : PadicInt.toZMod b = 0 := by_contra fun n =>
    hr.inert ⟨PadicInt.toZMod a / PadicInt.toZMod b, by rw [div_mul_div_comm, eq_div_iff (mul_ne_zero n n)]; linear_combination -e⟩
  have ha : PadicInt.toZMod a = 0 := by simpa [hb] using e
  exact ⟨(dvd_of_toZMod ha).trans_lt (inv_lt_one_of_one_lt₀ p_gt), (dvd_of_toZMod hb).trans_lt (inv_lt_one_of_one_lt₀ p_gt)⟩

theorem norm_rho (z : ℚ_[p] × ℚ_[p]) : ‖rho r z‖ = ‖z‖ := by
  obtain ⟨a, b⟩ := z
  obtain ⟨t, ht, ha, hb⟩ : ∃ t : ℚ_[p], (t = a ∨ t = b) ∧ ‖a‖ ≤ ‖t‖ ∧ ‖b‖ ≤ ‖t‖ := by
    rcases le_total ‖a‖ ‖b‖ with l | l
    exacts [⟨b, .inr rfl, l, le_rfl⟩, ⟨a, .inl rfl, le_rfl, l⟩]
  have hz : ‖((a, b) : ℚ_[p] × ℚ_[p])‖ = ‖t‖ := by
    refine le_antisymm (max_le ha hb) ?_
    rcases ht with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  obtain rfl | t0 := eq_or_ne t 0
  · rw [norm_zero] at hz ha hb
    rw [norm_le_zero_iff.1 ha, norm_le_zero_iff.1 hb, Prod.mk_zero_zero, map_zero, norm_zero, norm_zero]
  have la : ‖a / t‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ ha (norm_nonneg _)
  have lb : ‖b / t‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ hb (norm_nonneg _)
  let A : ℤ_[p] := ⟨a / t, la⟩
  let B : ℤ_[p] := ⟨b / t, lb⟩
  have e : rho r (a, b) = algebraMap ℚ_[p] ℂ_[p] t * (zc A + zc B * r) := by
    rw [rho_apply]
    change algebraMap ℚ_[p] ℂ_[p] a + algebraMap ℚ_[p] ℂ_[p] b * r =
      algebraMap ℚ_[p] ℂ_[p] t * (algebraMap ℚ_[p] ℂ_[p] (a / t) + algebraMap ℚ_[p] ℂ_[p] (b / t) * r)
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_div_cancel₀ _ t0, mul_div_cancel₀ _ t0]
  rw [e, norm_mul, norm_algebraMap', hz, le_antisymm (hr.norm_int_le A B) (not_lt.1 fun l => ?_), mul_one]
  rcases ht with rfl | rfl
  · exact (hr.int_lt l).1.ne (by change ‖t / t‖ = 1; simp [t0])
  · exact (hr.int_lt l).2.ne (by change ‖t / t‖ = 1; simp [t0])

theorem isometry_rho : Isometry (rho r) := AddMonoidHomClass.isometry_of_norm _ hr.norm_rho

def sub : Subalgebra ℚ_[p] ℂ_[p] :=
  (LinearMap.range (rho r)).toSubalgebra ⟨(1, 0), by simp [rho_apply]⟩ fun x y ⟨a, ha⟩ ⟨b, hb⟩ =>
    ⟨(a.1 * b.1 - (d : ℚ_[p]) * (a.2 * b.2), a.1 * b.2 + a.2 * b.1), by
      subst ha hb
      simp only [rho_apply, map_add, map_mul, map_sub, map_natCast]
      linear_combination -(algebraMap ℚ_[p] ℂ_[p] a.2 * algebraMap ℚ_[p] ℂ_[p] b.2) * hr.sq⟩

theorem mem_sub {x : ℂ_[p]} : x ∈ hr.sub ↔ ∃ z, rho r z = x := Iff.rfl

theorem r_mem : r ∈ hr.sub := ⟨(0, 1), by simp [rho_apply]⟩

theorem isClosed_sub : IsClosed (hr.sub : Set ℂ_[p]) := hr.isometry_rho.isClosedEmbedding.isClosed_range

theorem exp_mem {x : ℂ_[p]} (h : x ∈ hr.sub) (l : ‖x‖ ≤ (p : ℝ)⁻¹) : exp x ∈ hr.sub :=
  hr.isClosed_sub.mem_of_tendsto (hasSum_exp hr.seven l).tendsto_sum_nat
    (.of_forall fun _ => sum_mem fun _ _ => Subalgebra.smul_mem _ (pow_mem h _) _)

theorem pow_sub (a b : ℤ_[p]) : ‖(zc a + zc b * r) ^ p ^ 2 - (zc a + zc b * r)‖ ≤ (p : ℝ)⁻¹ := by
  have red (c : ℤ_[p]) : ‖zc (c ^ p ^ 2 - c)‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_padicInt_to_padicComplex]; exact dvd_of_toZMod (by simp [sq, pow_mul, ZMod.pow_card])
  obtain ⟨m, hm⟩ : Odd (p ^ 2) := (hp.1.odd_of_ne_two (by have := hr.seven; omega)).pow
  have one : PadicInt.toZMod ((-(d : ℤ_[p])) ^ m - 1) = (0 : ZMod p) := by
    obtain ⟨k, hk⟩ : p - 1 ∣ m := by
      obtain ⟨q, hq⟩ := hp.1.odd_of_ne_two (by have := hr.seven; omega)
      refine ⟨q + 1, ?_⟩
      rw [hq, show 2 * q + 1 - 1 = 2 * q by omega]
      rw [hq] at hm
      nlinarith
    simp [hk, pow_mul, ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 hr.d_ne)]
  have hs : ‖r ^ p ^ 2 - r‖ ≤ (p : ℝ)⁻¹ := by
    rw [hm, pow_succ, pow_mul, hr.sq, show (-(d : ℂ_[p])) ^ m * r - r = zc ((-(d : ℤ_[p])) ^ m - 1) * r by simp [sub_mul],
      norm_mul, norm_padicInt_to_padicComplex, hr.norm_r, mul_one]
    exact dvd_of_toZMod one
  let O : Subring ℂ_[p] :=
    { carrier := {x | ‖x‖ ≤ 1}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by simp
      add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
      mul_mem' := fun {x y} a b => by change ‖x * y‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b }
  let x : O := ⟨zc a, by change ‖zc a‖ ≤ 1; rw [norm_padicInt_to_padicComplex]; exact a.norm_le_one⟩
  let y : O := ⟨zc b * r, by change ‖zc b * r‖ ≤ 1; rw [norm_mul, norm_padicInt_to_padicComplex, hr.norm_r, mul_one]; exact b.norm_le_one⟩
  obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq hp.1 x y 2
  have hc := congrArg Subtype.val hc
  simp only [Subring.coe_add, Subring.coe_pow, Subring.coe_mul, x, y] at hc
  obtain ⟨c', hc', hc⟩ : ∃ c' : ℂ_[p], ‖c'‖ ≤ (p : ℝ)⁻¹ ∧ (zc a + zc b * r) ^ p ^ 2 = zc a ^ p ^ 2 + (zc b * r) ^ p ^ 2 + c' := by
    refine ⟨_, ?_, hc⟩
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) c.2).trans ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) y.2).trans ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) x.2).trans ?_
    simp [norm_p]
  rw [hc, show zc a ^ p ^ 2 + (zc b * r) ^ p ^ 2 + c' - (zc a + zc b * r) =
    zc (a ^ p ^ 2 - a) + (zc (b ^ p ^ 2 - b) * r ^ p ^ 2 + zc b * (r ^ p ^ 2 - r)) + c' by simp only [map_sub, map_pow]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (red a) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)))) hc')
  · rw [norm_mul, norm_pow, hr.norm_r, one_pow, mul_one]; exact red b
  · rw [norm_mul, norm_padicInt_to_padicComplex]; exact (mul_le_of_le_one_left (norm_nonneg _) b.norm_le_one).trans hs

theorem one_unit {c : ℂ_[p]} (h : c ∈ hr.sub) (n : ‖c‖ = 1) : ‖c ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hr.mem_sub.1 h
  have l : max ‖a‖ ‖b‖ ≤ 1 := ((hr.norm_rho _).symm.trans n).le
  have k := hr.pow_sub ⟨a, (le_max_left _ _).trans l⟩ ⟨b, (le_max_right _ _).trans l⟩
  change ‖(algebraMap ℚ_[p] ℂ_[p] a + algebraMap ℚ_[p] ℂ_[p] b * r) ^ p ^ 2 - (algebraMap ℚ_[p] ℂ_[p] a + algebraMap ℚ_[p] ℂ_[p] b * r)‖ ≤ _ at k
  rw [← rho_apply r (a, b), ← Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.1.pos), pow_succ, ← sub_one_mul, norm_mul, n, mul_one] at k
  exact k

end IsInertSquareRoot

def pz (r : ℂ_[p]) (z : ℤ_[p] × ℤ_[p]) : ℂ_[p] := (p : ℂ_[p]) * rho r ((z.1 : ℚ_[p]), (z.2 : ℚ_[p]))

theorem scaledQuadraticElement_add (r : ℂ_[p]) (z w : ℤ_[p] × ℤ_[p]) : pz r (z + w) = pz r z + pz r w := by
  simp only [pz, rho_apply, Prod.fst_add, Prod.snd_add, PadicInt.coe_add, map_add]; ring

namespace IsInertSquareRoot
variable {r : ℂ_[p]} {d : ℕ} (hr : IsInertSquareRoot r d)
include hr

theorem norm_scaledQuadraticElement_sub (z w : ℤ_[p] × ℤ_[p]) : ‖pz r z - pz r w‖ = (p : ℝ)⁻¹ * dist z w := by
  rw [pz, pz, ← mul_sub, ← map_sub, norm_mul, norm_p, hr.norm_rho, dist_eq_norm]; rfl

theorem norm_scaledQuadraticElement_le (z : ℤ_[p] × ℤ_[p]) : ‖pz r z‖ ≤ (p : ℝ)⁻¹ := by
  rw [pz, norm_mul, norm_p, hr.norm_rho]
  exact mul_le_of_le_one_right (by positivity) (max_le z.1.norm_le_one z.2.norm_le_one)

theorem scaledQuadraticElement_mem (z : ℤ_[p] × ℤ_[p]) : pz r z ∈ hr.sub := mul_mem (natCast_mem _ _) ⟨_, rfl⟩

theorem norm_exp_pow_sub (z w : ℤ_[p] × ℤ_[p]) :
    ‖exp (pz r z) ^ (p ^ 2 - 1) - exp (pz r w) ^ (p ^ 2 - 1)‖ = (p : ℝ)⁻¹ * dist z w := by
  have u : ‖((p ^ 2 - 1 : ℕ) : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (zc (p := p)), norm_padicInt_to_padicComplex]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun l => ?_)
    have := toZMod_of_lt l
    simp [Nat.cast_sub (Nat.one_le_pow 2 p hp.1.pos)] at this
  have b (z) : ‖((p ^ 2 - 1 : ℕ) : ℂ_[p]) * pz r z‖ ≤ (p : ℝ)⁻¹ := by rw [norm_mul, u, one_mul]; exact hr.norm_scaledQuadraticElement_le z
  rw [← exp_nat_mul hr.seven _ (hr.norm_scaledQuadraticElement_le z), ← exp_nat_mul hr.seven _ (hr.norm_scaledQuadraticElement_le w), exp_dist hr.seven (b z) (b w), ← mul_sub, norm_mul, u, one_mul,
    hr.norm_scaledQuadraticElement_sub]

theorem exists_log {c : ℂ_[p]} (h : c ∈ hr.sub) (l : ‖c - 1‖ ≤ (p : ℝ)⁻¹) : ∃ z, exp (pz r z) ^ (p ^ 2 - 1) = c := by
  have co : ∀ x : ℂ_[p], x ∈ hr.sub → ‖x - 1‖ ≤ (p : ℝ)⁻¹ → ∃ z, pz r z = x - 1 := fun x hx lx => by
    obtain ⟨⟨a, b⟩, e⟩ := hr.mem_sub.1 (mul_mem (algebraMap_mem hr.sub ((p : ℚ_[p])⁻¹)) (sub_mem hx (one_mem _)))
    have n : max ‖a‖ ‖b‖ ≤ 1 := by
      change ‖((a, b) : ℚ_[p] × ℚ_[p])‖ ≤ 1
      rw [← hr.norm_rho, e, norm_mul, norm_algebraMap', norm_inv, Padic.norm_p, inv_inv]
      exact (mul_le_mul_of_nonneg_left lx (Nat.cast_nonneg _)).trans_eq (mul_inv_cancel₀ (one_pos.trans p_gt).ne')
    refine ⟨(⟨a, (le_max_left _ _).trans n⟩, ⟨b, (le_max_right _ _).trans n⟩), ?_⟩
    change (p : ℂ_[p]) * rho r (a, b) = _
    rw [e, ← mul_assoc, map_inv₀, map_natCast, mul_inv_cancel₀ (NeZero.ne _), one_mul]
  have k (z : ℤ_[p] × ℤ_[p]) : ‖exp (pz r z) ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
    have := hr.norm_exp_pow_sub z 0
    rw [show pz r 0 = 0 by simp [pz, rho_apply], exp_zero, one_pow, dist_zero_right] at this
    exact this.trans_le (mul_le_of_le_one_right (by positivity) (max_le z.1.norm_le_one z.2.norm_le_one))
  choose T hT using fun z => co _ (pow_mem (hr.exp_mem (hr.scaledQuadraticElement_mem z) (hr.norm_scaledQuadraticElement_le z)) _) (k z)
  have iso : Isometry T := Isometry.of_dist_eq fun z w => by
    have := hr.norm_exp_pow_sub z w
    rw [← sub_sub_sub_cancel_right _ _ (1 : ℂ_[p]), ← hT, ← hT, hr.norm_scaledQuadraticElement_sub] at this
    exact mul_left_cancel₀ (inv_ne_zero (one_pos.trans p_gt).ne') this
  obtain ⟨w, hw⟩ := co c h l
  obtain ⟨z, rfl⟩ := surjective_of_isometry iso w
  exact ⟨z, sub_left_inj.1 ((hT z).symm.trans hw)⟩

theorem exists_log' {y : ℂ_[p]} (h : y ∈ hr.sub) (y0 : y ≠ 0) :
    ∃ z, ∃ j : ℤ, exp (pz r z) ^ (p ^ 2 - 1) = (y * (p : ℂ_[p]) ^ j) ^ (p ^ 2 - 1) := by
  obtain ⟨z, rfl⟩ := hr.mem_sub.1 h
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ‖z‖ = (p : ℝ) ^ j := by
    rcases max_choice ‖z.1‖ ‖z.2‖ with e | e
    all_goals
      have z0 : ‖z‖ ≠ 0 := fun k => y0 (by rw [norm_eq_zero.1 k, map_zero])
      rw [Prod.norm_def, e] at z0 ⊢
      exact ⟨_, Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 z0)⟩
  have m : rho r z * (p : ℂ_[p]) ^ j ∈ hr.sub := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_zpow₀]
    exact mul_mem h (algebraMap_mem _ _)
  have n : ‖rho r z * (p : ℂ_[p]) ^ j‖ = 1 := by
    rw [norm_mul, norm_zpow, hr.norm_rho, hj, norm_p, ← mul_zpow, mul_inv_cancel₀ (one_pos.trans p_gt).ne', one_zpow]
  obtain ⟨w, hw⟩ := hr.exists_log (pow_mem m _) (hr.one_unit m n)
  exact ⟨w, j, hw⟩

theorem log_unique {l : ℂ_[p]} (hl : ‖l‖ ≤ (p : ℝ)⁻¹) {z : ℤ_[p] × ℤ_[p]} {y : ℂ_[p]} (y0 : y ≠ 0) {i j : ℤ}
    (e : exp l ^ (p ^ 2 - 1) = (y * (p : ℂ_[p]) ^ i) ^ (p ^ 2 - 1))
    (e' : exp (pz r z) ^ (p ^ 2 - 1) = (y * (p : ℂ_[p]) ^ j) ^ (p ^ 2 - 1)) : l = pz r z := by
  have n0 : p ^ 2 - 1 ≠ 0 := by have := hr.seven; nlinarith [Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.1.pos)]
  have nm {x : ℂ_[p]} (h : ‖x‖ ≤ (p : ℝ)⁻¹) {k : ℤ} (e : exp x ^ (p ^ 2 - 1) = (y * (p : ℂ_[p]) ^ k) ^ (p ^ 2 - 1)) :
      ‖y‖ * ((p : ℝ)⁻¹) ^ k = 1 := by
    have := congrArg norm e
    rw [norm_pow, norm_pow, norm_exp_one hr.seven h, one_pow, norm_mul, norm_zpow, norm_p] at this
    exact (pow_eq_one_iff_of_nonneg (by positivity) n0).1 this.symm
  have ij : i = j := (zpow_right_injective₀ (inv_pos.2 (one_pos.trans p_gt)) (inv_lt_one_of_one_lt₀ p_gt).ne)
    (mul_left_cancel₀ (norm_ne_zero_iff.2 y0) ((nm hl e).trans (nm (hr.norm_scaledQuadraticElement_le z) e').symm))
  subst ij
  have b {x : ℂ_[p]} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖((p ^ 2 - 1 : ℕ) : ℂ_[p]) * x‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans h
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) (exp_inj hr.seven (b hl) (b (hr.norm_scaledQuadraticElement_le z)) ?_)
  rw [exp_nat_mul hr.seven _ hl, exp_nat_mul hr.seven _ (hr.norm_scaledQuadraticElement_le z), e, e']

end IsInertSquareRoot
end ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
