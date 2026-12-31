import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Logarithm
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Cartier
open Filter Topology Finset P.Honda
variable {p q : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K]

theorem add_le {x y : K} {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem sub_le {x y : K} {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact add_le h (by simpa)

open Polynomial in
theorem exists_root [IsAlgClosed K] (hq : 2 ≤ q) {v d : K} (hv : ‖v‖ = 1) (hd : ‖d‖ ≤ 1) : ∃ x : K, ‖x‖ ≤ 1 ∧ x ^ q * v = x + d := by
  have v0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (C v * X ^ q - (X + C d)) fun h => by
    have := coeff_eq_zero_of_degree_lt (n := 1) (h.trans_lt (by simp))
    simp [show 1 ≠ q by omega] at this
  have e : x ^ q * v = x + d := by simp at hx; linear_combination hx
  refine ⟨x, not_lt.1 fun h => ?_, e⟩
  have := add_le (le_refl ‖x‖) (hd.trans h.le)
  rw [← e, norm_mul, hv, mul_one, norm_pow] at this
  exact this.not_gt (lt_self_pow₀ h hq)

variable (p q) in
structure Ghost (N : AddSubgroup (ℕ → K)) (β : ℕ → K) : Prop where
  ne : (p : K) ≠ 0
  lt : ‖(p : K)‖ < 1
  two : 2 ≤ q
  closed : ∀ b : ℕ → K, (∀ n, ∃ a ∈ N, ∀ k < n, a k = b k) → b ∈ N
  teich : ∀ {x : K} {b}, ‖x‖ ≤ 1 → b ∈ N → (fun k => x ^ q ^ k * b k) ∈ N
  ver : ∀ {a b : ℕ → K}, a 0 = 0 → (∀ k, a (k + 1) = p * b k) → (a ∈ N ↔ b ∈ N)
  le : ∀ b ∈ N, ‖b 0‖ ≤ 1
  mem : β ∈ N
  one : β 0 = 1

namespace Ghost
variable {N : AddSubgroup (ℕ → K)} {β b : ℕ → K} (G : Ghost p q N β)
include G

theorem pos : 0 < ‖(p : K)‖ := norm_pos_iff.2 G.ne

theorem anti {m n : ℕ} (h : m ≤ n) : ‖(p : K)‖ ^ n ≤ ‖(p : K)‖ ^ m := pow_le_pow_of_le_one G.pos.le G.lt.le h

theorem verschiebung_shift_div_mem (h : b ∈ N) (h0 : b 0 = 0) : (fun k => b (k + 1) / p) ∈ N :=
  (G.ver h0 fun _ => (mul_div_cancel₀ _ G.ne).symm).1 h

theorem verschiebung_exists_shift_eq_prime_mul (h : b ∈ N) : ∃ a ∈ N, a 0 = 0 ∧ ∀ k, a (k + 1) = p * b k :=
  ⟨fun k => Nat.casesOn k 0 (p * b ·), (G.ver (by rfl) (by intro; rfl)).2 h, rfl, fun _ => rfl⟩

theorem le_one (h : b ∈ N) (k : ℕ) : ‖b k‖ ≤ 1 := by
  induction k generalizing b with
  | zero => exact G.le b h
  | succ k ih =>
    have := ih (G.verschiebung_shift_div_mem (sub_mem (nsmul_mem h p) (G.teich G.lt.le h)) (by simp))
    have l : ‖-(p : K) ^ q ^ (k + 1)‖ < ‖(p : K)‖ := by
      rw [norm_neg, norm_pow]; exact pow_lt_self_of_lt_one₀ G.pos G.lt (Nat.one_lt_pow (by simp) G.two)
    rwa [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, ← sub_mul, norm_div, norm_mul, sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne', max_eq_left l.le, mul_div_cancel_left₀ _ G.pos.ne'] at this

theorem approx (n : ℕ) (h : ∀ k < n, ‖b k‖ ≤ ‖(p : K)‖ ^ (k + 1)) : ∃ a ∈ N, ∀ k < n, a k = b k := by
  induction n generalizing b with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    have h0 : ‖b 0‖ ≤ ‖(p : K)‖ := by simpa using h 0
    obtain ⟨a, ha, e⟩ := ih (b := fun k => (b (k + 1) - b 0 ^ q ^ (k + 1) * β (k + 1)) / p) fun k hk => by
      rw [norm_div, div_le_iff₀ G.pos, ← pow_succ]
      refine sub_le (h _ (by omega)) ?_
      grw [norm_mul, G.le_one G.mem, mul_one, norm_pow, h0]
      exact G.anti (Nat.lt_pow_self G.two)
    obtain ⟨c, hc, c0, cs⟩ := G.verschiebung_exists_shift_eq_prime_mul ha
    refine ⟨_, add_mem hc (G.teich (h0.trans G.lt.le) G.mem), ?_⟩
    rintro (_ | k) hk
    · simp [c0, G.one]
    · simp [cs, e k (by omega), mul_div_cancel₀ _ G.ne]

theorem frob (h : b ∈ N) : (fun k => b (k + 1)) ∈ N := by
  have : Pi.single 0 (p * b 0) ∈ N := G.closed _ fun n => G.approx n <| by
    rintro (_ | k) _
    · simpa using mul_le_of_le_one_right G.pos.le (G.le b h)
    · simp
  exact (G.ver (by simp) (by simp)).1 (sub_mem (nsmul_mem h p) this)

theorem lead₀ (n : ℕ) (h : b ∈ N) (e : ∀ k < n, b k = 0) : ‖b n‖ ≤ ‖(p : K)‖ ^ n := by
  induction n generalizing b with
  | zero => simpa using G.le b h
  | succ n ih =>
    have := ih (G.verschiebung_shift_div_mem h (e 0 (by simp))) fun k hk => by simp [e (k + 1) (by omega)]
    rwa [norm_div, div_le_iff₀ G.pos] at this

theorem lead (n : ℕ) (h : b ∈ N) (e : ∀ k < n, ‖b k‖ ≤ ‖(p : K)‖ ^ (k + 1)) : ‖b n‖ ≤ ‖(p : K)‖ ^ n := by
  have : (fun k => if k < n then b k else 0) ∈ N := G.closed _ fun m => G.approx m fun k _ => by split_ifs <;> simp [*]
  simpa using G.lead₀ n (sub_mem h this) (by simp +contextual)

theorem exists_shift (h : b ∈ N) (n : ℕ) : ∃ a ∈ N, (∀ k < n, a k = 0) ∧ a n = p ^ n * b 0 ∧ a (n + 1) = p ^ n * b 1 := by
  induction n with
  | zero => exact ⟨b, h, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, e, e0, e1⟩ := ih
    obtain ⟨c, hc, c0, cs⟩ := G.verschiebung_exists_shift_eq_prime_mul ha
    refine ⟨c, hc, ?_, by rw [cs, e0]; ring, by rw [cs, e1]; ring⟩
    rintro (_ | k) hk
    exacts [c0, by simp [cs, e k (by omega)]]

theorem exists_const [IsAlgClosed K] [CompleteSpace K] (hβ : ‖β 1‖ = 1) : ∃ c : K, ‖c‖ = 1 ∧ (fun _ => c) ∈ N := by
  let S (n : ℕ) (c : K) : Prop := ∃ b ∈ N, ∀ k ≤ n, ‖b k - c‖ ≤ ‖(p : K)‖ ^ (k + 1)
  have step (n c) (h : S n c) : ∃ d, S (n + 1) d ∧ ‖d - c‖ ≤ ‖(p : K)‖ ^ n := by
    obtain ⟨b, hb, h⟩ := h
    have := G.lead n (sub_mem hb (G.frob hb)) fun k hk => by
      simpa using sub_le (h k hk.le) ((h (k + 1) hk).trans (G.anti (by simp)))
    obtain ⟨x, hx, ex⟩ := exists_root G.two hβ (d := (b n - b (n + 1)) / p ^ n)
      (by rw [norm_div, norm_pow]; exact div_le_one_of_le₀ this (by simp))
    obtain ⟨a, ha, e, e0, e1⟩ := G.exists_shift (G.teich hx G.mem) n
    simp only [pow_zero, pow_one, G.one, mul_one, ex, mul_add, mul_div_cancel₀ _ (pow_ne_zero n G.ne)] at e0 e1
    have l : ‖a n + b n - c‖ ≤ ‖(p : K)‖ ^ n := by
      rw [add_sub_assoc]
      exact add_le (by grw [e0, norm_mul, hx]; simp) ((h n le_rfl).trans (G.anti (by simp)))
    refine ⟨_, ⟨_, add_mem ha hb, fun k hk => ?_⟩, l⟩
    obtain hk | rfl | rfl : k < n ∨ k = n ∨ k = n + 1 := by omega
    · simpa [e k hk] using sub_le (h k hk.le) (l.trans (G.anti hk))
    · simp
    · simp [e0, e1, add_assoc]
  have hq := G.two
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (β 1)⁻¹ (show 0 < q - 1 by omega)
  have x1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) (show q - 1 ≠ 0 by omega)).1 (by
    rw [← norm_pow, hx]; simp [hβ])
  choose! F hF lF using step
  let u (n : ℕ) : K := Nat.rec x (fun n => F (n + 1)) n
  have hu (n) : S (n + 1) (u n) := by
    induction n with
    | succ n ih => exact hF _ _ ih
    | zero =>
      refine ⟨_, G.teich x1.le G.mem, fun k hk => ?_⟩
      have : x ^ q * β 1 = x := by
        rw [← mul_pow_sub_one (by omega), hx, inv_mul_cancel_right₀ fun h => by simp [h] at hβ]
      interval_cases k <;> simp [u, G.one, this]
  obtain ⟨c, -, hc⟩ := exists_lim_pow (u := u) G.pos.le G.lt (shift_mono 1) fun n => lF _ _ (hu n)
  refine ⟨c, ?_, G.closed _ fun n => ?_⟩
  · have l : ‖c - x‖ < ‖x‖ := (hc 0).trans_lt (by simpa [x1] using G.lt)
    rw [← sub_add_cancel c x, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le, x1]
  · obtain ⟨b, hb, h⟩ := hu n
    obtain ⟨a, ha, e⟩ := G.approx (b := fun k => b k - c) n fun k hk => by
      simpa using sub_le (h k (by omega)) ((hc n).trans (G.anti (by omega)))
    exact ⟨_, sub_mem hb ha, fun k hk => by simp [e k hk]⟩

end Ghost

variable [hp : Fact p.Prime] [CompleteSpace K] [IsAlgClosed K]

theorem norm_int_le {z : ℤ} (h : (z : ZMod p) = 0) : ‖(z : K)‖ ≤ ‖(p : K)‖ := by
  obtain ⟨y, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
  simpa using mul_le_of_le_one_right (norm_nonneg (p : K)) (IsUltrametricDist.norm_intCast_le_one K y)

theorem norm_nat (m : Mixed p 2 K) {l : ℕ} (h : ¬ p ∣ l) : ‖(l : K)‖ = 1 := by
  obtain ⟨e, he⟩ := ZMod.intCast_surjective (l : ZMod p)⁻¹
  have a := (norm_int_le (p := p) (K := K) (z := 1 - e * l)
    (by simp [he, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff l p).1 h)])).trans_lt m.lt
  refine (IsUltrametricDist.norm_natCast_le_one K l).eq_of_not_lt fun b => ?_
  have b : ‖(e * l : K)‖ < 1 := by grw [norm_mul, IsUltrametricDist.norm_intCast_le_one K e]; simpa
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)

theorem one_lt_q : 1 < p ^ 2 := Nat.one_lt_pow (by simp) hp.out.one_lt

variable (p) in
def typ : (ℕ → K) →+ ℕ → K := (Function.ExtendByZero.hom K ((p ^ 2) ^ ·)).comp (.mulRight fun k => ((p : K) ^ k)⁻¹)

theorem pTypical_pow (b : ℕ → K) (k : ℕ) : typ p b ((p ^ 2) ^ k) = b k / p ^ k :=
  ((Nat.pow_right_injective one_lt_q).extend_apply _ _ k).trans (div_eq_mul_inv _ _).symm

theorem pTypical_one (b : ℕ → K) : typ p b 1 = b 0 := by simpa using pTypical_pow (p := p) b 0

theorem typ_eq_zero_of_not_pow (b : ℕ → K) {n : ℕ} (h : ¬ ∃ k, (p ^ 2) ^ k = n) : typ p b n = 0 := Function.extend_apply' _ _ _ h

variable (p) in
structure Logs (M : AddSubgroup (ℕ → K)) : Prop where
  mixed : Mixed p 2 K
  odd : p ≠ 2
  closed : IsClosed (M : Set (ℕ → K))
  rescale : ∀ {x : K}, ‖x‖ ≤ 1 → ∀ f ∈ M, (fun n => x ^ n * f n) ∈ M
  expand : ∀ f : ℕ → K, (fun n => if p ^ 2 ∣ n then f (n / p ^ 2) else 0) ∈ M ↔ f ∈ M
  le : ∀ f ∈ M, ‖f 1‖ ≤ 1
  cm : ∃ (α : K) (D : ℤ), α ^ 2 = D ∧ ¬ IsSquare (D : ZMod p) ∧ ∀ f ∈ M, (fun n => α * f n) ∈ M

def mult (M : AddSubgroup (ℕ → K)) : Subring (ℕ → K) where
  carrier := {m | (∀ n, ‖m n‖ ≤ 1) ∧ ∀ f ∈ M, m * f ∈ M}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := ⟨fun n => add_le (h.1 n) (k.1 n), fun f hf => by rw [add_mul]; exact add_mem (h.2 f hf) (k.2 f hf)⟩
  mul_mem' h k := ⟨fun n => (norm_mul_le _ _).trans (mul_le_one₀ (h.1 n) (norm_nonneg _) (k.1 n)),
    fun f hf => by rw [mul_assoc]; exact h.2 _ (k.2 f hf)⟩

namespace Logs
variable {M : AddSubgroup (ℕ → K)} (H : Logs p M)
include H

theorem pow_mult {x : K} (h : ‖x‖ ≤ 1) : (x ^ ·) ∈ mult M := ⟨fun n => by simpa using pow_le_one₀ (norm_nonneg x) h, H.rescale h⟩

theorem exists_mult (n : ℕ) : ∃ m ∈ mult M, (∀ k, ∃ z : ℤ, m ((p ^ 2) ^ k) = z ∧ (z : ZMod p) = 1) ∧
    ((¬ ∃ k, (p ^ 2) ^ k = n) → ‖m n‖ ≤ ‖(p : K)‖) := by
  by_cases! h : ∃ l, l.Prime ∧ l ∣ n ∧ l ≠ p
  · obtain ⟨l, hl, ln, lp⟩ := h
    have pl : ¬ p ∣ l := fun h => lp ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 h).symm
    have : NeZero (l : K) := ⟨fun h => by simpa [h] using norm_nat H.mixed pl⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K l
    have z1 : ‖ζ‖ = 1 := (hζ.isOfFinOrder hl.ne_zero).norm_eq_one
    obtain ⟨e, he⟩ := ZMod.intCast_surjective (l : ZMod p)⁻¹
    refine ⟨_, sub_mem (one_mem _) (mul_mem (intCast_mem _ e)
      (sum_mem (t := range l) fun i _ => H.pow_mult (x := ζ ^ i) (by simp [z1]))), fun k => ⟨1, ?_, by simp⟩, fun _ => ?_⟩
    · have : ζ ^ (p ^ 2) ^ k ≠ 1 := fun h => lp ((Nat.prime_dvd_prime_iff_eq hl hp.out).1
        (hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow (hζ.dvd_of_pow_eq_one _ h))))
      have s : ∑ i ∈ range l, (ζ ^ i) ^ (p ^ 2) ^ k = 0 := by
        rw [sum_congr rfl fun i _ => pow_right_comm ζ i _, geom_sum_eq this, pow_right_comm, hζ.pow_eq_one]; simp
      simp [s]
    · have s (i : ℕ) : (ζ ^ i) ^ n = 1 := by rw [pow_right_comm, (hζ.pow_eq_one_iff_dvd _).2 ln, one_pow]
      simpa [s] using norm_int_le (p := p) (K := K) (z := 1 - e * l)
        (by simp [he, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff l p).1 pl)])
  · obtain ⟨j, rfl⟩ : ∃ j, n = p ^ j := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
      (fun e => H.odd (h 2 Nat.prime_two (by simp [e])).symm) (h _)⟩
    obtain ⟨α, D, hα, hD, hM⟩ := H.cm
    have a1 : ‖α‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
      rw [← norm_pow, hα]; exact IsUltrametricDist.norm_intCast_le_one K D)
    have D0 : (D : ZMod p) ≠ 0 := fun e => hD (by simp [e])
    have D1 := (ZMod.pow_div_two_eq_neg_one_or_one p D0).resolve_left (mt (ZMod.euler_criterion p D0).2 hD)
    have t0 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact H.odd)
    have ap : α ^ p = α * D ^ (p / 2) := by
      rw [← hα, ← pow_mul, ← pow_succ', Nat.two_mul_div_two_add_one_of_odd (hp.out.odd_of_ne_two H.odd)]
    have key (j : ℕ) : ∃ z : ℤ, α ^ p ^ j = α * z ∧ (z : ZMod p) = (-1) ^ j := by
      induction j with
      | zero => exact ⟨1, by simp⟩
      | succ j ih =>
        obtain ⟨z, a, b⟩ := ih
        exact ⟨D ^ (p / 2) * z ^ p, by simp [pow_succ, pow_mul, a, mul_pow, ap, mul_assoc], by simp [D1, b, pow_succ]⟩
    choose z a b using key
    obtain ⟨e, he⟩ := ZMod.intCast_surjective (2 * D : ZMod p)⁻¹
    have val (j) : e * (D + α * α ^ p ^ j) = ((e * (D + D * z j) : ℤ) : K) := by rw [a]; push_cast; rw [← hα]; ring
    refine ⟨fun n => e * (D + α * α ^ n), mul_mem (intCast_mem (mult M) e) (add_mem (intCast_mem (mult M) D)
      (mul_mem (show (fun _ => α) ∈ mult M from ⟨fun _ => a1, hM⟩) (H.pow_mult a1))), fun k => ?_, fun hn => ?_⟩
    · rw [← pow_mul]
      refine ⟨_, val _, ?_⟩
      simp [b, he]; field_simp; ring
    · have : Odd j := Nat.not_even_iff_odd.1 fun ⟨k, e⟩ => hn ⟨k, by rw [e]; ring⟩
      simp only [val]
      exact norm_int_le (by simp [b, this.neg_one_pow])

theorem cartierProjection_mem {f : ℕ → K} (hf : f ∈ M) : typ p (fun k => p ^ k * f ((p ^ 2) ^ k)) ∈ M := by
  choose m hm h1 h0 using H.exists_mult
  have mem (N : ℕ) : ∏ n ∈ range N, m n ∈ mult M := prod_mem fun n _ => hm n
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) H.mixed.lt
  refine H.closed.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun n => ?_)
    (.of_forall fun N => (pow_mem (mem N) (p ^ N)).2 f hf)
  by_cases hn : ∃ k, (p ^ 2) ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [pTypical_pow, mul_div_right_comm, div_self (pow_ne_zero _ H.mixed.ne)]
    refine .mul_const _ (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun N => ?_) t))
    choose z a b using (h1 · k)
    have l : ‖(∏ n ∈ range N, m n) ((p ^ 2) ^ k) - 1‖ ≤ ‖(p : K)‖ := by
      simpa [a] using norm_int_le (p := p) (K := K) (z := ∏ n ∈ range N, z n - 1) (by simp [b])
    simpa using (H.mixed.pow_sub ((mem N).1 _) norm_one.le l (le_refl N)).trans
      (mul_le_of_le_one_right (by simp) (l.trans H.mixed.lt.le))
  · rw [typ_eq_zero_of_not_pow _ hn, ← zero_mul (f n)]
    refine .mul_const _ (squeeze_zero_norm' ((eventually_gt_atTop n).mono fun N hN => ?_) t)
    grw [← mul_prod_erase _ _ (mem_range.2 hN), Pi.pow_apply, norm_pow, Pi.mul_apply, norm_mul, h0 n hn,
      (prod_mem (t := (range N).erase n) fun n _ => hm n).1 n, mul_one]
    exact pow_le_pow_of_le_one (norm_nonneg _) H.mixed.lt.le (Nat.lt_pow_self hp.out.one_lt).le

theorem ghost {β : ℕ → K} (h : typ p β ∈ M) (h1 : β 0 = 1) : Ghost p (p ^ 2) (M.comap (typ p)) β where
  ne := H.mixed.ne
  lt := H.mixed.lt
  two := one_lt_q
  mem := h
  one := h1
  le b hb := pTypical_one (p := p) b ▸ H.le _ hb
  closed b h := by
    choose a ha e using h
    rw [AddSubgroup.mem_comap]
    refine H.closed.mem_of_tendsto (b := atTop) (f := fun N => typ p (a N)) (tendsto_pi_nhds.2 fun n => ?_) (.of_forall ha)
    obtain ⟨k, rfl⟩ | hn := em (∃ k, (p ^ 2) ^ k = n)
    · exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => by rw [pTypical_pow, pTypical_pow, e N k hN]
    · simp [typ_eq_zero_of_not_pow _ hn]
  teich {x b} hx hb := by
    rw [AddSubgroup.mem_comap]
    convert H.rescale hx _ hb using 1
    ext n
    obtain ⟨k, rfl⟩ | hn := em (∃ k, (p ^ 2) ^ k = n)
    · simp only [pTypical_pow, mul_div_assoc]
    · simp [typ_eq_zero_of_not_pow _ hn]
  ver {a b} a0 e := by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, ← H.expand (typ p b)]
    refine iff_of_eq (congrArg _ (funext fun n => ?_))
    have q0 : 0 < p ^ 2 := one_pos.trans one_lt_q
    obtain ⟨_ | k, rfl⟩ | hn := em (∃ k, (p ^ 2) ^ k = n)
    · simp [pTypical_one, a0, hp.out.ne_one]
    · rw [pTypical_pow, pow_succ' (p ^ 2), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ q0, pTypical_pow, e, pow_succ',
        mul_div_mul_left _ _ H.mixed.ne]
    · rw [typ_eq_zero_of_not_pow _ hn, eq_comm, ite_eq_right_iff]
      exact fun d => typ_eq_zero_of_not_pow _ fun ⟨k, e⟩ => hn ⟨k + 1, by rw [pow_succ, e, Nat.div_mul_cancel d]⟩

end Logs
end ArtinSoluble.L.Op.EllipticFunctions.Cartier
