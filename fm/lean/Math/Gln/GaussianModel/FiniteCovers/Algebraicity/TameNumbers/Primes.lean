import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.TameIntegers
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.ChebyshevPrimeCount

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Index

variable {I : Index} {X : Type*} [Plots I X]

namespace Index.P
variable (p : I.P) {q : I.P} {M N : I.Z} {θ θ' t : I.K}

theorem out_prime : ∀ᶠ i in I.𝒰, (p.out i).Prime := p.prime

theorem out_val : ∀ᶠ i in I.𝒰, p.val.out i = p.out i :=
  p.prime.mono fun _ h => (Int.toNat_of_nonneg (by have := h.pos; omega)).symm

theorem out_of {k : I → ℕ} (h h') : ∀ᶠ i in I.𝒰, (of k h h').out i = k i :=
  (Z.out_mk (N := fun i => k i) (by simpa [Short] using Tame.div_U h' |>.tame)).mono fun _ => congrArg Int.toNat

theorem eq_iff_out {p : I.P} : p = q ↔ ∀ᶠ i in I.𝒰, p.out i = q.out i :=
  ⟨fun e => by simp [e], fun e => P.ext (Z.eq_iff_out.2 (((e.and p.out_val).and q.out_val).mono fun _ k => by omega))⟩

theorem is_log : I.IsTameRepresentative (fun i => Real.log (p.out i)) p.log := p.tame.is

theorem half_le_log : 1 / 2 ≤ p.log :=
  (I.is_one.div (I.is_ofNat 2) two_ne_zero).le p.is_log <| p.out_prime.mono fun i h => by
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (Nat.ofNat_le_cast.2 h.two_le)]

@[bound] theorem log_pos : 0 < p.log := one_half_pos.trans_le p.half_le_log
@[simp] theorem size_val : p.val.size = 0 := (Z.is_size_of p.out_val).unique (is_zero_iff.2 p.is_log.tame.div_U) (by simp)

theorem dvd_iff_out : p.val ∣ N ↔ ∀ᶠ i in I.𝒰, (p.out i : ℤ) ∣ N.out i :=
  Z.dvd_iff_out.trans (eventually_congr (p.out_val.mono fun _ e => by rw [e]))

theorem prime_val : Prime p.val := by
  have h := (p.out_val.and p.out_prime).mono fun _ k => k.1 ▸ Nat.prime_iff_prime_int.1 k.2
  refine ⟨Z.ne_zero_iff.2 (h.mono fun _ k => k.ne_zero), fun u => ?_, fun M N d => ?_⟩
  · obtain ⟨i, a, b, c⟩ := (h.and ((Z.dvd_iff_out.1 (u.dvd (a := 1))).and (Z.out_one I))).exists
    exact a.not_dvd_one (c ▸ b)
  · rw [Z.dvd_iff_out, Z.dvd_iff_out, ← Ultrafilter.eventually_or]
    filter_upwards [h, Z.dvd_iff_out.1 d, M.out_mul N] with i a b c using a.dvd_or_dvd (c ▸ b)

def const (I : Index) (k : ℕ) (h : k.Prime) : I.P := of (fun _ => k) (.of_forall fun _ => h) (I.tame_const _)

@[simp] theorem has_const {k h Q} : (const I k h).Has Q ↔ Q k :=
  (eventually_congr ((out_of _ _).mono fun _ e => (congrArg Q e).to_iff)).trans eventually_const

theorem log_const {k h} : (const I k h).log = I.real (Real.log k) :=
  (is_log _).unique (I.is_const _) ((out_of _ _).mono fun _ => congrArg fun n : ℕ => Real.log n)

def IsPow (N : I.Z) : Prop := ∀ᶠ i in I.𝒰, ∃ k : ℕ, N.out i = p.out i ^ k

private theorem short_pow {k : I → ℕ} (h : I.Tame fun i => k i / I.U i) : I.Short fun i => p.out i ^ k i := by
  simpa [Short, div_mul_eq_mul_div] using h.mul p.is_log.tame

private theorem short_floor {f : I → ℝ} (h : I.Tame f) : I.Short fun i => p.out i ^ ⌊f i * I.U i⌋₊ :=
  short_pow p <| (h.is.abs.floor_div (abs_nonneg _)).tame.of_le <| .of_forall fun i => by
    have := I.U_pos i
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact le_abs_self _

theorem size_of_out {k : I → ℕ} (e : ∀ᶠ i in I.𝒰, N.out i = p.out i ^ k i) (s : I.IsTameRepresentative (fun i => k i / I.U i) θ) :
    N.size = θ * p.log := (Z.is_size_of e).unique (s.mul p.is_log) (by simp [div_mul_eq_mul_div])

theorem out_pow (θ : I.K) : ∀ᶠ i in I.𝒰, (p.pow θ).out i = p.out i ^ ⌊θ.out i * I.U i⌋₊ :=
  Z.out_mk (short_floor p θ.is_out.tame)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.K.is_floor_div (h : 0 ≤ θ) : I.IsTameRepresentative (fun i => ⌊θ.out i * I.U i⌋₊ / I.U i) θ :=
  θ.is_out.floor_div h

theorem size_pow (h : 0 ≤ θ) : (p.pow θ).size = θ * p.log := p.size_of_out (p.out_pow θ) (K.is_floor_div h)
theorem isPow_pow (θ : I.K) : p.IsPow (p.pow θ) := (p.out_pow θ).mono fun _ e => ⟨_, e⟩
theorem isPow_val : p.IsPow p.val := p.out_val.mono fun _ e => ⟨1, by simp [e]⟩
theorem isPow_one : p.IsPow 1 := (Z.out_one I).mono fun _ e => ⟨0, e⟩

theorem pow_mul_dvd (h : 0 ≤ θ) (h' : 0 ≤ θ') : p.pow θ * p.pow θ' ∣ p.pow (θ + θ') := Z.dvd_iff_out.2 <| by
  filter_upwards [p.out_pow θ, p.out_pow θ', p.out_pow (θ + θ'), θ.out_add θ', (p.pow θ).out_mul (p.pow θ'), K.out_nonneg h,
    K.out_nonneg h'] with i a b c d e x y
  have := I.U_pos i
  rw [e, a, b, c, d, ← pow_add, add_mul]
  exact _root_.pow_dvd_pow _ (Nat.le_floor (by push_cast; gcongr <;> exact Nat.floor_le (by positivity)))

theorem pow_dvd_pow (h : θ ≤ θ') : p.pow θ ∣ p.pow θ' := Z.dvd_iff_out.2 <| by
  filter_upwards [p.out_pow θ, p.out_pow θ', K.le_iff_out.1 h] with i a b le
  exact a ▸ b ▸ _root_.pow_dvd_pow _ (Nat.floor_mono (mul_le_mul_of_nonneg_right le (I.U_pos i).le))

def ofSize (t : I.K) : I.Z := .mk fun i => p.out i ^ ⌊t.out i * I.U i / Real.log (p.out i)⌋₊

theorem out_ofSize (t : I.K) : ∀ᶠ i in I.𝒰, (p.ofSize t).out i = p.out i ^ ⌊t.out i * I.U i / Real.log (p.out i)⌋₊ :=
  Z.out_mk (by simpa only [div_mul_eq_mul_div] using short_floor p (t.is_out.div p.is_log p.log_pos.ne').tame)

theorem size_ofSize (h : 0 ≤ t) : (p.ofSize t).size = t := by
  refine (p.size_of_out (p.out_ofSize t) ?_).trans (div_mul_cancel₀ t p.log_pos.ne')
  simpa only [div_mul_eq_mul_div] using (t.is_out.div p.is_log p.log_pos.ne').floor_div (div_nonneg h p.log_pos.le)

theorem isPow_ofSize (t : I.K) : p.IsPow (p.ofSize t) := (p.out_ofSize t).mono fun _ e => ⟨_, e⟩

namespace IsPow
variable {p}

theorem ne_zero (h : p.IsPow N) : N ≠ 0 :=
  Z.ne_zero_iff.2 ((h.and p.out_prime).mono fun _ ⟨⟨_, e⟩, k⟩ => by simp [e, k.ne_zero])

theorem mul (h : p.IsPow M) (k : p.IsPow N) : p.IsPow (M * N) :=
  ((h.and k).and (M.out_mul N)).mono fun _ ⟨⟨⟨m, a⟩, n, b⟩, e⟩ => ⟨m + n, by rw [e, a, b, pow_add]⟩

theorem npow (h : p.IsPow N) (n : I.N) : p.IsPow (N.npow n) :=
  (h.and (N.out_npow n)).mono fun i ⟨⟨m, a⟩, e⟩ => ⟨m * n.out i, by rw [e, a, pow_mul]⟩

theorem gcd (h : p.IsPow N) (M : I.Z) : p.IsPow (M.gcd N) :=
  ((h.and p.out_prime).and (M.out_gcd N)).mono fun i ⟨⟨⟨m, a⟩, k⟩, e⟩ => by
    obtain ⟨n, -, b⟩ := (Nat.dvd_prime_pow k (m := m)).1 (by simpa [a] using Int.gcd_dvd_natAbs_right (M.out i) (N.out i))
    exact ⟨n, by rw [e, a, b, Nat.cast_pow]⟩

theorem dvd_total (h : p.IsPow M) (k : p.IsPow N) : M ∣ N ∨ N ∣ M := by
  rw [Z.dvd_iff_out, Z.dvd_iff_out, ← Ultrafilter.eventually_or]
  exact (h.and k).mono fun i ⟨⟨m, a⟩, n, b⟩ => a ▸ b ▸ (le_total m n).imp (_root_.pow_dvd_pow _) (_root_.pow_dvd_pow _)

theorem dvd_of_size_lt (h : p.IsPow M) (k : p.IsPow N) (lt : M.size < N.size) : M ∣ N :=
  (h.dvd_total k).resolve_right fun d => (Z.size_le_of_dvd d h.ne_zero).not_gt lt

theorem isCoprime (h : p.IsPow M) (k : ¬p.val ∣ N) : IsCoprime M N := Z.isCoprime_iff_out.2 <| by
  rw [dvd_iff_out, ← Ultrafilter.eventually_not] at k
  exact ((h.and k).and p.out_prime).mono fun i ⟨⟨⟨m, a⟩, n⟩, pr⟩ =>
    a ▸ ((Nat.prime_iff_prime_int.1 pr).coprime_iff_not_dvd.2 n).pow_left

theorem isCoprime_of_ne (h : p.IsPow M) (k : q.IsPow N) (ne : p ≠ q) : IsCoprime M N := by
  have : ¬q.val ∣ p.val := fun d => ne <| eq_iff_out.2 <| by
    filter_upwards [q.dvd_iff_out.1 d, p.out_val, p.out_prime, q.out_prime] with i d e a b
    exact ((Nat.prime_dvd_prime_iff_eq b a).1 (Int.natCast_dvd_natCast.1 (e ▸ d))).symm
  exact h.isCoprime fun d => p.prime_val.2.1 ((k.isCoprime this).isUnit_of_dvd' d dvd_rfl)

end IsPow

@[simp] theorem pow_ne_zero (θ : I.K) : p.pow θ ≠ 0 := (p.isPow_pow θ).ne_zero
@[simp] theorem ofSize_ne_zero (t : I.K) : p.ofSize t ≠ 0 := (p.isPow_ofSize t).ne_zero

def part (N : I.Z) : I.Z := .mk fun i => p.out i ^ padicValInt (p.out i) (N.out i)

def rest (N : I.Z) : I.Z := N.quo (p.part N)

theorem out_part (N : I.Z) : ∀ᶠ i in I.𝒰, (p.part N).out i = p.out i ^ padicValInt (p.out i) (N.out i) :=
  Z.out_mk <| (N.short.abs.add (I.short_const 1)).mono <| .of_forall fun i => abs_le_abs_of_nonneg (by positivity) <| by
    rcases eq_or_ne (N.out i) 0 with e | n
    · simp [e]
    · exact (Int.le_of_dvd (abs_pos.2 n) ((dvd_abs _ _).2 (padicValInt_dvd _))).trans (by simp)

theorem isPow_part (N : I.Z) : p.IsPow (p.part N) := (p.out_part N).mono fun _ e => ⟨_, e⟩

theorem part_mul_rest (N : I.Z) : p.part N * p.rest N = N := Z.eq_iff_out.2 <| by
  filter_upwards [(p.part N).out_mul (p.rest N), N.out_quo (p.part N), p.out_part N] with i a b c
  rw [a, rest, b, c, Int.mul_tdiv_cancel' (padicValInt_dvd _)]

theorem not_dvd_rest (h : N ≠ 0) : ¬p.val ∣ p.rest N := fun d => by
  have d := Z.dvd_iff_out.1 ((mul_dvd_mul_left (p.part N) d).trans (p.part_mul_rest N).dvd)
  obtain ⟨i, d, a, b, c, pr, n⟩ := (d.and <| ((p.part N).out_mul p.val).and <| (p.out_part N).and <| p.out_val.and <|
    p.out_prime.and (Z.ne_zero_iff.1 h)).exists
  have := Fact.mk pr
  rw [a, b, c, ← pow_succ, padicValInt_dvd_iff] at d
  omega

theorem size_part_add (h : N ≠ 0) : (p.part N).size + (p.rest N).size = N.size := by
  rw [← Z.size_mul (p.isPow_part N).ne_zero (right_ne_zero_of_mul ((p.part_mul_rest N).trans_ne h)), part_mul_rest]

end Index.P

section
variable {f : X → I.P}

theorem Internal.indexedP (h : Internal f) : Indexed fun x => (f x).out :=
  (Internal.indexedZ (f := fun x => (f x).val) ⟨fun p => h.plot p⟩).map fun _ => Int.toNat

theorem Indexed.internalP {k : X → I → ℕ} (h : Indexed k) (e : ∀ x, ∀ᶠ i in I.𝒰, (f x).out i = k x i) : Internal f :=
  ⟨fun p => (((h.congr e).map fun _ n => (n : ℤ)).internalZ fun x => (f x).out_val).plot p⟩

instance instDiscreteP : Discrete I.P := ⟨_, _, internal_id.indexedP, fun _ _ => P.eq_iff_out.2⟩

theorem Internal.indexedSet {s : X → PrimeSet I} (h : Internal s) : Indexed fun x => (s x).set := ⟨fun p => h.plot p⟩

theorem Indexed.internalPrimeSet {s : X → PrimeSet I} {k : X → I → Finset ℕ} (h : Indexed k)
    (e : ∀ x, ∀ᶠ i in I.𝒰, (s x).set i = k x i) : Internal s := ⟨fun p => (h.congr e).plot p⟩

namespace Internal

@[fun_prop] theorem primeVal (h : Internal f) : Internal fun x => (f x).val := ⟨fun p => h.plot p⟩

@[fun_prop] theorem primeLog (h : Internal f) : Internal fun x => (f x).log :=
  (h.indexedP.map fun _ n => Real.log n).internal_of_is fun _ => P.is_log _

@[fun_prop] theorem primePow {θ : X → I.K} (h : Internal f) (k : Exact θ) : Internal fun x => (f x).pow (θ x) :=
  (h.indexedP.map₂ k.indexed fun i n a => (n : ℤ) ^ ⌊a * I.U i⌋₊).internalZ fun _ => P.out_pow _ _

@[fun_prop] theorem ofSize {t : X → I.K} (h : Internal f) (k : Exact t) : Internal fun x => (f x).ofSize (t x) :=
  (h.indexedP.map₂ k.indexed fun i n a => (n : ℤ) ^ ⌊a * I.U i / Real.log n⌋₊).internalZ fun _ => P.out_ofSize _ _

@[fun_prop] theorem part {N : X → I.Z} (h : Internal f) (k : Internal N) : Internal fun x => (f x).part (N x) :=
  (h.indexedP.map₂ k.indexedZ fun _ n a => (n : ℤ) ^ padicValInt n a).internalZ fun _ => P.out_part _ _

@[fun_prop] theorem rest {N : X → I.Z} (h : Internal f) (k : Internal N) : Internal fun x => (f x).rest (N x) :=
  k.quo (h.part k)

@[fun_prop] theorem has (h : Internal f) (Q : ℕ → Prop) : InternalSet fun x => (f x).Has Q :=
  (h.indexedP.map fun _ => Q).internalSet fun _ => .rfl

@[fun_prop] theorem mem {s : X → PrimeSet I} (k : Internal s) (h : Internal f) : InternalSet fun x => f x ∈ s x :=
  (h.indexedP.map₂ k.indexedSet fun _ n S => n ∈ S).internalSet fun _ => .rfl

end Internal
end

namespace PrimeSet
variable (s : PrimeSet I) {s' : PrimeSet I} {p q : I.P} {L ε : I.K} {Q : I.P → Prop}

theorem mem_def : p ∈ s ↔ ∀ᶠ i in I.𝒰, p.out i ∈ s.set i := .rfl

def get (k : I → ℕ) : I.P :=
  s.family.val fun i => if h : k i ∈ s.set i then ⟨_, h⟩ else ⟨_, (s.nonempty i).choose_spec⟩

theorem out_family (j : ∀ i, s.set i) : ∀ᶠ i in I.𝒰, (s.family.val j).out i = j i :=
  P.out_of (.of_forall fun i => s.prime i _ (j i).2) (s.tame _ fun i => (j i).2)

theorem family_mem (j : ∀ i, s.set i) : s.family.val j ∈ s := (s.out_family j).mono fun i e => e ▸ (j i).2
theorem get_mem (k : I → ℕ) : s.get k ∈ s := s.family_mem _

theorem out_get {k : I → ℕ} (h : ∀ᶠ i in I.𝒰, k i ∈ s.set i) : ∀ᶠ i in I.𝒰, (s.get k).out i = k i :=
  ((s.out_family _).and h).mono fun _ e => e.1.trans (congrArg Subtype.val (dite_eq_left e.2))

theorem get_out (h : p ∈ s) : s.get p.out = p := P.eq_iff_out.2 (s.out_get h)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Indexed.get {k : X → I → ℕ} (h : Indexed k) (s : PrimeSet I) : Internal fun x => s.get (k x) :=
  s.family.plot.internal.comp (h.map (B := fun i => s.set i) fun i k =>
    if h : k ∈ s.set i then ⟨_, h⟩ else ⟨_, (s.nonempty i).choose_spec⟩).internal

@[simp] theorem mem_family : p ∈ s.family ↔ p ∈ s := ⟨fun ⟨j, e⟩ => e ▸ s.family_mem j, fun h => ⟨_, s.get_out h⟩⟩
theorem exists_mem : ∃ p, p ∈ s := ⟨_, s.get_mem 0⟩

theorem eventually_forall {R : I → ℕ → Prop} :
    (∀ᶠ i in I.𝒰, ∀ k ∈ s.set i, R i k) ↔ ∀ p ∈ s, ∀ᶠ i in I.𝒰, R i (p.out i) := by
  have (i : I) := (s.nonempty i).to_subtype
  refine ⟨fun h p m => (h.and m).mono fun _ k => k.1 _ k.2, fun h => ?_⟩
  exact ((I.eventually_forall (Q := fun i (j : s.set i) => R i j)).2 fun j =>
    ((h _ (s.family_mem j)).and (s.out_family j)).mono fun _ k => k.2 ▸ k.1).mono fun _ h k m => h ⟨k, m⟩

theorem exists_is {f : I.P → I.K} (hf : Internal f) : ∃ r : I → ℕ → ℝ, ∀ p ∈ s, I.IsTameRepresentative (fun i => r i (p.out i)) (f p) :=
  (hf.plot (indexed_id.get s).isPlot).imp fun r e p m => by simpa only [s.get_out m] using e p.out

theorem is_mean {f : I.P → I.K} {r : I → ℕ → ℝ} (h : ∀ p ∈ s, I.IsTameRepresentative (fun i => r i (p.out i)) (f p)) :
    I.IsTameRepresentative (fun i => (∑ k ∈ s.set i, r i k) / (s.set i).card) (s.family.mean f) :=
  (s.family.is_mean (r := fun i (j : s.set i) => r i j) fun j =>
    (h _ (s.family_mem j)).congr ((s.out_family j).mono fun i => congrArg (r i))).congr <|
      .of_forall fun i => congr($((s.set i).sum_coe_sort (r i)) / ($(Fintype.card_coe (s.set i)) : ℝ))

theorem is_logCard : I.IsTameRepresentative (fun i => Real.log (s.set i).card) s.logCard := by
  choose p m le using fun i => (s.set i).exists_max_image id (s.nonempty i)
  refine ((s.tame p m).of_le (.of_forall fun i => ?_)).is
  rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
  refine Real.log_le_log (by simpa using s.nonempty i) (Nat.cast_le.2 ?_)
  simpa using Finset.card_le_card (t := .Ioc 0 (p i)) fun k h => Finset.mem_Ioc.2 ⟨(s.prime i k h).pos, le i k h⟩

theorem set_card_pos (i : I) : (0 : ℝ) < (s.set i).card := by simpa using s.nonempty i

theorem logCard_nonneg : 0 ≤ s.logCard := I.is_zero.le s.is_logCard (.of_forall fun _ => Real.log_natCast_nonneg _)

theorem few_iff_mul_logCard_le : s.IsSparsePrimeSet ↔ ∀ n : ℕ, n * s.logCard ≤ I.logU := by
  refine ⟨fun h n => ((I.is_natCast n).mul s.is_logCard).le I.isTameRepresentative_logU ((Tame.pow h n).lt_U.mono fun i k => ?_),
    fun h => (s.is_logCard.exp h).tame.mono (.of_forall fun i => by rw [Real.exp_log (s.set_card_pos i)])⟩
  exact Real.log_pow .. ▸ Real.log_le_log (pow_pos (s.set_card_pos i) n) (lt_of_abs_lt k).le

@[fun_prop] theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Internal.logCard {s : X → PrimeSet I} (h : Internal s) :
    Internal fun x => (s x).logCard :=
  (h.indexedSet.map fun _ S => Real.log S.card).internal_of_is fun _ => is_logCard _

open Classical in
def card : I.N := if h : s.IsSparsePrimeSet then .mk _ h else 0

theorem is_card (h : s.IsSparsePrimeSet) : I.IsTameRepresentative (fun i => (s.set i).card) s.card.val := by
  simpa only [card, h, dite_true] using N.is_mk h

theorem card_pos (h : s.IsSparsePrimeSet) : 0 < s.card :=
  N.val_pos.1 (one_pos.trans_le (I.is_one.le (s.is_card h) (by simp [s.nonempty])))

theorem logCard_eq (h : s.IsSparsePrimeSet) : s.logCard = s.card.val.log := ((s.is_card h).log (s.card_pos h)).eq

theorem exists_list (h : s.IsSparsePrimeSet) : ∃ (e : I.N → I.P) (k : I.P → I.N), Internal e ∧ Internal k ∧ (∀ j, e j ∈ s) ∧
    (∀ j < s.card, k (e j) = j) ∧ (∀ p ∈ s, k p < s.card ∧ e (k p) = p) ∧
    ∀ f : I.P → I.K, Internal f → s.card.val * s.family.mean f = s.card.sum fun j => f (e j) := by
  have list (S : Finset ℕ) : ∃ a b : ℕ → ℕ, (∀ j < S.card, a j ∈ S ∧ b (a j) = j) ∧ ∀ p ∈ S, b p < S.card ∧ a (b p) = p :=
    ⟨fun j => if h : j < S.card then S.equivFin.symm ⟨j, h⟩ else 0, fun p => if h : p ∈ S then S.equivFin ⟨p, h⟩ else 0,
      fun j h => by simp [h], fun p h => by simp [h]⟩
  choose a b ha hb using fun i => list (s.set i)
  have c := N.out_of_is (s.is_card h)
  have lt {j} (l : j < s.card) := ((N.lt_iff_out.1 l).and c).mono fun i k => ha i _ (k.2 ▸ k.1)
  have out {j} (l : j < s.card) := s.out_get ((lt l).mono fun _ => And.left)
  have back {p} (m : p ∈ s) := N.eventually_out_clip_eq (n := s.card) ((c.and m).mono fun i k => k.1 ▸ (hb i _ k.2).1.le)
  refine ⟨_, _, (internal_id.indexedN.map a).get s, (internal_const s.card).clip (internal_id.indexedP.map b),
    fun _ => s.get_mem _, fun j l => N.eq_iff_out.2 ?_, fun p m => ?_, fun f hf => ?_⟩
  · filter_upwards [back (s.get_mem fun i => a i (j.out i)), out l, lt l] with i x y z using by rw [x, y, z.2]
  · have l : (s.card.clip fun i => b i (p.out i)) < s.card := N.lt_iff_out.2 <| by
      filter_upwards [back m, c, m] with i x y z using x ▸ y ▸ (hb i _ z).1
    refine ⟨l, P.eq_iff_out.2 ?_⟩
    filter_upwards [out l, back m, m] with i x y z using by rw [x, y, (hb i _ z).2]
  · obtain ⟨r, e⟩ := s.exists_is hf
    refine ((s.is_card h).mul (s.is_mean e)).unique (s.card.is_sum (r := fun i j => r i (a i j)) fun j l =>
      (e _ (s.get_mem _)).congr ((out l).mono fun i => congrArg (r i))) (c.mono fun i k => ?_)
    rw [k, mul_div_cancel₀ _ (s.set_card_pos i).ne']
    exact Finset.sum_nbij' (b i) (a i) (by grind) (by grind) (by grind) (by grind) (by grind)

theorem exists_single (p : I.P) : ∃ s : PrimeSet I, ∀ᶠ i in I.𝒰, s.set i = {p.out i} := by
  have e : ∀ᶠ i in I.𝒰, (if (p.out i).Prime then p.out i else 2) = p.out i := p.out_prime.mono fun _ h => by simp [h]
  refine ⟨⟨fun i => {if (p.out i).Prime then p.out i else 2}, by simp, fun i => ?_, fun k h => ?_⟩, e.mono fun _ => Finset.singleton_inj.2⟩
  · split_ifs with h <;> simp [h, Nat.prime_two]
  · exact p.is_log.tame.mono (e.mono fun i e => by rw [Finset.mem_singleton.1 (h i), e])

def single (p : I.P) : PrimeSet I := (exists_single p).choose

theorem single_set (p : I.P) : ∀ᶠ i in I.𝒰, (single p).set i = {p.out i} := (exists_single p).choose_spec

@[simp] theorem mem_single : q ∈ single p ↔ q = p :=
  (eventually_congr ((single_set p).mono fun _ e => by simp [e])).trans P.eq_iff_out.symm

@[simp] theorem logCard_single (p : I.P) : (single p).logCard = 0 :=
  (is_logCard _).unique I.is_zero ((single_set p).mono fun _ e => by simp [e])

@[simp] theorem few_singleton_prime (p : I.P) : (single p).IsSparsePrimeSet := (I.tame_const 1).mono ((single_set p).mono fun _ e => by simp [e])

@[simp] theorem mean_single (p : I.P) (f : I.P → I.K) : (single p).family.mean f = f p :=
  (Family.mean_congr _ (by simp)).trans (Family.mean_const _ (f p))

theorem most_of_card {r : I → ℝ} (bad : I → Finset ℕ) (hr : I.IsTameRepresentative r ε) (le : ∀ᶠ i in I.𝒰, (bad i).card ≤ r i * (s.set i).card) :
    s.family.Most ε fun p => ∀ᶠ i in I.𝒰, p.out i ∉ bad i := by
  refine ⟨fun i => (bad i).subtype (· ∈ s.set i), (s.family.tame_share _).is.le hr (le.mono fun i k => ?_),
    fun j h => (h.and (s.out_family j)).mono fun i k => k.2 ▸ Finset.mem_subtype.not.1 k.1⟩
  change (((bad i).subtype (· ∈ s.set i)).card / Fintype.card (s.set i) : ℝ) ≤ _
  rw [Fintype.card_coe, div_le_iff₀ (s.set_card_pos i), Finset.card_subtype]
  exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans k

theorem exists_bad (h : s.family.Most ε Q) : ∃ (bad : I → Finset ℕ) (ε' : I.K), (∀ i, bad i ⊆ s.set i) ∧
    I.IsTameRepresentative (fun i => (bad i).card / (s.set i).card) ε' ∧ ε' ≤ ε ∧ ∀ p ∈ s, (∀ᶠ i in I.𝒰, p.out i ∉ bad i) → Q p := by
  obtain ⟨t : ∀ i, Finset (s.set i), le, k⟩ := h
  refine ⟨fun i => (t i).map (.subtype _), _, fun i _ => Finset.property_of_mem_map_subtype _,
    (s.family.tame_share t).is.congr (.of_forall fun i => ?_), le, fun p m n => ?_⟩
  · rw [Finset.card_map, ← Fintype.card_coe (s.set i)]
    rfl
  · obtain ⟨j, rfl⟩ := s.mem_family.2 m
    exact k j ((n.and (s.out_family j)).mono fun i h m => h.1 (h.2 ▸ Finset.mem_map_of_mem _ m))

theorem card_le_of_most {R : I → ℕ → Prop} [∀ i, DecidablePred (R i)] {c : ℝ}
    (h : s.family.Most ε fun p => ∀ᶠ i in I.𝒰, ¬R i (p.out i)) (lt : ε < I.real c) :
    ∀ᶠ i in I.𝒰, {k ∈ s.set i | R i k}.card ≤ c * (s.set i).card := by
  obtain ⟨bad, ε', -, e, le, k⟩ := s.exists_bad h
  filter_upwards [e.eventually_lt (I.is_const c) (le.trans_lt lt),
    (s.eventually_forall (R := fun i k => k ∉ bad i → ¬R i k)).2 fun p m => Ultrafilter.eventually_imp.2 (k p m)] with i a b
  exact (Nat.cast_le.2 (Finset.card_le_card (by grind))).trans ((div_le_iff₀ (s.set_card_pos i)).1 a.le)

theorem tiny_div (h : ¬s.IsSparsePrimeSet) {f : I → ℝ} (t : I.Tame f) : I.Tiny fun i => f i / (s.set i).card :=
  t.mul_tiny (by_contra fun n => h (by simpa [IsSparsePrimeSet] using tame_inv n))

theorem ae_notMem (h : ¬s.IsSparsePrimeSet) (few : s'.IsSparsePrimeSet) : ∀ᶠ p in s.family.ae, p ∉ s' :=
  (s.most_of_card s'.set (is_zero_iff.2 (s.tiny_div h few)) (.of_forall fun i =>
    (div_mul_cancel₀ _ (s.set_card_pos i).ne').ge)).mono fun _ _ => Ultrafilter.eventually_not.1

theorem ae_not_dvd (h : 2 * I.logU ≤ s.logCard) {N : I.Z} (hN : N ≠ 0) : ∀ᶠ p in s.family.ae, ¬p.val ∣ N := by
  have t : I.Tiny fun i => I.U i / (s.set i).card := by
    refine ⟨1 / 2, one_half_pos, ?_⟩
    filter_upwards [((I.is_ofNat 3).mul I.isTameRepresentative_logU).eventually_lt ((I.is_ofNat 2).mul s.is_logCard) (by linarith [I.logU_pos])] with i k
    have a := I.U_pos i
    have b := s.set_card_pos i
    rw [abs_of_pos (div_pos a b), Real.le_rpow_iff_log_le (div_pos a b) a, Real.log_div a.ne' b.ne']
    linarith
  refine (s.most_of_card (fun i => (N.out i).natAbs.primeFactors) (is_zero_iff.2 (((I.tame_const 2).mul N.short).mul_tiny t))
    ((Z.ne_zero_iff.1 hN).mono fun i n => ?_)).mono fun p _ k d => ?_
  · have le := (Finset.pow_card_le_prod _ (fun p => p) 2 fun p h => (Nat.prime_of_mem_primeFactors h).two_le).trans
      (Nat.le_of_dvd (Int.natAbs_pos.2 n) (Nat.prod_primeFactors_dvd _))
    have := Real.log_le_log (by positivity) (Nat.cast_le.2 le)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_natAbs, Int.cast_abs, Real.log_abs] at this
    rw [mul_assoc, div_mul_cancel₀ _ (s.set_card_pos i).ne', mul_assoc, div_mul_cancel₀ _ (I.U_pos i).ne']
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (N.out i).natAbs.primeFactors.card]
  · obtain ⟨i, a, b, c, d⟩ := (k.and <| p.out_prime.and <| (p.dvd_iff_out.1 d).and (Z.ne_zero_iff.1 hN)).exists
    exact a (Nat.mem_primeFactors.2 ⟨b, Int.natCast_dvd.1 c, by omega⟩)

theorem exists_set_eq {t : I → Finset ℕ} (h : ∀ᶠ i in I.𝒰, (t i).Nonempty ∧ t i ⊆ s.set i) :
    ∃ s' : PrimeSet I, ∀ᶠ i in I.𝒰, s'.set i = t i := by
  have (i : I) : ∃ u : Finset ℕ, u.Nonempty ∧ u ⊆ s.set i ∧ ((t i).Nonempty ∧ t i ⊆ s.set i → u = t i) :=
    (em ((t i).Nonempty ∧ t i ⊆ s.set i)).elim (fun k => ⟨_, k.1, k.2, fun _ => rfl⟩) fun k => ⟨_, s.nonempty i, le_rfl, k.elim⟩
  choose u a b e using this
  exact ⟨⟨u, a, fun i p m => s.prime i p (b i m), fun p m => s.tame p fun i => b i (m i)⟩, h.mono e⟩

theorem exists_subset (h : ¬s.IsSparsePrimeSet) (most : s.family.Most ε Q) (lt : ε < 1) {n : I.N} (pos : 0 < n) :
    ∃ s' : PrimeSet I, s'.IsSparsePrimeSet ∧ s'.card = n ∧ ∀ p ∈ s', p ∈ s ∧ Q p := by
  obtain ⟨bad, ε', sub, e, le, k⟩ := s.exists_bad most
  obtain ⟨t, ht⟩ := Eventually.choice (r := fun i t => t ⊆ s.set i \ bad i ∧ t.card = n.out i) <|
    (((is_zero_iff.2 (s.tiny_div h n.is_out.tame)).add e).eventually_lt I.is_one (by linarith)).mono fun i l => by
      rw [← add_div, div_lt_one (s.set_card_pos i), ← Nat.cast_add, Nat.cast_lt] at l
      exact Finset.exists_subset_card_eq (by rw [Finset.card_sdiff_of_subset (sub i)]; omega)
  obtain ⟨s', e⟩ := s.exists_set_eq (t := t) <| (ht.and (N.out_pos pos)).mono fun i h =>
    ⟨Finset.card_pos.1 (by omega), h.1.1.trans Finset.sdiff_subset⟩
  have c : I.IsTameRepresentative (fun i => (s'.set i).card) n.val := n.is_out.congr ((e.and ht).mono fun _ h => by rw [h.1, h.2.2])
  refine ⟨s', c.tame, N.val_inj.1 ((s'.is_card c.tame).eq.symm.trans c.eq), fun p m => ?_⟩
  exact (eventually_and.1 (((e.and ht).and m).mono fun i h => Finset.mem_sdiff.1 (h.1.2.1 (h.1.1 ▸ h.2)))).elim
    fun a b => ⟨a, k p a b⟩

theorem window_set (h : L.Large) : ∀ᶠ i in I.𝒰, (window L).set i = DivisibilityMarkings.window (L.out i) :=
  (h.tendsto.eventually card_window).mono fun i k => ite_eq_left <| Finset.nonempty_iff_ne_empty.2 fun e =>
    (Real.exp_pos (L.out i)).not_ge (by simpa [e] using k.1)

private theorem log_mem (h : L.Large) (mem : p ∈ window L) :
    ∀ᶠ i in I.𝒰, L.out i ≤ Real.log (p.out i) ∧ Real.log (p.out i) ≤ L.out i + 1 / 2 :=
  ((window_set h).and mem).mono fun _ k => (mem_window.1 (k.1 ▸ k.2)).2

theorem le_log (h : L.Large) (mem : p ∈ window L) : L ≤ p.log :=
  L.is_out.le p.is_log ((log_mem h mem).mono fun _ => And.left)

theorem log_le (h : L.Large) (mem : p ∈ window L) : p.log ≤ L + 1 / 2 :=
  p.is_log.le (L.is_out.add (I.is_one.div (I.is_ofNat 2) two_ne_zero)) ((log_mem h mem).mono fun _ => And.right)

theorem abs_logCard_sub (h : L.Large) : |(window L).logCard - (L - L.log)| ≤ 5 := by
  refine ((window L).is_logCard.sub (L.is_out.sub L.is_log)).abs.le (I.is_ofNat 5) ?_
  filter_upwards [h.tendsto.eventually card_window, window_set h, K.out_pos h.pos] with i k e pos
  have := (window L).set_card_pos i
  rw [← e] at k
  have a := Real.log_le_log (by positivity) k.1
  have b := Real.log_le_log (by positivity) k.2
  simp (disch := positivity) only [Real.log_mul, Real.log_exp, Real.log_pow, Nat.cast_ofNat] at a b
  exact abs_le.2 ⟨by linarith [Real.log_two_lt_d9], by linarith [Real.log_two_lt_d9]⟩

theorem le_logCard (h : L.Large) : L - L.log - 5 ≤ (window L).logCard := by
  linarith [neg_le_of_abs_le (abs_logCard_sub h)]

theorem logCard_le (h : L.Large) : (window L).logCard ≤ L - L.log + 5 := by
  linarith [le_of_abs_le (abs_logCard_sub h)]

theorem half_le_logCard (h : L.Large) : L / 2 ≤ (window L).logCard := by
  have : 4 * L.log ≤ L := by simpa using h.mul_log_pow_le 4 1
  linarith [le_logCard h, h.ofNat_le 20]

theorem not_isSparsePrimeSet_window (h : I.logU ≤ L) : ¬(window L).IsSparsePrimeSet := fun k => by
  have : 3 * (window L).logCard ≤ I.logU := (window L).few_iff_mul_logCard_le.1 k 3
  linarith [half_le_logCard (I.large_logU.mono h), I.logU_pos]

theorem has_of_mem {R : ℕ → Prop} (h : L.Large) (mem : p ∈ window L) (all : ∀ᶠ k in atTop, k.Prime → R k) : p.Has R := by
  have t : Tendsto p.out I.𝒰 atTop := tendsto_natCast_atTop_iff.1 <|
    tendsto_atTop_mono (fun i => Real.log_le_self (p.out i).cast_nonneg) (p.is_log.large_iff.1 (h.mono (le_log h mem)))
  exact p.out_prime.mp (t.eventually all)

theorem most_has {R : ℕ → Prop} [DecidablePred R] {c : ℝ} (h : L.Large)
    (share : ∀ᶠ L in atTop, c * (DivisibilityMarkings.window L).card ≤ {p ∈ DivisibilityMarkings.window L | R p}.card) :
    (window L).family.Most (1 - I.real c) (·.Has R) := by
  refine ((window L).most_of_card (fun i => {p ∈ (window L).set i | ¬R p}) (I.is_one.sub (I.is_const c)) ?_).mono
    fun p m k => (k.and ((mem_family _).1 m)).mono fun i k => by simpa [k.2] using k.1
  filter_upwards [h.tendsto.eventually share, window_set h] with i k e
  have := Finset.card_filter_add_card_filter_not (s := DivisibilityMarkings.window (L.out i)) R
  rify at this
  rw [e]
  linarith

end PrimeSet

theorem Index.Z.exists_coprime {N : I.Z} (hN : N ≠ 0) (s : PrimeSet I) {t : I.K} (pos : 0 ≤ t) :
    ∃ u : I.Z, u ≠ 0 ∧ u.size = t ∧ IsCoprime u N ∧ ∀ p ∈ s, ¬p.val ∣ u := by
  obtain ⟨m, -, max⟩ := s.family.exists_max P.log
  have large : (4 * I.logU + m.log).Large := I.large_logU.mono (by linarith [m.log_pos, I.logU_pos])
  obtain ⟨q, mem, n⟩ := Family.Most.exists ((PrimeSet.window (4 * I.logU + m.log)).ae_not_dvd
    (by linarith [PrimeSet.half_le_logCard large, m.log_pos]) hN) one_pos
  refine ⟨q.ofSize t, by simp, q.size_ofSize pos, (q.isPow_ofSize t).isCoprime n, fun p h d => ?_⟩
  refine p.prime_val.2.1 (((q.isPow_ofSize t).isCoprime_of_ne p.isPow_val ?_).isUnit_of_dvd' d dvd_rfl)
  rintro rfl
  linarith [max q (by simpa), PrimeSet.le_log (p := q) large (by simpa using mem), I.logU_pos]

theorem Index.Z.exists_size {t : I.K} (pos : 0 ≤ t) : ∃ u : I.Z, u ≠ 0 ∧ u.size = t :=
  ⟨(P.const I 2 Nat.prime_two).ofSize t, by simp, P.size_ofSize _ pos⟩

end FiniteCoverTheory.DivisibilityMarkings
