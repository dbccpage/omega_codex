import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.LogarithmLatticeDefs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PadicDivisibilityPowers

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicInt_maximalIdeal_pow_smul_top_key (n : ℕ) :
    ((IsLocalRing.maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p]) =
      Ideal.span {(p : ℤ_[p]) ^ n} := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]

theorem padicInt_eq_zero_of_forall_pow_dvd₃ {x : ℤ_[p]} (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  have H : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] := inferInstance
  apply H.haus x
  intro n
  rw [padicInt_maximalIdeal_pow_smul_top_key, SModEq.sub_mem, sub_zero, Ideal.mem_span_singleton]
  exact h n

theorem padicInt_pow_dvd_sub_of_dvd_succ_sub {c : ℕ → ℤ_[p]} {a : ℕ} (h : ∀ j, (p : ℤ_[p]) ^ (j + a) ∣ c (j + 1) - c j) :
    ∀ n k, (p : ℤ_[p]) ^ (n + a) ∣ c (n + k) - c n := by
  intro n k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (p : ℤ_[p]) ^ (n + a) ∣ c (n + k + 1) - c (n + k) :=
      (pow_dvd_pow _ (by omega)).trans (h (n + k))
    have e : c (n + (k + 1)) - c n = (c (n + k + 1) - c (n + k)) + (c (n + k) - c n) := by
      rw [← add_assoc]; ring
    rw [e]; exact dvd_add h1 ih

theorem padicInt_exists_lim_of_pow_dvd_sub {c : ℕ → ℤ_[p]} {a : ℕ} (h : ∀ j, (p : ℤ_[p]) ^ (j + a) ∣ c (j + 1) - c j) :
    ∃ L : ℤ_[p], ∀ n, (p : ℤ_[p]) ^ (n + a) ∣ L - c n := by
  have H : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] := inferInstance
  obtain ⟨L, hL⟩ := H.prec (f := c) (by
    intro m n hmn
    rw [padicInt_maximalIdeal_pow_smul_top_key, SModEq.sub_mem, Ideal.mem_span_singleton]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have := padicInt_pow_dvd_sub_of_dvd_succ_sub h m k
    rw [← neg_sub, dvd_neg]; exact (pow_dvd_pow _ (by omega)).trans this)
  refine ⟨L, fun n => ?_⟩
  have h1 := hL (n + a)
  rw [padicInt_maximalIdeal_pow_smul_top_key, SModEq.sub_mem, Ideal.mem_span_singleton] at h1
  have h2 := padicInt_pow_dvd_sub_of_dvd_succ_sub h n a
  have e : L - c n = -(c (n + a) - L) + (c (n + a) - c n) := by ring
  rw [e]; exact dvd_add (dvd_neg.mpr ((pow_dvd_pow _ (by omega)).trans h1)) h2

variable {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]

theorem pDiv_zero (k : ℕ) : IsDivisibleByPrimePow p k (0 : AA) := ⟨0, by simp⟩

theorem pDiv_zero_left (Y : AA) : IsDivisibleByPrimePow p 0 Y := ⟨Y, by simp⟩

theorem pDiv_pow_smul_self (k : ℕ) (y : AA) : IsDivisibleByPrimePow p k (((p : ℤ_[p]) ^ k) • y) := ⟨y, rfl⟩

theorem pDiv_add {k : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p k Y) (h2 : IsDivisibleByPrimePow p k Z) : IsDivisibleByPrimePow p k (Y + Z) := by
  obtain ⟨y, rfl⟩ := h1; obtain ⟨z, rfl⟩ := h2; exact ⟨y + z, by rw [smul_add]⟩

theorem pDiv_neg {k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (-Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨-y, by rw [smul_neg]⟩

theorem pDiv_sub {k : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p k Y) (h2 : IsDivisibleByPrimePow p k Z) : IsDivisibleByPrimePow p k (Y - Z) := by
  rw [sub_eq_add_neg]; exact pDiv_add h1 (pDiv_neg h2)

theorem pDiv_mul_left {k : ℕ} (x : AA) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (x * Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨x * y, by rw [mul_smul_comm]⟩

theorem pDiv_mul_right {k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p k Y) (x : AA) : IsDivisibleByPrimePow p k (Y * x) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨y * x, by rw [smul_mul_assoc]⟩

theorem pDiv_smul {k : ℕ} (a : ℤ_[p]) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (a • Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨a • y, by rw [smul_comm]⟩

theorem pDiv_of_le {j k : ℕ} (hjk : j ≤ k) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p j Y := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨((p : ℤ_[p]) ^ (k - j)) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hjk]

theorem pDiv_add_pow_smul (a : ℕ) {k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p k Y) :
    IsDivisibleByPrimePow p (a + k) (((p : ℤ_[p]) ^ a) • Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨y, by rw [smul_smul, ← pow_add]⟩

theorem pDiv_mul {a b : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p a Y) (h2 : IsDivisibleByPrimePow p b Z) : IsDivisibleByPrimePow p (a + b) (Y * Z) := by
  obtain ⟨y, rfl⟩ := h1; obtain ⟨z, rfl⟩ := h2
  exact ⟨y * z, by rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]⟩

theorem smul_cast (n : ℕ) (W : AA) : (n : ℤ_[p]) • W = (n : AA) * W := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

section Free
variable [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

theorem pDiv_iff_forall_pow_dvd_repr {k : ℕ} {Y : AA} : IsDivisibleByPrimePow p k Y ↔
    ∀ i, (p : ℤ_[p]) ^ k ∣ (Module.Free.chooseBasis ℤ_[p] AA).repr Y i := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact dvd_mul_right _ _
  · intro h
    choose c hc using h
    refine ⟨∑ i, c i • b i, ?_⟩
    conv_lhs => rw [← b.sum_repr Y]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc i, smul_smul]

theorem eq_zero_of_forall_pDiv {Y : AA} (h : ∀ k, IsDivisibleByPrimePow p k Y) : Y = 0 := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact padicInt_eq_zero_of_forall_pow_dvd₃ (fun k => pDiv_iff_forall_pow_dvd_repr.1 (h k) i)

theorem pDiv_of_pDiv_add_pow_smul {a k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p (a + k) (((p : ℤ_[p]) ^ a) • Y)) : IsDivisibleByPrimePow p k Y := by
  rw [pDiv_iff_forall_pow_dvd_repr] at h ⊢
  intro i
  have := h i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pow_add] at this
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).1 this

theorem exists_lim_of_pDiv_sub {x : ℕ → AA} {a : ℕ} (h : ∀ n, IsDivisibleByPrimePow p (n + a) (x (n + 1) - x n)) :
    ∃ X : AA, ∀ n, IsDivisibleByPrimePow p (n + a) (X - x n) := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  have hc : ∀ i, ∃ L : ℤ_[p], ∀ n, (p : ℤ_[p]) ^ (n + a) ∣ L - b.repr (x n) i := fun i =>
    padicInt_exists_lim_of_pow_dvd_sub (c := fun n => b.repr (x n) i) (fun j => by
      have := pDiv_iff_forall_pow_dvd_repr.1 (h j) i; rwa [map_sub, Finsupp.sub_apply] at this)
  choose L hL using hc
  refine ⟨b.equivFun.symm L, fun n => pDiv_iff_forall_pow_dvd_repr.2 (fun i => ?_)⟩
  rw [map_sub, Finsupp.sub_apply]
  have e : b.repr (b.equivFun.symm L) i = L i := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [e]; exact hL i n

end Free

def cg (p : ℕ) [Fact p.Prime] (AA : Type) [Ring AA] [Algebra ℤ_[p] AA] (k : ℕ) : RingCon AA where
  r x y := IsDivisibleByPrimePow p k (x - y)
  iseqv := ⟨fun x => by simpa using (pDiv_zero k : IsDivisibleByPrimePow p k (0 : AA)),
    fun h => by have := pDiv_neg h; rwa [neg_sub] at this,
    fun h1 h2 => by have := pDiv_add h1 h2; rwa [sub_add_sub_cancel] at this⟩
  add' := fun h1 h2 => by rw [add_sub_add_comm]; exact pDiv_add h1 h2
  mul' := by
    intro w x y z h1 h2
    have e : w * y - x * z = (w - x) * y + x * (y - z) := by noncomm_ring
    show IsDivisibleByPrimePow p k (w * y - x * z)
    rw [e]; exact pDiv_add (pDiv_mul_right h1 _) (pDiv_mul_left _ h2)

theorem cg_eq {k : ℕ} {x y : AA} :
    ((x : (cg p AA k).Quotient) = (y : (cg p AA k).Quotient)) ↔ IsDivisibleByPrimePow p k (x - y) :=
  RingCon.eq _

theorem pDiv_pow_sub_pow {k : ℕ} {x y : AA} (h : IsDivisibleByPrimePow p k (x - y)) (n : ℕ) : IsDivisibleByPrimePow p k (x ^ n - y ^ n) := by
  rw [← cg_eq] at h ⊢
  rw [RingCon.coe_pow, RingCon.coe_pow, h]

theorem pDiv_mul_pow_sub_pow_mul_pow {k : ℕ} {x y : AA} (h : IsDivisibleByPrimePow p k (x * y - y * x)) (n : ℕ) :
    IsDivisibleByPrimePow p k ((x * y) ^ n - x ^ n * y ^ n) := by
  rw [← cg_eq, RingCon.coe_mul, RingCon.coe_mul] at h
  rw [← cg_eq, RingCon.coe_pow, RingCon.coe_mul, RingCon.coe_mul, RingCon.coe_pow, RingCon.coe_pow]
  exact (Commute.mul_pow h n)

theorem pow_sq_form (W : AA) (n : ℕ) : ∃ Q : AA, (1 + W) ^ n - 1 - (n : AA) * W = W * W * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Q * (1 + W) + (n : AA), ?_⟩
    have e1 : (1 + W) ^ n = W * W * Q + 1 + (n : AA) * W := by rw [← hQ]; abel
    have e2 : (n : AA) * W * W = W * W * (n : AA) := by
      rw [mul_assoc, (Nat.cast_commute n (W * W)).eq]
    rw [pow_succ, e1]; push_cast
    calc (W * W * Q + 1 + (n : AA) * W) * (1 + W) - 1 - ((n : AA) + 1) * W
        = W * W * (Q * (1 + W)) + (n : AA) * W * W := by noncomm_ring
      _ = _ := by rw [e2]; noncomm_ring

theorem pDiv_one_add_pow_prime_sub {s : ℕ} {W : AA} (h : IsDivisibleByPrimePow p s W) :
    IsDivisibleByPrimePow p (2 * s) ((1 + W) ^ p - 1 - (p : ℤ_[p]) • W) := by
  obtain ⟨Q, hQ⟩ := pow_sq_form W p
  rw [smul_cast, hQ, two_mul]; exact pDiv_mul_right (pDiv_mul h h) Q

theorem pDiv_succ_pow_prime_sub_one {s : ℕ} (hs : 1 ≤ s) {g : AA} (h : IsDivisibleByPrimePow p s (g - 1)) : IsDivisibleByPrimePow p (s + 1) (g ^ p - 1) := by
  have h1 := pDiv_one_add_pow_prime_sub h
  have e : (1 + (g - 1)) = g := by abel
  rw [e] at h1
  have e2 : g ^ p - 1 = (g ^ p - 1 - (p : ℤ_[p]) • (g - 1)) + ((p : ℤ_[p]) ^ 1) • (g - 1) := by
    rw [pow_one]; abel
  rw [e2]
  refine pDiv_add (pDiv_of_le (by omega) h1) ?_
  have := pDiv_add_pow_smul 1 h; rwa [add_comm] at this

theorem pDiv_add_pow_prime_pow_sub_one {s : ℕ} (hs : 1 ≤ s) {g : AA} (h : IsDivisibleByPrimePow p s (g - 1)) (m : ℕ) :
    IsDivisibleByPrimePow p (s + m) (g ^ (p ^ m) - 1) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ, pow_mul, ← add_assoc]; exact pDiv_succ_pow_prime_sub_one (by omega) ih

end PadicDivisibilityPowers
end Hzk
end G
end PadicSections
