import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.RootsOfUnitySums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open Finset
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank

variable {F E : Type} [Field F] [Field E]

structure Env (m Q : ℕ) (tc : F → E) (mu Kf Rf : Finset F) : Prop where
  m0 : 0 < m
  mE : (m : E) ≠ 0
  mF : (m : F) ≠ 0
  Q1 : 1 < Q
  dvd : m ∣ Q - 1
  mem_mu : ∀ z, z ∈ mu ↔ z ^ m = 1
  mem_K : ∀ x, x ∈ Kf ↔ x ^ Q = x
  mem_R : ∀ t, t ∈ Rf ↔ t ^ m ∈ Kf
  cardK : Kf.card = Q
  tc0 : ∀ z ∈ mu, tc z ≠ 0
  tcmul : ∀ z ∈ mu, ∀ w ∈ mu, tc (z * w) = tc z * tc w
  tcinj : ∀ z ∈ mu, tc z = 1 → z = 1
  orth : ∀ e : ℤ, ∑ η ∈ mu, tc η ^ e = if (m : ℤ) ∣ e then (m : E) else 0
  fib : ∀ y ∈ Kf, y ≠ 0 → (Rf.filter (fun t => t ^ m = y)).card = m
  addQ : ∀ x y : F, (x + y) ^ Q = x ^ Q + y ^ Q
  orthK : ∀ e : ℤ, ¬ (m : ℤ) ∣ e → ∑ y ∈ Kf.erase 0, tc (y ^ ((Q - 1) / m)) ^ e = 0

def om (Q : ℕ) (tc : F → E) (mu : Finset F) (e : ℤ) (t : F) : E :=
  ∑ ξ ∈ mu.filter (fun ξ => t ^ Q = ξ * t), tc ξ ^ e
def chi (m Q : ℕ) (tc : F → E) (y : F) : E := tc (y ^ ((Q - 1) / m))
def ch (m Q : ℕ) (tc : F → E) (e : ℤ) (y : F) : E :=
  if y = 0 then (if (m : ℤ) ∣ e then 1 else 0) else chi m Q tc y ^ e

section
variable {m Q : ℕ} {tc : F → E} {mu Kf Rf : Finset F}

theorem Env.one_mu (h : Env m Q tc mu Kf Rf) : (1 : F) ∈ mu := (h.mem_mu 1).2 (one_pow m)
theorem Env.mul_mu (h : Env m Q tc mu Kf Rf) {z w : F} (hz : z ∈ mu) (hw : w ∈ mu) : z * w ∈ mu := by
  rw [h.mem_mu] at *; rw [mul_pow, hz, hw, one_mul]
theorem Env.tc1 (h : Env m Q tc mu Kf Rf) : tc 1 = 1 := by
  have := h.tcmul 1 h.one_mu 1 h.one_mu
  rw [mul_one] at this
  exact mul_left_cancel₀ (h.tc0 1 h.one_mu) (by rw [mul_one]; exact this.symm)

theorem Env.prod_mem_and_rootChar_prod (h : Env m Q tc mu Kf Rf) {ι : Type} (S : Finset ι) (ξ : ι → F) (hξ : ∀ i ∈ S, ξ i ∈ mu) :
    (∏ i ∈ S, ξ i) ∈ mu ∧ tc (∏ i ∈ S, ξ i) = ∏ i ∈ S, tc (ξ i) := by
  induction S using Finset.induction_on with
  | empty => simpa using ⟨h.one_mu, h.tc1⟩
  | insert a S ha ih =>
    have ih' := ih (fun i hi => hξ i (mem_insert_of_mem hi))
    have h1 := hξ a (mem_insert_self a S)
    rw [prod_insert ha, prod_insert ha]
    exact ⟨h.mul_mu h1 ih'.1, by rw [h.tcmul _ h1 _ ih'.1, ih'.2]⟩

theorem Env.rootChar_pow_eq_one (h : Env m Q tc mu Kf Rf) {z : F} (hz : z ∈ mu) : tc z ^ m = 1 := by
  have := (h.prod_mem_and_rootChar_prod (range m) (fun _ => z) (fun _ _ => hz)).2
  simp only [prod_const, card_range] at this
  rw [← this, (h.mem_mu z).1 hz, h.tc1]

theorem Env.geom (h : Env m Q tc mu Kf Rf) {κ : F} (hκ : κ ∈ mu) :
    ∑ j ∈ range m, tc κ ^ j = if κ = 1 then (m : E) else 0 := by
  split_ifs with h1
  · subst h1; simp [h.tc1]
  · have hne : tc κ ≠ 1 := fun e => h1 (h.tcinj κ hκ e)
    have := geom_sum_mul (tc κ) m
    rw [h.rootChar_pow_eq_one hκ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)

theorem Env.sum_compatible_roots_eq_sum_prod_weight (h : Env m Q tc mu Kf Rf) {s : ℕ} (a : Fin s → ℕ) (x : Fin s → F) :
    ∑ j ∈ range m, ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) =
      (m : E) * ∑ ξ ∈ ((Fintype.piFinset fun _ : Fin s => mu).filter (fun ξ => ∏ k, ξ k = 1)).filter
        (fun ξ => ∀ i, x i ^ Q = ξ i * x i), (∏ i, tc (ξ i) ^ a i)⁻¹ := by
  have e1 : ∀ j : ℕ, ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) =
      ∑ ξ ∈ Fintype.piFinset (fun i => mu.filter (fun ξ => x i ^ Q = ξ * x i)),
        ∏ i, tc (ξ i) ^ ((j : ℤ) - a i) := fun j => by
    simp only [om]
    exact Finset.prod_univ_sum _ _
  simp only [e1]
  rw [sum_comm, filter_filter, mul_sum, sum_filter]
  have hset : Fintype.piFinset (fun i => mu.filter (fun ξ => x i ^ Q = ξ * x i)) =
      (Fintype.piFinset fun _ : Fin s => mu).filter (fun ξ => ∀ i, x i ^ Q = ξ i * x i) := by
    ext ξ; simp only [Fintype.mem_piFinset, mem_filter]
    exact ⟨fun H => ⟨fun i => (H i).1, fun i => (H i).2⟩, fun H i => ⟨H.1 i, H.2 i⟩⟩
  rw [hset, sum_filter]
  refine sum_congr rfl fun ξ hξ => ?_
  have hm : ∀ i, ξ i ∈ mu := fun i => Fintype.mem_piFinset.1 hξ i
  by_cases hR : ∀ i, x i ^ Q = ξ i * x i
  · have hp := h.prod_mem_and_rootChar_prod univ ξ (fun i _ => hm i)
    have e2 : ∀ j ∈ range m, ∏ i, tc (ξ i) ^ ((j : ℤ) - a i) =
        (∏ i, tc (ξ i) ^ a i)⁻¹ * tc (∏ k, ξ k) ^ j := fun j _ => by
      rw [hp.2, ← prod_inv_distrib, ← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (h.tc0 _ (hm i)), zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
    rw [if_pos hR, sum_congr rfl e2, ← mul_sum, h.geom hp.1]
    by_cases h1 : ∏ k, ξ k = 1
    · simp [h1, hR, mul_comm]
    · simp [h1]
  · simp [hR]

theorem Env.zero_R (h : Env m Q tc mu Kf Rf) : (0 : F) ∈ Rf := by
  rw [h.mem_R, h.mem_K, zero_pow h.m0.ne', zero_pow (by have := h.Q1; omega)]

theorem Env.mem_R_of (h : Env m Q tc mu Kf Rf) {t ξ : F} (hξ : ξ ∈ mu) (ht : t ^ Q = ξ * t) : t ∈ Rf := by
  rw [h.mem_R, h.mem_K, ← pow_mul, mul_comm, pow_mul, ht, mul_pow, (h.mem_mu ξ).1 hξ, one_mul]

theorem Env.sum_card (h : Env m Q tc mu Kf Rf) {s : ℕ} (a : Fin s → ℕ) (Fn : (Fin s → F) → F) :
    ∑ᶠ (ξ : Fin s → F) (_ : ξ ∈ {ξ : Fin s → F | (∀ k, ξ k ^ m = 1) ∧ ∏ k, ξ k = 1}),
      (∏ i, tc (ξ i) ^ a i)⁻¹ *
        (Nat.card {x : Fin s → F // x ≠ 0 ∧ Fn x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : E) =
    (m : E)⁻¹ * ∑ j ∈ range m, ∑ x ∈ (Fintype.piFinset fun _ : Fin s => Rf).filter
      (fun x => x ≠ 0 ∧ Fn x = 0), ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) := by
  set Hf := (Fintype.piFinset fun _ : Fin s => mu).filter (fun ξ => ∏ k, ξ k = 1) with hHf
  set Sx := (Fintype.piFinset fun _ : Fin s => Rf).filter (fun x => x ≠ 0 ∧ Fn x = 0) with hSx
  have hset : {ξ : Fin s → F | (∀ k, ξ k ^ m = 1) ∧ ∏ k, ξ k = 1} = (Hf : Set (Fin s → F)) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, hHf, coe_filter, Fintype.mem_piFinset, h.mem_mu]
  rw [hset, finsum_mem_coe_finset, sum_comm]
  have e1 : ∀ ξ ∈ Hf, (Nat.card {x : Fin s → F // x ≠ 0 ∧ Fn x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : E) =
      ∑ x ∈ Sx, if ∀ i, x i ^ Q = ξ i * x i then (1 : E) else 0 := fun ξ hξ => by
    have hm : ∀ i, ξ i ∈ mu := fun i => Fintype.mem_piFinset.1 (mem_filter.1 hξ).1 i
    have H : ∀ x, (x ∈ Sx.filter (fun x => ∀ i, x i ^ Q = ξ i * x i)) ↔
        (x ≠ 0 ∧ Fn x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i) := fun x => by
      simp only [hSx, mem_filter, Fintype.mem_piFinset]
      exact ⟨fun H => ⟨H.1.2.1, H.1.2.2, H.2⟩, fun H =>
        ⟨⟨fun i => h.mem_R_of (hm i) (H.2.2 i), H.1, H.2.1⟩, H.2.2⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun x => (H x).symm)), Nat.card_eq_fintype_card,
      Fintype.card_coe, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [sum_congr rfl (fun ξ hξ => by rw [e1 ξ hξ, mul_sum]), sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [h.sum_compatible_roots_eq_sum_prod_weight a x, ← hHf, ← mul_assoc, inv_mul_cancel₀ h.mE, one_mul, sum_filter (s := Hf)]
  refine sum_congr rfl fun ξ _ => ?_
  split_ifs <;> simp

end
end DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank

variable {F E : Type} [Field F] [Field E]
variable {m Q : ℕ} {tc : F → E} {mu Kf Rf : Finset F}

theorem Env.zero_K (h : Env m Q tc mu Kf Rf) : (0 : F) ∈ Kf := by
  rw [h.mem_K, zero_pow (by have := h.Q1; omega)]
theorem Env.one_K (h : Env m Q tc mu Kf Rf) : (1 : F) ∈ Kf := by
  rw [h.mem_K, one_pow]
theorem Env.add_K (h : Env m Q tc mu Kf Rf) {x y : F} (hx : x ∈ Kf) (hy : y ∈ Kf) : x + y ∈ Kf := by
  rw [h.mem_K] at *; rw [h.addQ, hx, hy]
theorem Env.mul_K (h : Env m Q tc mu Kf Rf) {x y : F} (hx : x ∈ Kf) (hy : y ∈ Kf) : x * y ∈ Kf := by
  rw [h.mem_K] at *; rw [mul_pow, hx, hy]
theorem Env.inv_K (h : Env m Q tc mu Kf Rf) {x : F} (hx : x ∈ Kf) : x⁻¹ ∈ Kf := by
  rw [h.mem_K] at *; rw [inv_pow, hx]
theorem Env.neg_K (h : Env m Q tc mu Kf Rf) {x : F} (hx : x ∈ Kf) : -x ∈ Kf := by
  rw [h.mem_K] at *
  have := h.addQ x (-x)
  rw [add_neg_cancel, zero_pow (by have := h.Q1; omega), hx] at this
  exact (eq_neg_of_add_eq_zero_right this.symm).symm ▸ rfl
theorem Env.sum_K (h : Env m Q tc mu Kf Rf) {ι : Type} (S : Finset ι) (y : ι → F) (hy : ∀ i ∈ S, y i ∈ Kf) :
    ∑ i ∈ S, y i ∈ Kf := by
  induction S using Finset.induction_on with
  | empty => simpa using h.zero_K
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact h.add_K (hy a (mem_insert_self a S)) (ih fun i hi => hy i (mem_insert_of_mem hi))
theorem Env.nat_K (h : Env m Q tc mu Kf Rf) (n : ℕ) : (n : F) ∈ Kf := by
  induction n with
  | zero => simpa using h.zero_K
  | succ n ih => rw [Nat.cast_succ]; exact h.add_K ih h.one_K

theorem Env.pow_pred_eq_one_of_mem_of_ne_zero (h : Env m Q tc mu Kf Rf) {y : F} (hy : y ∈ Kf) (h0 : y ≠ 0) : y ^ (Q - 1) = 1 := by
  have h1 := (h.mem_K y).1 hy
  have h2 : y ^ (Q - 1) * y = 1 * y := by
    rw [← pow_succ, Nat.sub_add_cancel h.Q1.le, h1, one_mul]
  exact mul_right_cancel₀ h0 h2

theorem Env.pow_sub_one_eq_pow_pow_div (h : Env m Q tc mu Kf Rf) (t : F) : t ^ (Q - 1) = (t ^ m) ^ ((Q - 1) / m) := by
  rw [← pow_mul, Nat.mul_div_cancel' h.dvd]

theorem Env.pow_sub_one_mem_mu_allRanks (h : Env m Q tc mu Kf Rf) {t : F} (ht : t ∈ Rf) (h0 : t ≠ 0) : t ^ (Q - 1) ∈ mu := by
  rw [h.mem_mu, ← pow_mul, mul_comm, pow_mul]
  exact h.pow_pred_eq_one_of_mem_of_ne_zero ((h.mem_R t).1 ht) (pow_ne_zero _ h0)

theorem Env.rootWeight_zero (h : Env m Q tc mu Kf Rf) (e : ℤ) :
    om Q tc mu e 0 = if (m : ℤ) ∣ e then (m : E) else 0 := by
  rw [← h.orth e, om, filter_true_of_mem]
  intro ξ _
  rw [zero_pow (by have := h.Q1; omega), mul_zero]

theorem Env.rootWeight_of_ne_zero (h : Env m Q tc mu Kf Rf) (e : ℤ) {t : F} (ht : t ∈ Rf) (h0 : t ≠ 0) :
    om Q tc mu e t = chi m Q tc (t ^ m) ^ e := by
  have : mu.filter (fun ξ => t ^ Q = ξ * t) = {t ^ (Q - 1)} := by
    ext ξ
    simp only [mem_filter, mem_singleton]
    have e1 : t ^ Q = t ^ (Q - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel h.Q1.le]
    constructor
    · rintro ⟨_, h2⟩
      rw [e1] at h2
      exact (mul_right_cancel₀ h0 h2).symm
    · rintro rfl
      exact ⟨h.pow_sub_one_mem_mu_allRanks ht h0, e1⟩
  rw [om, this, sum_singleton, chi, ← h.pow_sub_one_eq_pow_pow_div]

theorem Env.sum_fibre_pow_eq_mul_char (h : Env m Q tc mu Kf Rf) (e : ℤ) {y : F} (hy : y ∈ Kf) :
    ∑ t ∈ Rf.filter (fun t => t ^ m = y), om Q tc mu e t = (m : E) * ch m Q tc e y := by
  by_cases h0 : y = 0
  · subst h0
    have : Rf.filter (fun t => t ^ m = 0) = {0} := by
      ext t
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun H => pow_eq_zero_iff h.m0.ne' |>.1 H.2
      · rintro rfl; exact ⟨h.zero_R, zero_pow h.m0.ne'⟩
    rw [this, sum_singleton, h.rootWeight_zero, ch, if_pos rfl]
    split_ifs <;> simp
  · have e1 : ∀ t ∈ Rf.filter (fun t => t ^ m = y), om Q tc mu e t = chi m Q tc y ^ e := fun t ht => by
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      have ht0 : t ≠ 0 := by
        rintro rfl; exact h0 (by rw [← h2, zero_pow h.m0.ne'])
      rw [h.rootWeight_of_ne_zero e h1 ht0, h2]
    rw [sum_congr rfl e1, sum_const, h.fib y hy h0, ch, if_neg h0, nsmul_eq_mul]

theorem push {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (A B : ι → Finset F) (φ ψ : ι → F → E) (g : (ι → F) → E)
    (hAB : ∀ i, ∀ t ∈ A i, t ^ m ∈ B i)
    (hf : ∀ i, ∀ y ∈ B i, ∑ t ∈ (A i).filter (fun t => t ^ m = y), φ i t = ψ i y) :
    ∑ x ∈ Fintype.piFinset A, g (fun i => x i ^ m) * ∏ i, φ i (x i) =
      ∑ y ∈ Fintype.piFinset B, g y * ∏ i, ψ i (y i) := by
  rw [← sum_fiberwise_of_maps_to (g := fun (x : ι → F) i => x i ^ m) (t := Fintype.piFinset B)
    (fun x hx => Fintype.mem_piFinset.2 fun i => hAB i _ (Fintype.mem_piFinset.1 hx i))]
  refine sum_congr rfl fun y hy => ?_
  have hs : (Fintype.piFinset A).filter (fun x => (fun i => x i ^ m) = y) =
      Fintype.piFinset (fun i => (A i).filter (fun t => t ^ m = y i)) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun H i => ⟨H.1 i, H.2 i⟩, fun H => ⟨fun i => (H i).1, fun i => (H i).2⟩⟩
  rw [hs]
  have e1 : ∀ x ∈ Fintype.piFinset (fun i => (A i).filter (fun t => t ^ m = y i)),
      g (fun i => x i ^ m) * ∏ i, φ i (x i) = g y * ∏ i, φ i (x i) := fun x hx => by
    have : (fun i => x i ^ m) = y := funext fun i => (mem_filter.1 (Fintype.mem_piFinset.1 hx i)).2
    rw [this]
  rw [sum_congr rfl e1, ← mul_sum, ← Finset.prod_univ_sum]
  congr 1
  exact prod_congr rfl fun i _ => hf i _ (Fintype.mem_piFinset.1 hy i)

theorem Env.sum_prod_rootWeight_eq_sum_prod_extendedChar (h : Env m Q tc mu Kf Rf) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℤ) (g : (ι → F) → E) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Rf), g (fun i => x i ^ m) * ∏ i, om Q tc mu (e i) (x i) =
      (m : E) ^ Fintype.card ι * ∑ y ∈ Fintype.piFinset (fun _ : ι => Kf), g y * ∏ i, ch m Q tc (e i) (y i) := by
  rw [push m (fun _ => Rf) (fun _ => Kf) (fun i => om Q tc mu (e i)) (fun i y => (m : E) * ch m Q tc (e i) y) g
    (fun i t ht => (h.mem_R t).1 ht) (fun i y hy => h.sum_fibre_pow_eq_mul_char (e i) hy), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, prod_const, card_univ]
  ring

def HyperplaneProductSum {ι : Type} [Fintype ι] [DecidableEq ι] (Kf : Finset F) (f : ι → F → E) : E :=
  ∑ y ∈ (Fintype.piFinset fun _ : ι => Kf).filter (fun y => ∑ k, y k = 0), ∏ k, f k (y k)
def nz (F E : Type) [Field F] [Field E] (v : F) : E := if v = 0 then 0 else 1
def dl (F E : Type) [Field F] [Field E] (v : F) : E := if v = 0 then 1 else 0

theorem Env.D_const (h : Env m Q tc mu Kf Rf) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → F → E) (k k1 : ι) (hk : k ≠ k1)
    (hf : ∑ v ∈ Kf, f k1 v = 0) (c : E) : HyperplaneProductSum Kf (Function.update f k (fun _ => c)) = 0 := by
  set f' := Function.update f k (fun _ => c) with hf'
  have hoff : ∀ y z : ι → F, (∀ i, i ≠ k → y i = z i) → ∏ i, f' i (y i) = ∏ i, f' i (z i) := fun y z H => by
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · subst hi; simp [hf']
    · rw [H i hi]
  have e1 : HyperplaneProductSum Kf f' = ∑ z ∈ Fintype.piFinset (fun i => if i = k then {0} else Kf), ∏ i, f' i (z i) := by
    refine sum_bij' (fun y _ => Function.update y k 0)
      (fun z _ => Function.update z k (-∑ i, z i)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      have hy1 := Fintype.mem_piFinset.1 (mem_filter.1 hy).1
      refine Fintype.mem_piFinset.2 fun i => ?_
      by_cases hi : i = k
      · subst hi; simp
      · simpa [hi] using hy1 i
    · intro z hz
      have hz1 := Fintype.mem_piFinset.1 hz
      have hzk : z k = 0 := by simpa using hz1 k
      have hzi : ∀ i, z i ∈ Kf := fun i => by
        by_cases hi : i = k
        · subst hi; rw [hzk]; exact h.zero_K
        · simpa [hi] using hz1 i
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
      · by_cases hi : i = k
        · subst hi; simpa using h.neg_K (h.sum_K univ z fun i _ => hzi i)
        · simpa [hi] using hzi i
      · rw [← add_sum_erase univ _ (mem_univ k), Function.update_self,
          sum_congr rfl (fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _),
          ← add_sum_erase univ z (mem_univ k), hzk]
        ring
    · intro y hy
      have hy2 := (mem_filter.1 hy).2
      funext i
      by_cases hi : i = k
      · subst hi
        rw [Function.update_self]
        have := add_sum_erase univ y (mem_univ i)
        have e2 : ∑ j, Function.update y i 0 j = ∑ j ∈ univ.erase i, y j := by
          rw [← add_sum_erase univ _ (mem_univ i), Function.update_self, zero_add]
          exact sum_congr rfl (fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _)
        rw [e2]
        rw [hy2] at this
        exact (eq_neg_of_add_eq_zero_left this).symm ▸ (by ring)
      · simp [hi]
    · intro z hz
      have hzk : z k = 0 := by simpa using Fintype.mem_piFinset.1 hz k
      funext i
      by_cases hi : i = k
      · subst hi; simp [hzk]
      · simp [hi]
    · intro y _
      exact hoff _ _ fun i hi => by simp [hi]
  rw [e1, ← Finset.prod_univ_sum]
  refine prod_eq_zero (mem_univ k1) ?_
  rw [if_neg hk.symm]
  simpa [hf', Function.update_of_ne hk.symm] using hf

theorem D_sub {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → F → E) (k : ι) (u v w : F → E) (huv : ∀ t, u t = v t - w t) :
    HyperplaneProductSum Kf (Function.update f k u) = HyperplaneProductSum Kf (Function.update f k v) - HyperplaneProductSum Kf (Function.update f k w) := by
  simp only [HyperplaneProductSum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k),
    ← mul_prod_erase univ _ (mem_univ k)]
  simp only [Function.update_self]
  have e : ∀ g : F → E, ∏ i ∈ univ.erase k, Function.update f k g i (y i) = ∏ i ∈ univ.erase k, f i (y i) :=
    fun g => prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [e, e, e, huv]
  ring

theorem Env.D_piece (h : Env m Q tc mu Kf Rf) {ι : Type} [Fintype ι] [DecidableEq ι] (k1 : ι) (T : Finset ι) (hT : k1 ∉ T) :
    ∀ f : ι → F → E, ∑ v ∈ Kf, f k1 v = 0 →
      HyperplaneProductSum Kf (T.piecewise (fun _ => nz F E) f) = (-1) ^ T.card * HyperplaneProductSum Kf (T.piecewise (fun _ => dl F E) f) := by
  induction T using Finset.induction_on with
  | empty => intro f _; simp
  | insert k T hk ih =>
    intro f hf
    have hk1 : k ≠ k1 := fun e => hT (e ▸ mem_insert_self k T)
    have hT' : k1 ∉ T := fun e => hT (mem_insert_of_mem e)
    rw [piecewise_insert, piecewise_insert, card_insert_of_notMem hk]
    have hg : T.piecewise (fun _ => nz F E) f k1 = f k1 := piecewise_eq_of_notMem _ _ _ hT'
    rw [D_sub _ k (nz F E) (fun _ => 1) (dl F E) (fun t => by simp only [nz, dl]; split_ifs <;> simp),
      h.D_const _ k k1 hk1 (by rw [hg]; exact hf), zero_sub]
    have e1 : Function.update (T.piecewise (fun _ => nz F E) f) k (dl F E) =
        T.piecewise (fun _ => nz F E) (Function.update f k (dl F E)) := by
      funext i
      by_cases hi : i ∈ T
      · have : i ≠ k := fun e => hk (e ▸ hi)
        simp [piecewise_eq_of_mem _ _ _ hi, this]
      · by_cases hik : i = k
        · subst hik; simp [piecewise_eq_of_notMem _ _ _ hi]
        · simp [piecewise_eq_of_notMem _ _ _ hi, hik]
    have e2 : Function.update (T.piecewise (fun _ => dl F E) f) k (dl F E) =
        T.piecewise (fun _ => dl F E) (Function.update f k (dl F E)) := by
      funext i
      by_cases hi : i ∈ T
      · have : i ≠ k := fun e => hk (e ▸ hi)
        simp [piecewise_eq_of_mem _ _ _ hi, this]
      · by_cases hik : i = k
        · subst hik; simp [piecewise_eq_of_notMem _ _ _ hi]
        · simp [piecewise_eq_of_notMem _ _ _ hi, hik]
    have hu : Function.update f k (dl F E) k1 = f k1 := Function.update_of_ne hk1.symm _ _
    rw [e1, ih hT' _ (by rw [hu]; exact hf), e2, pow_succ]
    ring

end DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank

variable {F E : Type} [Field F] [Field E]
variable {m Q : ℕ} {tc : F → E} {mu Kf Rf : Finset F} {s : ℕ}

def DiagonalLinearFormAllRanks (i0 : Fin s) (c : F) (y : Fin s → F) : F := ∑ k, (if k = i0 then c else 1) * y k
def DworkFormValue₂ (m : ℕ) (i0 : Fin s) (lam c : F) (x : Fin s → F) : F :=
  ∑ k, (if k = i0 then c else 1) * x k ^ m - lam * ∏ k, x k
def Bd (m Q : ℕ) (tc : F → E) (Kf : Finset F) (i0 : Fin s) (c : F) (e : Fin s → ℤ) : E :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin s => Kf),
    if y ≠ 0 ∧ (∃ i, y i = 0) ∧ DiagonalLinearFormAllRanks i0 c y = 0 then ∏ i, ch m Q tc (e i) (y i) else 0

theorem Env.chi_mu (h : Env m Q tc mu Kf Rf) {y : F} (hy : y ∈ Kf) (h0 : y ≠ 0) :
    y ^ ((Q - 1) / m) ∈ mu := by
  rw [h.mem_mu, ← pow_mul, Nat.div_mul_cancel h.dvd]
  exact h.pow_pred_eq_one_of_mem_of_ne_zero hy h0
theorem Env.chi_ne (h : Env m Q tc mu Kf Rf) {y : F} (hy : y ∈ Kf) (h0 : y ≠ 0) : chi m Q tc y ≠ 0 :=
  h.tc0 _ (h.chi_mu hy h0)
theorem Env.chi_mul (h : Env m Q tc mu Kf Rf) {x y : F} (hx : x ∈ Kf) (h0 : x ≠ 0) (hy : y ∈ Kf) (h1 : y ≠ 0) :
    chi m Q tc (x * y) = chi m Q tc x * chi m Q tc y := by
  simp only [chi]
  rw [mul_pow, h.tcmul _ (h.chi_mu hx h0) _ (h.chi_mu hy h1)]
theorem Env.chi_zpow_dvd (h : Env m Q tc mu Kf Rf) {y : F} (hy : y ∈ Kf) (h0 : y ≠ 0) {e : ℤ} (he : (m : ℤ) ∣ e) :
    chi m Q tc y ^ e = 1 := by
  obtain ⟨c, rfl⟩ := he
  rw [zpow_mul, zpow_natCast, chi, h.rootChar_pow_eq_one (h.chi_mu hy h0), one_zpow]
theorem Env.extendedChar_mul (h : Env m Q tc mu Kf Rf) (e : ℤ) {t v : F} (ht : t ∈ Kf) (h0 : t ≠ 0) (hv : v ∈ Kf) :
    ch m Q tc e (t * v) = chi m Q tc t ^ e * ch m Q tc e v := by
  by_cases hv0 : v = 0
  · subst hv0
    simp only [ch, mul_zero, if_true]
    split_ifs with hd
    · rw [h.chi_zpow_dvd ht h0 hd, one_mul]
    · simp
  · simp only [ch, mul_eq_zero, h0, hv0, false_or, if_false]
    rw [h.chi_mul ht h0 hv hv0, mul_zpow]
theorem extendedChar_exponent_zero (v : F) : ch m Q tc 0 v = 1 := by
  simp only [ch, dvd_zero, if_true, zpow_zero, ite_self]
theorem Env.sum_extendedChar_eq_zero_of_not_dvd (h : Env m Q tc mu Kf Rf) {e : ℤ} (he : ¬ (m : ℤ) ∣ e) : ∑ v ∈ Kf, ch m Q tc e v = 0 := by
  rw [← add_sum_erase Kf _ h.zero_K]
  have e1 : ∀ v ∈ Kf.erase 0, ch m Q tc e v = tc (v ^ ((Q - 1) / m)) ^ e := fun v hv => by
    simp only [ch, chi, if_neg (ne_of_mem_erase hv)]
  rw [sum_congr rfl e1, h.orthK e he]
  simp [ch, he]

theorem dworkFormValue_of_coord_eq_zero₂ (i0 : Fin s) (lam c : F) {x : Fin s → F} (hx : ∃ i, x i = 0) :
    DworkFormValue₂ m i0 lam c x = DiagonalLinearFormAllRanks i0 c (fun i => x i ^ m) := by
  obtain ⟨i, hi⟩ := hx
  simp [DworkFormValue₂, DiagonalLinearFormAllRanks, prod_eq_zero (mem_univ i) hi]

theorem Env.bd_push (h : Env m Q tc mu Kf Rf) (i0 : Fin s) (lam c : F) (e : Fin s → ℤ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin s => Rf),
      (if x ≠ 0 ∧ (∃ i, x i = 0) ∧ DworkFormValue₂ m i0 lam c x = 0 then ∏ i, om Q tc mu (e i) (x i) else 0) =
    (m : E) ^ s * Bd m Q tc Kf i0 c e := by
  have := h.sum_prod_rootWeight_eq_sum_prod_extendedChar e (fun y => if y ≠ 0 ∧ (∃ i, y i = 0) ∧ DiagonalLinearFormAllRanks i0 c y = 0 then (1 : E) else 0)
  rw [Fintype.card_fin] at this
  simp only [Bd, ite_mul, one_mul, zero_mul] at this ⊢
  refine Eq.trans ?_ (this.trans ?_)
  swap
  · congr 1
  refine sum_congr rfl fun x _ => ?_
  have hp : ∀ i, x i ^ m = 0 ↔ x i = 0 := fun i => pow_eq_zero_iff h.m0.ne'
  have c1 : (x ≠ 0 ∧ (∃ i, x i = 0) ∧ DworkFormValue₂ m i0 lam c x = 0) ↔
      ((fun i => x i ^ m) ≠ 0 ∧ (∃ i, x i ^ m = 0) ∧ DiagonalLinearFormAllRanks i0 c (fun i => x i ^ m) = 0) := by
    simp only [hp, ne_eq, funext_iff, Pi.zero_apply]
    constructor
    · rintro ⟨a1, a2, a3⟩; exact ⟨a1, a2, by rw [← dworkFormValue_of_coord_eq_zero₂ i0 lam c a2]; exact a3⟩
    · rintro ⟨a1, a2, a3⟩; exact ⟨a1, a2, by rw [dworkFormValue_of_coord_eq_zero₂ i0 lam c a2]; exact a3⟩
  by_cases hc : x ≠ 0 ∧ (∃ i, x i = 0) ∧ DworkFormValue₂ m i0 lam c x = 0
  · rw [if_pos hc, if_pos (c1.1 hc)]
  · rw [if_neg hc, if_neg (fun q => hc (c1.2 q))]

theorem Env.bd_scale (h : Env m Q tc mu Kf Rf) (i0 : Fin s) (e : Fin s → ℤ) {t : F} (ht : t ∈ Kf) (h0 : t ≠ 0) :
    Bd m Q tc Kf i0 t⁻¹ e = chi m Q tc t ^ e i0 * Bd m Q tc Kf i0 1 e := by
  simp only [Bd]
  rw [mul_sum]
  have ht' := h.inv_K ht
  have hmem : ∀ (u : F) (y : Fin s → F), u ∈ Kf → y ∈ Fintype.piFinset (fun _ : Fin s => Kf) →
      Function.update y i0 (u * y i0) ∈ Fintype.piFinset (fun _ : Fin s => Kf) := fun u y hu hy => by
    have hy1 := Fintype.mem_piFinset.1 hy
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases hi : i = i0
    · subst hi; simpa using h.mul_K hu (hy1 i)
    · simpa [hi] using hy1 i
  refine sum_bij' (fun y _ => Function.update y i0 (t⁻¹ * y i0))
    (fun y _ => Function.update y i0 (t * y i0)) (fun y hy => hmem _ y ht' hy)
    (fun y hy => hmem _ y ht hy) ?_ ?_ ?_
  · intro y _; funext i
    by_cases hi : i = i0
    · subst hi; simp [h0]
    · simp [hi]
  · intro y _; funext i
    by_cases hi : i = i0
    · subst hi; simp [h0]
    · simp [hi]
  · intro y hy
    have hy1 := Fintype.mem_piFinset.1 hy
    set z := Function.update y i0 (t⁻¹ * y i0) with hz
    have hzi : ∀ i, i ≠ i0 → z i = y i := fun i hi => by simp [hz, hi]
    have hz0 : z i0 = t⁻¹ * y i0 := by simp [hz]
    have hy0 : y i0 = t * z i0 := by rw [hz0]; field_simp
    have c1 : y ≠ 0 ↔ z ≠ 0 := by
      simp only [ne_eq, funext_iff, Pi.zero_apply, not_iff_not]
      constructor
      · intro H i
        by_cases hi : i = i0
        · subst hi; rw [hz0, H, mul_zero]
        · rw [hzi i hi, H]
      · intro H i
        by_cases hi : i = i0
        · subst hi; rw [hy0, H, mul_zero]
        · rw [← hzi i hi, H]
    have c2 : (∃ i, y i = 0) ↔ ∃ i, z i = 0 := by
      constructor
      · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
        by_cases hi' : i = i0
        · subst hi'; rw [hz0, hi, mul_zero]
        · rw [hzi i hi', hi]
      · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
        by_cases hi' : i = i0
        · subst hi'; rw [hy0, hi, mul_zero]
        · rw [← hzi i hi', hi]
    have c3 : DiagonalLinearFormAllRanks i0 t⁻¹ y = DiagonalLinearFormAllRanks i0 1 z := by
      simp only [DiagonalLinearFormAllRanks]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k = i0
      · subst hk; simp [hz0]
      · simp [hk, hzi k hk]
    rw [c3]
    simp only [c1, c2]
    split_ifs
    · rw [← mul_prod_erase univ _ (mem_univ i0), ← mul_prod_erase univ _ (mem_univ i0), hy0,
        h.extendedChar_mul _ ht h0 (by rw [hz0]; exact h.mul_K ht' (hy1 i0)), mul_assoc]
      congr 2
      exact prod_congr rfl fun i hi => by rw [hzi i (ne_of_mem_erase hi)]
    · simp

def fB (m Q : ℕ) (tc : F → E) (a : Fin s → ℕ) (k : Fin s) : F → E := ch m Q tc (-(a k : ℤ))
def T0 (a : Fin s → ℕ) : Finset (Fin s) := univ.filter (fun k => a k = 0)
def NonzeroLabelHyperplaneSum (m Q : ℕ) (tc : F → E) (Kf : Finset F) (a : Fin s → ℕ) : E :=
  HyperplaneProductSum Kf ((T0 a).piecewise (fun _ => dl F E) (fB m Q tc a))

theorem Env.bd_one (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 k1 : Fin s) (ha0 : a i0 = 0)
    (hk1 : ¬ (m : ℤ) ∣ a k1) (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) :
    Bd m Q tc Kf i0 1 (fun i => -(a i : ℤ)) = -((-1) ^ (T0 a).card * NonzeroLabelHyperplaneSum m Q tc Kf a) := by
  have hk1' : k1 ∉ T0 a := by
    simp only [T0, mem_filter, mem_univ, true_and]
    intro e; rw [e] at hk1; simp at hk1
  have hne : i0 ≠ k1 := fun e => hk1' (by simp [T0, ← e, ha0])
  have hs : ∑ v ∈ Kf, fB m Q tc a k1 v = 0 := h.sum_extendedChar_eq_zero_of_not_dvd (by rwa [dvd_neg])
  have hD := h.D_piece k1 (T0 a) hk1' (fB m Q tc a) hs
  have hB0 : HyperplaneProductSum Kf (fB m Q tc a) = 0 := by
    have : Function.update (fB m Q tc a) i0 (fun _ => (1 : E)) = fB m Q tc a := by
      funext k v
      by_cases hk : k = i0
      · subst hk; simp [fB, ha0, extendedChar_exponent_zero]
      · simp [hk]
    rw [← this]
    exact h.D_const _ i0 k1 hne hs 1
  have key : Bd m Q tc Kf i0 1 (fun i => -(a i : ℤ)) =
      HyperplaneProductSum Kf (fB m Q tc a) - HyperplaneProductSum Kf ((T0 a).piecewise (fun _ => nz F E) (fB m Q tc a)) := by
    simp only [HyperplaneProductSum, Bd]
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have hG : DiagonalLinearFormAllRanks i0 1 y = ∑ k, y k := by simp [DiagonalLinearFormAllRanks]
    rw [hG]
    by_cases hsum : ∑ k, y k = 0
    · simp only [hsum, and_true, if_true]
      have hzero : ∀ i, y i = 0 → ∏ k, (T0 a).piecewise (fun _ => nz F E) (fB m Q tc a) k (y k) = 0 := fun i hi => by
        refine prod_eq_zero (mem_univ i) ?_
        by_cases hT : i ∈ T0 a
        · rw [piecewise_eq_of_mem _ _ _ hT, hi]; simp [nz]
        · have hnd : ¬ (m : ℤ) ∣ a i := (ha i).resolve_left (by simpa [T0] using hT)
          rw [piecewise_eq_of_notMem _ _ _ hT, hi]; simp [fB, ch, hnd]
      by_cases hz : ∃ i, y i = 0
      · obtain ⟨i, hi⟩ := hz
        rw [hzero i hi, sub_zero]
        by_cases hy : y = 0
        · subst hy
          rw [if_neg (by simp), eq_comm]
          refine prod_eq_zero (mem_univ k1) ?_
          simp [fB, ch, hk1]
        · rw [if_pos ⟨hy, ⟨i, hi⟩⟩]
          rfl
      · rw [if_neg (fun q => hz q.2), eq_comm, sub_eq_zero]
        refine prod_congr rfl fun k _ => ?_
        have hk0 : y k ≠ 0 := fun q => hz ⟨k, q⟩
        by_cases hT : k ∈ T0 a
        · have : a k = 0 := by simpa [T0] using hT
          rw [piecewise_eq_of_mem _ _ _ hT]
          simp [nz, hk0, fB, this, extendedChar_exponent_zero]
        · rw [piecewise_eq_of_notMem _ _ _ hT]
    · simp [hsum]
  have hp : (T0 a).piecewise (fun _ => dl F E) (fB m Q tc a) = (T0 a).piecewise (fun _ => dl F E) (fB m Q tc a) := rfl
  rw [key, hB0, hD, zero_sub]
  rfl

theorem Env.bd_total (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 k1 : Fin s) (ha0 : a i0 = 0)
    (hk1 : ¬ (m : ℤ) ∣ a k1) (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) :
    ∑ t ∈ Kf.erase 0, ∑ j ∈ range m, Bd m Q tc Kf i0 t⁻¹ (fun i => (j : ℤ) - a i) =
      ((Q : E) - 1) * -((-1) ^ (T0 a).card * NonzeroLabelHyperplaneSum m Q tc Kf a) := by
  rw [sum_comm]
  have e1 : ∀ j ∈ range m, ∑ t ∈ Kf.erase 0, Bd m Q tc Kf i0 t⁻¹ (fun i => (j : ℤ) - a i) =
      (∑ t ∈ Kf.erase 0, chi m Q tc t ^ (j : ℤ)) * Bd m Q tc Kf i0 1 (fun i => (j : ℤ) - a i) := fun j _ => by
    rw [sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [h.bd_scale i0 _ (mem_of_mem_erase ht) (ne_of_mem_erase ht)]
    simp [ha0]
  rw [sum_congr rfl e1, sum_eq_single_of_mem 0 (mem_range.2 h.m0)]
  · have hc : ((Kf.erase 0).card : E) = (Q : E) - 1 := by
      rw [card_erase_of_mem h.zero_K, h.cardK, Nat.cast_sub h.Q1.le]; simp
    simp only [Nat.cast_zero, zpow_zero, sum_const, nsmul_eq_mul, mul_one, zero_sub]
    rw [hc, h.bd_one a i0 k1 ha0 hk1 ha]
  · intro j hj hj0
    have hd : ¬ (m : ℤ) ∣ (j : ℤ) := fun q => hj0 (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 q) (mem_range.1 hj))
    have := h.orthK _ hd
    simp only [chi]
    rw [this, zero_mul]

end DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank

variable {F E : Type} [Field F] [Field E]
variable {m Q : ℕ} {tc : F → E} {mu Kf Rf : Finset F} {s : ℕ}

def TorusPointCharacterAllRanks (m Q : ℕ) (tc : F → E) (a : Fin s → ℕ) (x : Fin s → F) : E :=
  ∏ i, chi m Q tc (x i ^ m) ^ (-(a i : ℤ))
def sg (m : ℕ) (i0 : Fin s) (x : Fin s → F) : F := ∑ k ∈ univ.erase i0, x k ^ m

theorem Env.tor_j (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) {x : Fin s → F}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin s => Rf.erase 0)) :
    ∑ j ∈ range m, ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) =
      if (∏ i, x i) ∈ Kf then (m : E) * TorusPointCharacterAllRanks m Q tc a x else 0 := by
  have hx1 : ∀ i, x i ∈ Rf := fun i => mem_of_mem_erase (Fintype.mem_piFinset.1 hx i)
  have hx0 : ∀ i, x i ≠ 0 := fun i => ne_of_mem_erase (Fintype.mem_piFinset.1 hx i)
  have hm : ∀ i, x i ^ (Q - 1) ∈ mu := fun i => h.pow_sub_one_mem_mu_allRanks (hx1 i) (hx0 i)
  have hc : ∀ i, chi m Q tc (x i ^ m) = tc (x i ^ (Q - 1)) := fun i => by rw [chi, ← h.pow_sub_one_eq_pow_pow_div]
  have hp := h.prod_mem_and_rootChar_prod univ (fun i => x i ^ (Q - 1)) (fun i _ => hm i)
  have e1 : ∀ j ∈ range m, ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) =
      TorusPointCharacterAllRanks m Q tc a x * tc (∏ i, x i ^ (Q - 1)) ^ j := fun j _ => by
    rw [hp.2, TorusPointCharacterAllRanks, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [h.rootWeight_of_ne_zero _ (hx1 i) (hx0 i), hc, sub_eq_neg_add,
      zpow_add₀ (h.tc0 _ (hm i)), zpow_natCast]
  rw [sum_congr rfl e1, ← mul_sum, h.geom hp.1, prod_pow]
  have hP0 : (∏ i, x i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hx0 i
  by_cases hK : (∏ i, x i) ∈ Kf
  · rw [if_pos (h.pow_pred_eq_one_of_mem_of_ne_zero hK hP0), if_pos hK, mul_comm]
  · have : (∏ i, x i) ^ (Q - 1) ≠ 1 := fun e => hK <| by
      rw [h.mem_K]
      calc (∏ i, x i) ^ Q = (∏ i, x i) ^ (Q - 1) * ∏ i, x i := by
            rw [← pow_succ, Nat.sub_add_cancel h.Q1.le]
        _ = _ := by rw [e, one_mul]
    rw [if_neg this, if_neg hK, mul_zero]

theorem dworkFormValue_eq_split (i0 : Fin s) (lam c : F) (x : Fin s → F) :
    DworkFormValue₂ m i0 lam c x = c * x i0 ^ m + sg m i0 x - lam * ∏ k, x k := by
  simp only [DworkFormValue₂, sg]
  rw [← add_sum_erase univ _ (mem_univ i0), if_pos rfl]
  congr 2
  exact sum_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk), one_mul]

theorem Env.tor_t (h : Env m Q tc mu Kf Rf) (i0 : Fin s) {lam : F} (hl : lam ∈ Kf) {x : Fin s → F}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin s => Rf.erase 0)) (hP : (∏ i, x i) ∈ Kf) :
    ∑ t ∈ Kf.erase 0, (if DworkFormValue₂ m i0 lam t⁻¹ x = 0 then (1 : E) else 0) =
      if lam * (∏ i, x i) - sg m i0 x ≠ 0 then 1 else 0 := by
  have hx1 : ∀ i, x i ∈ Rf := fun i => mem_of_mem_erase (Fintype.mem_piFinset.1 hx i)
  have hx0 : ∀ i, x i ≠ 0 := fun i => ne_of_mem_erase (Fintype.mem_piFinset.1 hx i)
  set d := lam * (∏ i, x i) - sg m i0 x with hd
  set y0 := x i0 ^ m with hy0
  have hy0K : y0 ∈ Kf := (h.mem_R _).1 (hx1 i0)
  have hy00 : y0 ≠ 0 := pow_ne_zero _ (hx0 i0)
  have hdK : d ∈ Kf := by
    rw [hd, sub_eq_add_neg]
    exact h.add_K (h.mul_K hl hP) (h.neg_K (h.sum_K _ _ fun k _ => (h.mem_R _).1 (hx1 k)))
  have hF : ∀ t : F, DworkFormValue₂ m i0 lam t⁻¹ x = t⁻¹ * y0 - d := fun t => by
    rw [dworkFormValue_eq_split, hd]; ring
  simp only [hF]
  by_cases hd0 : d = 0
  · rw [hd0]
    simp only [ne_eq, not_true_eq_false, if_false, sub_zero]
    refine sum_eq_zero fun t ht => ?_
    rw [if_neg (mul_ne_zero (inv_ne_zero (ne_of_mem_erase ht)) hy00)]
  · rw [if_pos hd0, sum_eq_single_of_mem (y0 / d)
      (mem_erase.2 ⟨div_ne_zero hy00 hd0, by
        rw [div_eq_mul_inv]; exact h.mul_K hy0K (h.inv_K hdK)⟩)]
    · rw [if_pos]; field_simp; simp
    · intro t ht hne
      rw [if_neg]
      intro e
      apply hne
      have ht0 := ne_of_mem_erase ht
      have : t⁻¹ * y0 = d := sub_eq_zero.1 e
      rw [← this]; field_simp

theorem Env.tor_bij (h : Env m Q tc mu Kf Rf) (i0 : Fin s) (H : (Fin s → F) → F → E)
    (hH : ∀ x v p, H (Function.update x i0 v) p = H x p) :
    ∑ x ∈ (Fintype.piFinset (fun _ : Fin s => Rf.erase 0)).filter (fun x => (∏ i, x i) ∈ Kf), H x (∏ i, x i) =
      ∑ z ∈ Fintype.piFinset (fun k : Fin s => if k = i0 then {0} else Rf.erase 0),
        ∑ p ∈ Kf.erase 0, H z p := by
  rw [← sum_product']
  have hPr : ∀ (x : Fin s → F) v, ∏ k ∈ univ.erase i0, Function.update x i0 v k = ∏ k ∈ univ.erase i0, x k :=
    fun x v => prod_congr rfl fun k hk => Function.update_of_ne (ne_of_mem_erase hk) _ _
  have hPu : ∀ (x : Fin s → F) v, ∏ k, Function.update x i0 v k = v * ∏ k ∈ univ.erase i0, x k := fun x v => by
    rw [← mul_prod_erase univ _ (mem_univ i0), Function.update_self, hPr]
  refine sum_nbij' (fun x => (Function.update x i0 0, ∏ i, x i))
    (fun z => Function.update z.1 i0 (z.2 / ∏ k ∈ univ.erase i0, z.1 k)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have hx3 := Fintype.mem_piFinset.1 hx1
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun k => ?_, mem_erase.2 ⟨?_, hx2⟩⟩
    · by_cases hk : k = i0
      · subst hk; simp
      · simpa [hk] using hx3 k
    · show (∏ i, x i) ≠ 0
      exact prod_ne_zero_iff.2 fun i _ => ne_of_mem_erase (hx3 i)
  · rintro ⟨z, p⟩ hz
    obtain ⟨hz1, hp⟩ := mem_product.1 hz
    simp only at hz1 hp
    have hz2 := Fintype.mem_piFinset.1 hz1
    have hzk : ∀ k, k ≠ i0 → z k ∈ Rf.erase 0 := fun k hk => by simpa [hk] using hz2 k
    have hPr0 : ∏ k ∈ univ.erase i0, z k ≠ 0 :=
      prod_ne_zero_iff.2 fun k hk => ne_of_mem_erase (hzk k (ne_of_mem_erase hk))
    have hp0 := ne_of_mem_erase hp
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i0
      · rw [hk]
        simp only [Function.update_self]
        refine mem_erase.2 ⟨div_ne_zero hp0 hPr0, (h.mem_R _).2 ?_⟩
        rw [div_pow, ← prod_pow, div_eq_mul_inv]
        refine h.mul_K ((h.mem_K _).2 ?_) (h.inv_K ?_)
        · have := (h.mem_K p).1 (mem_of_mem_erase hp)
          rw [← pow_mul, mul_comm, pow_mul, this]
        · have hprod : ∀ S : Finset (Fin s), (∀ k ∈ S, k ≠ i0) → ∏ k ∈ S, z k ^ m ∈ Kf := fun S => by
            induction S using Finset.induction_on with
            | empty => intro _; simpa using h.one_K
            | insert b S hb ih =>
              intro hS
              rw [prod_insert hb]
              exact h.mul_K ((h.mem_R _).1 (mem_of_mem_erase (hzk b (hS b (mem_insert_self b S)))))
                (ih fun k hk => hS k (mem_insert_of_mem hk))
          exact hprod _ fun k hk => ne_of_mem_erase hk
      · simpa [hk] using hzk k hk
    · rw [hPu, div_mul_cancel₀ _ hPr0]
      exact mem_of_mem_erase hp
  · intro x hx
    have hx3 := Fintype.mem_piFinset.1 (mem_filter.1 hx).1
    have hPr0 : ∏ k ∈ univ.erase i0, x k ≠ 0 :=
      prod_ne_zero_iff.2 fun k _ => ne_of_mem_erase (hx3 k)
    simp only
    rw [hPr, Function.update_idem, ← mul_prod_erase univ x (mem_univ i0), mul_div_assoc, div_self hPr0, mul_one,
      Function.update_eq_self]
  · rintro ⟨z, p⟩ hz
    obtain ⟨hz1, hp⟩ := mem_product.1 hz
    simp only at hz1 hp
    have hz2 := Fintype.mem_piFinset.1 hz1
    have hzk : ∀ k, k ≠ i0 → z k ∈ Rf.erase 0 := fun k hk => by simpa [hk] using hz2 k
    have hPr0 : ∏ k ∈ univ.erase i0, z k ≠ 0 :=
      prod_ne_zero_iff.2 fun k hk => ne_of_mem_erase (hzk k (ne_of_mem_erase hk))
    have hz0 : z i0 = 0 := by simpa using hz2 i0
    simp only
    rw [Function.update_idem, hPu, div_mul_cancel₀ _ hPr0, ← hz0, Function.update_eq_self]
  · intro x hx
    simp only
    rw [hH]

end DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank

variable {F E : Type} [Field F] [Field E]
variable {m Q : ℕ} {tc : F → E} {mu Kf Rf : Finset F} {s : ℕ}

def CoordinateZeroSliceAllRanks (Kf : Finset F) (i0 k : Fin s) : Finset F := if k = i0 then {0} else Kf.erase 0
def ps (m Q : ℕ) (tc : F → E) (a : Fin s → ℕ) (i0 k : Fin s) (y : F) : E :=
  if k = i0 then 1 else chi m Q tc y ^ (-(a k : ℤ))
def fT (m Q : ℕ) (tc : F → E) (a : Fin s → ℕ) (i0 : Fin s) : Fin s → F → E :=
  ((T0 a).erase i0).piecewise (fun _ => nz F E) ((T0 a).piecewise (fun _ => dl F E) (fB m Q tc a))

theorem Env.coordFactor_eq_ite_weilCharacterSupport (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 : Fin s) (ha0 : a i0 = 0)
    (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) (k : Fin s) (v : F) (hv : v ∈ Kf) :
    fT m Q tc a i0 k v = if v ∈ CoordinateZeroSliceAllRanks Kf i0 k then ps m Q tc a i0 k v else 0 := by
  have hi0 : i0 ∈ T0 a := by simp [T0, ha0]
  by_cases hk : k = i0
  · subst hk
    simp only [fT, CoordinateZeroSliceAllRanks, ps, if_true, piecewise_eq_of_notMem _ _ _ (notMem_erase k _),
      piecewise_eq_of_mem _ _ _ hi0, dl, mem_singleton]
  · by_cases hT : k ∈ T0 a
    · have hak : a k = 0 := by simpa [T0] using hT
      simp only [fT, piecewise_eq_of_mem _ _ _ (mem_erase.2 ⟨hk, hT⟩), nz, CoordinateZeroSliceAllRanks, ps, if_neg hk, mem_erase, hak]
      by_cases hv0 : v = 0 <;> simp [hv0, hv]
    · have hnd : ¬ (m : ℤ) ∣ a k := (ha k).resolve_left (by simpa [T0] using hT)
      have hE : k ∉ (T0 a).erase i0 := fun q => hT (mem_of_mem_erase q)
      simp only [fT, piecewise_eq_of_notMem _ _ _ hE, piecewise_eq_of_notMem _ _ _ hT, CoordinateZeroSliceAllRanks, ps, if_neg hk,
        mem_erase, fB]
      by_cases hv0 : v = 0
      · simp [hv0, ch, hnd]
      · simp [hv0, hv, ch]

theorem Env.sum_support_eq_hyperplaneProductSum (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 : Fin s) (ha0 : a i0 = 0)
    (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) :
    ∑ y ∈ Fintype.piFinset (CoordinateZeroSliceAllRanks Kf i0), (if ∑ k, y k = 0 then (1 : E) else 0) * ∏ k, ps m Q tc a i0 k (y k) =
      HyperplaneProductSum Kf (fT m Q tc a i0) := by
  rw [HyperplaneProductSum, sum_filter]
  have hBK : ∀ k, CoordinateZeroSliceAllRanks Kf i0 k ⊆ Kf := fun k v hv => by
    by_cases hk : k = i0
    · simp only [CoordinateZeroSliceAllRanks, if_pos hk, mem_singleton] at hv; rw [hv]; exact h.zero_K
    · simp only [CoordinateZeroSliceAllRanks, if_neg hk] at hv; exact mem_of_mem_erase hv
  have hsub : Fintype.piFinset (CoordinateZeroSliceAllRanks Kf i0) ⊆ Fintype.piFinset (fun _ : Fin s => Kf) :=
    fun y hy => Fintype.mem_piFinset.2 fun k => hBK k (Fintype.mem_piFinset.1 hy k)
  have hz : ∀ y ∈ Fintype.piFinset (fun _ : Fin s => Kf), y ∉ Fintype.piFinset (CoordinateZeroSliceAllRanks Kf i0) →
      (if ∑ k, y k = 0 then ∏ k, fT m Q tc a i0 k (y k) else 0) = 0 := by
    intro y hy hn
    have hy1 := Fintype.mem_piFinset.1 hy
    obtain ⟨k, hk⟩ : ∃ k, y k ∉ CoordinateZeroSliceAllRanks Kf i0 k := by
      by_contra hc; push Not at hc; exact hn (Fintype.mem_piFinset.2 hc)
    split_ifs
    · refine prod_eq_zero (mem_univ k) ?_
      rw [h.coordFactor_eq_ite_weilCharacterSupport a i0 ha0 ha k _ (hy1 k), if_neg hk]
    · rfl
  rw [← sum_subset hsub hz]
  refine sum_congr rfl fun y hy => ?_
  have hy1 := Fintype.mem_piFinset.1 hy
  by_cases hs : ∑ k, y k = 0
  · rw [if_pos hs, if_pos hs, one_mul]
    refine prod_congr rfl fun k _ => ?_
    rw [h.coordFactor_eq_ite_weilCharacterSupport a i0 ha0 ha k _ (hBK k (hy1 k)), if_pos (hy1 k)]
  · rw [if_neg hs, if_neg hs, zero_mul]

theorem Env.sum_ps (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 k1 : Fin s) (hne : k1 ≠ i0)
    (hk1 : ¬ (m : ℤ) ∣ a k1) :
    ∑ y ∈ Fintype.piFinset (CoordinateZeroSliceAllRanks Kf i0), ∏ k, ps m Q tc a i0 k (y k) = 0 := by
  rw [← Finset.prod_univ_sum]
  refine prod_eq_zero (mem_univ k1) ?_
  simp only [CoordinateZeroSliceAllRanks, ps, if_neg hne, chi]
  exact h.orthK _ (by rwa [dvd_neg])

theorem Env.count_p (h : Env m Q tc mu Kf Rf) {lam σ : F} (hl : lam ∈ Kf) (hl0 : lam ≠ 0) (hσ : σ ∈ Kf) :
    ∑ p ∈ Kf.erase 0, (if lam * p - σ ≠ 0 then (1 : E) else 0) =
      ((Q : E) - 2) + if σ = 0 then 1 else 0 := by
  have hc : ((Kf.erase 0).card : E) = (Q : E) - 1 := by
    rw [card_erase_of_mem h.zero_K, h.cardK, Nat.cast_sub h.Q1.le]; simp
  by_cases h0 : σ = 0
  · subst h0
    have : ∀ p ∈ Kf.erase 0, (if lam * p - 0 ≠ 0 then (1 : E) else 0) = 1 := fun p hp => by
      rw [if_pos]; simpa using ⟨hl0, ne_of_mem_erase hp⟩
    rw [sum_congr rfl this, if_pos rfl]
    simp only [sum_const, nsmul_eq_mul, mul_one, hc]
    ring
  · have hm : σ / lam ∈ Kf.erase 0 :=
      mem_erase.2 ⟨div_ne_zero h0 hl0, by rw [div_eq_mul_inv]; exact h.mul_K hσ (h.inv_K hl)⟩
    have e1 : ∀ p ∈ Kf.erase 0, (if lam * p - σ ≠ 0 then (1 : E) else 0) =
        1 - if p = σ / lam then 1 else 0 := fun p _ => by
      by_cases hp : p = σ / lam
      · subst hp; simp [mul_div_cancel₀ _ hl0]
      · have : lam * p - σ ≠ 0 := fun e => hp (by
          rw [eq_div_iff hl0, mul_comm]; exact sub_eq_zero.1 e)
        simp [hp, this]
    rw [sum_congr rfl e1, sum_sub_distrib, sum_ite_eq' _ _ _, if_pos hm, if_neg h0]
    simp only [sum_const, nsmul_eq_mul, mul_one, hc]
    ring

theorem Env.slice (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 k1 : Fin s) (ha0 : a i0 = 0)
    (hk1 : ¬ (m : ℤ) ∣ a k1) (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) :
    ∑ z ∈ Fintype.piFinset (fun k : Fin s => if k = i0 then ({0} : Finset F) else Rf.erase 0),
      TorusPointCharacterAllRanks m Q tc a z * (((Q : E) - 2) + if sg m i0 z = 0 then 1 else 0) =
    (m : E) ^ (s - 1) * HyperplaneProductSum Kf (fT m Q tc a i0) := by
  have hne : k1 ≠ i0 := fun e => by rw [e, ha0] at hk1; simp at hk1
  have hp := push m (fun k : Fin s => if k = i0 then ({0} : Finset F) else Rf.erase 0) (CoordinateZeroSliceAllRanks Kf i0)
    (fun k t => chi m Q tc (t ^ m) ^ (-(a k : ℤ)))
    (fun k y => (if k = i0 then 1 else (m : E)) * ps m Q tc a i0 k y)
    (fun y => ((Q : E) - 2) + if ∑ k, y k = 0 then 1 else 0) ?_ ?_
  · have e1 : ∀ z ∈ Fintype.piFinset (fun k : Fin s => if k = i0 then ({0} : Finset F) else Rf.erase 0),
        TorusPointCharacterAllRanks m Q tc a z * (((Q : E) - 2) + if sg m i0 z = 0 then 1 else 0) =
        (((Q : E) - 2) + if ∑ k, (fun i => z i ^ m) k = 0 then 1 else 0) *
          ∏ i, chi m Q tc (z i ^ m) ^ (-(a i : ℤ)) := fun z hz => by
      have hz0 : z i0 = 0 := by simpa using Fintype.mem_piFinset.1 hz i0
      have : ∑ k, (fun i => z i ^ m) k = sg m i0 z := by
        simp only [sg]
        rw [← add_sum_erase univ _ (mem_univ i0), hz0, zero_pow h.m0.ne', zero_add]
      rw [this, TorusPointCharacterAllRanks, mul_comm]
    rw [sum_congr rfl e1, hp, ← h.sum_support_eq_hyperplaneProductSum a i0 ha0 ha]
    have hcard : ∏ k : Fin s, (if k = i0 then (1 : E) else (m : E)) = (m : E) ^ (s - 1) := by
      rw [← mul_prod_erase univ _ (mem_univ i0), if_pos rfl, one_mul,
        prod_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)), prod_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
    have e2 : ∀ y ∈ Fintype.piFinset (CoordinateZeroSliceAllRanks Kf i0),
        (((Q : E) - 2) + if ∑ k, y k = 0 then 1 else 0) *
          ∏ i, ((if i = i0 then 1 else (m : E)) * ps m Q tc a i0 i (y i)) =
        (m : E) ^ (s - 1) * (((Q : E) - 2) * ∏ k, ps m Q tc a i0 k (y k) +
          (if ∑ k, y k = 0 then (1 : E) else 0) * ∏ k, ps m Q tc a i0 k (y k)) := fun y _ => by
      rw [prod_mul_distrib, hcard]; ring
    rw [sum_congr rfl e2, ← mul_sum, sum_add_distrib, ← mul_sum, h.sum_ps a i0 k1 hne hk1, mul_zero, zero_add]
  · intro k t ht
    by_cases hk : k = i0
    · simp only [if_pos hk, mem_singleton] at ht
      subst ht
      simp [CoordinateZeroSliceAllRanks, hk, h.m0.ne']
    · simp only [if_neg hk] at ht
      simp only [CoordinateZeroSliceAllRanks, if_neg hk]
      exact mem_erase.2 ⟨pow_ne_zero _ (ne_of_mem_erase ht), (h.mem_R _).1 (mem_of_mem_erase ht)⟩
  · intro k y hy
    by_cases hk : k = i0
    · simp only [CoordinateZeroSliceAllRanks, if_pos hk, mem_singleton] at hy
      subst hy
      have : ({0} : Finset F).filter (fun t => t ^ m = 0) = {0} := by
        ext t; simp only [mem_filter, mem_singleton]
        exact ⟨fun H => H.1, fun H => ⟨H, by rw [H, zero_pow h.m0.ne']⟩⟩
      subst hk
      simp only [if_true, this, sum_singleton, ps]
      rw [ha0]; simp [h.m0.ne']
    · simp only [CoordinateZeroSliceAllRanks, if_neg hk] at hy
      have hy0 := ne_of_mem_erase hy
      have hy1 := mem_of_mem_erase hy
      have hset : (Rf.erase 0).filter (fun t => t ^ m = y) = Rf.filter (fun t => t ^ m = y) := by
        ext t
        simp only [mem_filter, mem_erase]
        refine ⟨fun H => ⟨H.1.2, H.2⟩, fun H => ⟨⟨?_, H.1⟩, H.2⟩⟩
        rintro rfl
        exact hy0 (by rw [← H.2, zero_pow h.m0.ne'])
      simp only [if_neg hk, hset, ps]
      have e3 : ∀ t ∈ Rf.filter (fun t => t ^ m = y), chi m Q tc (t ^ m) ^ (-(a k : ℤ)) =
          chi m Q tc y ^ (-(a k : ℤ)) := fun t ht => by rw [(mem_filter.1 ht).2]
      rw [sum_congr rfl e3, sum_const, h.fib y hy1 hy0, nsmul_eq_mul]

end DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank

variable {F E : Type} [Field F] [Field E]
variable {m Q : ℕ} {tc : F → E} {mu Kf Rf : Finset F} {s : ℕ}

theorem Env.hyperplaneProductSum_eq_sign_mul_nonzeroLabelSum (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 k1 : Fin s)
    (hk1 : ¬ (m : ℤ) ∣ a k1) (ha0 : a i0 = 0) :
    HyperplaneProductSum Kf (fT m Q tc a i0) = (-1) ^ ((T0 a).erase i0).card * NonzeroLabelHyperplaneSum m Q tc Kf a := by
  have hT : k1 ∉ T0 a := by
    simp only [T0, mem_filter, mem_univ, true_and]
    intro e; rw [e] at hk1; simp at hk1
  have hT' : k1 ∉ (T0 a).erase i0 := fun q => hT (mem_of_mem_erase q)
  have hs : ∑ v ∈ Kf, (T0 a).piecewise (fun _ => dl F E) (fB m Q tc a) k1 v = 0 := by
    rw [piecewise_eq_of_notMem _ _ _ hT]
    exact h.sum_extendedChar_eq_zero_of_not_dvd (by rwa [dvd_neg])
  rw [fT, h.D_piece k1 _ hT' _ hs, NonzeroLabelHyperplaneSum]
  congr 2
  funext k
  by_cases hk : k ∈ (T0 a).erase i0
  · rw [piecewise_eq_of_mem _ _ _ hk, piecewise_eq_of_mem _ _ _ (mem_of_mem_erase hk)]
  · rw [piecewise_eq_of_notMem _ _ _ hk]

theorem Env.tor_total (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 k1 : Fin s) (ha0 : a i0 = 0)
    (hk1 : ¬ (m : ℤ) ∣ a k1) (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) {lam : F} (hl : lam ∈ Kf) (hl0 : lam ≠ 0) :
    ∑ t ∈ Kf.erase 0, ∑ j ∈ range m, ∑ x ∈ Fintype.piFinset (fun _ : Fin s => Rf),
      (if (∀ i, x i ≠ 0) ∧ DworkFormValue₂ m i0 lam t⁻¹ x = 0 then ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) else 0) =
    (m : E) * ((m : E) ^ (s - 1) * ((-1) ^ ((T0 a).erase i0).card * NonzeroLabelHyperplaneSum m Q tc Kf a)) := by
  set PR := Fintype.piFinset (fun _ : Fin s => Rf.erase 0) with hPR
  set H : (Fin s → F) → F → E := fun x p => TorusPointCharacterAllRanks m Q tc a x * if lam * p - sg m i0 x ≠ 0 then 1 else 0 with hH
  have hsg : ∀ (x : Fin s → F) v, sg m i0 (Function.update x i0 v) = sg m i0 x := fun x v => by
    simp only [sg]
    exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have hW : ∀ (x : Fin s → F) v, TorusPointCharacterAllRanks m Q tc a (Function.update x i0 v) = TorusPointCharacterAllRanks m Q tc a x := fun x v => by
    simp only [TorusPointCharacterAllRanks]
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k = i0
    · subst hk; simp [ha0]
    · rw [Function.update_of_ne hk]
  have e0 : ∀ x ∈ Fintype.piFinset (fun _ : Fin s => Rf),
      ∑ t ∈ Kf.erase 0, ∑ j ∈ range m,
        (if (∀ i, x i ≠ 0) ∧ DworkFormValue₂ m i0 lam t⁻¹ x = 0 then ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) else 0) =
      if x ∈ PR ∧ (∏ i, x i) ∈ Kf then (m : E) * H x (∏ i, x i) else 0 := fun x hx => by
    have hx1 := Fintype.mem_piFinset.1 hx
    have hPRx : x ∈ PR ↔ ∀ i, x i ≠ 0 := by
      simp only [hPR, Fintype.mem_piFinset, mem_erase]
      exact ⟨fun H i => (H i).1, fun H i => ⟨H i, hx1 i⟩⟩
    by_cases ht : ∀ i, x i ≠ 0
    · have hxP := hPRx.2 ht
      have e1 : ∀ t ∈ Kf.erase 0, ∑ j ∈ range m,
          (if (∀ i, x i ≠ 0) ∧ DworkFormValue₂ m i0 lam t⁻¹ x = 0 then ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) else 0) =
          (if DworkFormValue₂ m i0 lam t⁻¹ x = 0 then (1 : E) else 0) *
            ∑ j ∈ range m, ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) := fun t _ => by
        by_cases hF : DworkFormValue₂ m i0 lam t⁻¹ x = 0
        · simp [ht, hF]
        · simp [hF]
      rw [sum_congr rfl e1, ← sum_mul, h.tor_j a hxP]
      by_cases hK : (∏ i, x i) ∈ Kf
      · have hc : x ∈ PR ∧ (∏ i, x i) ∈ Kf := ⟨hxP, hK⟩
        rw [if_pos hK, h.tor_t i0 hl hxP hK, if_pos hc]
        simp only [hH]; ring
      · rw [if_neg hK, if_neg (fun q => hK q.2), mul_zero]
    · rw [if_neg (fun q => ht (hPRx.1 q.1))]
      refine sum_eq_zero fun t _ => sum_eq_zero fun j _ => if_neg fun q => ht q.1
  have e1 : ∑ t ∈ Kf.erase 0, ∑ j ∈ range m, ∑ x ∈ Fintype.piFinset (fun _ : Fin s => Rf),
      (if (∀ i, x i ≠ 0) ∧ DworkFormValue₂ m i0 lam t⁻¹ x = 0 then ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) else 0) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s => Rf), ∑ t ∈ Kf.erase 0, ∑ j ∈ range m,
      (if (∀ i, x i ≠ 0) ∧ DworkFormValue₂ m i0 lam t⁻¹ x = 0 then ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) else 0) := by
    rw [sum_congr rfl (fun t _ => sum_comm), sum_comm]
  rw [e1, sum_congr rfl e0, ← sum_filter]
  have hset : (Fintype.piFinset (fun _ : Fin s => Rf)).filter (fun x => x ∈ PR ∧ (∏ i, x i) ∈ Kf) =
      PR.filter (fun x => (∏ i, x i) ∈ Kf) := by
    ext x
    simp only [mem_filter, hPR, Fintype.mem_piFinset]
    exact ⟨fun H => H.2, fun H => ⟨fun i => mem_of_mem_erase (H.1 i), H⟩⟩
  rw [hset, ← mul_sum, h.tor_bij i0 H (fun x v p => by simp only [hH]; rw [hW, hsg])]
  congr 1
  have e2 : ∀ z ∈ Fintype.piFinset (fun k : Fin s => if k = i0 then ({0} : Finset F) else Rf.erase 0),
      ∑ p ∈ Kf.erase 0, H z p = TorusPointCharacterAllRanks m Q tc a z * (((Q : E) - 2) + if sg m i0 z = 0 then 1 else 0) := fun z hz => by
    have hz1 := Fintype.mem_piFinset.1 hz
    have hσ : sg m i0 z ∈ Kf := h.sum_K _ _ fun k hk => by
      have := hz1 k
      rw [if_neg (ne_of_mem_erase hk)] at this
      exact (h.mem_R _).1 (mem_of_mem_erase this)
    simp only [hH]
    rw [← mul_sum, h.count_p hl hl0 hσ]
  rw [sum_congr rfl e2, h.slice a i0 k1 ha0 hk1 ha, h.hyperplaneProductSum_eq_sign_mul_nonzeroLabelSum a i0 k1 hk1 ha0]

theorem Env.core (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) (i0 k1 : Fin s) (ha0 : a i0 = 0)
    (hk1 : ¬ (m : ℤ) ∣ a k1) (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) {lam : F} (hl : lam ∈ Kf) (hl0 : lam ≠ 0) :
    ∑ t ∈ Kf.erase 0, (m : E)⁻¹ * ∑ j ∈ range m, ∑ x ∈ (Fintype.piFinset fun _ : Fin s => Rf).filter
      (fun x => x ≠ 0 ∧ DworkFormValue₂ m i0 lam t⁻¹ x = 0), ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) =
    (m : E) ^ (s - 1) * ((Q : E) * ((-1) ^ ((T0 a).erase i0).card * NonzeroLabelHyperplaneSum m Q tc Kf a)) := by
  have hi0 : i0 ∈ T0 a := by simp [T0, ha0]
  have hcard : (T0 a).card = ((T0 a).erase i0).card + 1 := (card_erase_add_one hi0).symm
  have hs : (m : E) ^ s = (m : E) * (m : E) ^ (s - 1) := by
    rw [← pow_succ']; congr 1; have := i0.2; omega
  have split : ∀ t j, ∑ x ∈ (Fintype.piFinset fun _ : Fin s => Rf).filter
      (fun x => x ≠ 0 ∧ DworkFormValue₂ m i0 lam t x = 0), ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) =
      (m : E) ^ s * Bd m Q tc Kf i0 t (fun i => (j : ℤ) - a i) +
        ∑ x ∈ Fintype.piFinset (fun _ : Fin s => Rf),
        (if (∀ i, x i ≠ 0) ∧ DworkFormValue₂ m i0 lam t x = 0 then ∏ i, om Q tc mu ((j : ℤ) - a i) (x i) else 0) := fun t j => by
    rw [← h.bd_push i0 lam t, ← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hz : ∀ i, x i ≠ 0
    · have hx0 : x ≠ 0 := fun e => hz i0 (by rw [e]; rfl)
      have hn : ¬ ∃ i, x i = 0 := fun ⟨i, hi⟩ => hz i hi
      by_cases hF : DworkFormValue₂ m i0 lam t x = 0 <;> simp [hz, hx0, hF]
    · have hn : ∃ i, x i = 0 := by simpa using hz
      by_cases hc : x ≠ 0 ∧ DworkFormValue₂ m i0 lam t x = 0
      · rw [if_pos hc, if_pos ⟨hc.1, hn, hc.2⟩, if_neg (fun q => hz q.1), add_zero]
      · rw [if_neg hc, if_neg (fun q => hc ⟨q.1, q.2.2⟩), if_neg (fun q => hz q.1), add_zero]
  simp only [split, sum_add_distrib, ← mul_sum]
  rw [h.bd_total a i0 k1 ha0 hk1 ha, h.tor_total a i0 k1 ha0 hk1 ha hl hl0, hcard, hs, pow_succ]
  have := h.mE
  field_simp
  ring

theorem Env.nonzeroLabelHyperplaneSum_reindex (h : Env m Q tc mu Kf Rf) (a : Fin s → ℕ) {r : ℕ} (e : Fin r → Fin s)
    (he : Function.Injective e) (hr : ∀ k, k ∉ T0 a ↔ ∃ i, e i = k) (ha : ∀ k, a k = 0 ∨ ¬ (m : ℤ) ∣ a k) :
    NonzeroLabelHyperplaneSum m Q tc Kf a = ∑ y ∈ Fintype.piFinset (fun _ : Fin r => Kf.erase 0),
      if ∑ i, y i = 0 then ∏ i, (chi m Q tc (y i) ^ a (e i))⁻¹ else 0 := by
  set f := (T0 a).piecewise (fun _ => dl F E) (fB m Q tc a) with hf
  set B : Fin s → Finset F := fun k => if k ∈ T0 a then {0} else Kf.erase 0 with hB
  have hfz : ∀ k, ∀ v ∈ Kf, v ∉ B k → f k v = 0 := fun k v hvK hv => by
    by_cases hk : k ∈ T0 a
    · have : v ≠ 0 := by simpa [hB, hk] using hv
      simp [hf, piecewise_eq_of_mem _ _ _ hk, dl, this]
    · have hnd : ¬ (m : ℤ) ∣ a k := (ha k).resolve_left (by simpa [T0] using hk)
      have : v = 0 := by
        by_contra h0
        exact hv (by simp only [hB, if_neg hk]; exact mem_erase.2 ⟨h0, hvK⟩)
      subst this
      simp [hf, piecewise_eq_of_notMem _ _ _ hk, fB, ch, hnd]
  have hBK : ∀ k, B k ⊆ Kf := fun k v hv => by
    by_cases hk : k ∈ T0 a
    · simp only [hB, if_pos hk, mem_singleton] at hv; rw [hv]; exact h.zero_K
    · simp only [hB, if_neg hk] at hv; exact mem_of_mem_erase hv
  have hsub : Fintype.piFinset B ⊆ Fintype.piFinset (fun _ : Fin s => Kf) :=
    fun y hy => Fintype.mem_piFinset.2 fun k => hBK k (Fintype.mem_piFinset.1 hy k)
  have hz : ∀ y ∈ Fintype.piFinset (fun _ : Fin s => Kf), y ∉ Fintype.piFinset B →
      (if ∑ k, y k = 0 then ∏ k, f k (y k) else 0) = 0 := by
    intro y hy hn
    have hy1 := Fintype.mem_piFinset.1 hy
    obtain ⟨k, hk⟩ : ∃ k, y k ∉ B k := by
      by_contra hc; push Not at hc; exact hn (Fintype.mem_piFinset.2 hc)
    split_ifs
    · exact prod_eq_zero (mem_univ k) (hfz k _ (hy1 k) hk)
    · rfl
  have hnotT : ∀ i, e i ∉ T0 a := fun i => (hr (e i)).2 ⟨i, rfl⟩
  have hTr : ∀ k, k ∉ univ.image e → k ∈ T0 a := fun k hk => by
    by_contra hc
    obtain ⟨i, hi⟩ := (hr k).1 hc
    exact hk (mem_image.2 ⟨i, mem_univ i, hi⟩)
  rw [NonzeroLabelHyperplaneSum, HyperplaneProductSum, sum_filter, ← sum_subset hsub hz]
  refine sum_bij' (fun Y _ => Y ∘ e) (fun y _ => Function.extend e y 0) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    refine Fintype.mem_piFinset.2 fun i => ?_
    have := Fintype.mem_piFinset.1 hY (e i)
    simpa only [hB, if_neg (hnotT i), Function.comp] using this
  · intro y hy
    have hy1 := Fintype.mem_piFinset.1 hy
    refine Fintype.mem_piFinset.2 fun k => ?_
    by_cases hk : k ∈ univ.image e
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hk
      rw [he.extend_apply]
      simpa only [hB, if_neg (hnotT i)] using hy1 i
    · have hnr : ¬ ∃ i, e i = k := fun ⟨i, hi⟩ => hk (mem_image.2 ⟨i, mem_univ i, hi⟩)
      rw [Function.extend_apply' _ _ _ hnr]
      simp [hB, hTr k hk]
  · intro Y hY
    funext k
    by_cases hk : k ∈ univ.image e
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hk
      rw [he.extend_apply]; rfl
    · have hnr : ¬ ∃ i, e i = k := fun ⟨i, hi⟩ => hk (mem_image.2 ⟨i, mem_univ i, hi⟩)
      rw [Function.extend_apply' _ _ _ hnr]
      have := Fintype.mem_piFinset.1 hY k
      simp only [hB, if_pos (hTr k hk), mem_singleton] at this
      simp [this]
  · intro y _
    funext i
    simp [he.extend_apply]
  · intro Y hY
    have hY1 := Fintype.mem_piFinset.1 hY
    have hY0 : ∀ k, k ∉ univ.image e → Y k = 0 := fun k hk => by
      have := hY1 k
      simpa only [hB, if_pos (hTr k hk), mem_singleton] using this
    have hs : ∑ i, (Y ∘ e) i = ∑ k, Y k := by
      simp only [Function.comp]
      rw [← sum_image (s := univ) (g := e) (f := Y) (fun _ _ _ _ q => he q)]
      exact sum_subset (subset_univ _) fun k _ hk => hY0 k hk
    have hp : ∏ i, (chi m Q tc ((Y ∘ e) i) ^ a (e i))⁻¹ = ∏ k, f k (Y k) := by
      have e2 : ∀ i : Fin r, (chi m Q tc ((Y ∘ e) i) ^ a (e i))⁻¹ = f (e i) (Y (e i)) := fun i => by
        have hne : Y (e i) ≠ 0 := by
          have := hY1 (e i)
          simp only [hB, if_neg (hnotT i)] at this
          exact ne_of_mem_erase this
        simp only [hf, piecewise_eq_of_notMem _ _ _ (hnotT i), fB, ch, if_neg hne, Function.comp, zpow_neg,
          zpow_natCast]
      rw [prod_congr rfl fun i _ => e2 i,
        ← prod_image (s := univ) (g := e) (f := fun k => f k (Y k)) (fun _ _ _ _ q => he q)]
      refine prod_subset (subset_univ _) fun k _ hk => ?_
      simp [hf, piecewise_eq_of_mem _ _ _ (hTr k hk), hY0 k hk, dl]
    rw [hs, hp]

end DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
end
end
section

open Finset DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank DworkFamily.M.FiniteSubfieldCharSum
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
open DworkFamily.M

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [CharZero L]

theorem rootsOfUnity_finsets_eq {n : ℕ} (hn : 0 < n) : RootsOfUnityFinset₃ k n = rt k n := by
  ext x; rw [mem_rootsOfUnityFinset_iff₂ hn, mem_rootsFinset hn]

theorem zpow_emod {z : L} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) (h0 : z ≠ 0) (e : ℤ) :
    z ^ e = z ^ (e % (m : ℤ)).toNat := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 : ((e % (m : ℤ)).toNat : ℤ) = e % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hmz.ne')
  rw [← zpow_natCast z (e % (m : ℤ)).toNat, h1]
  conv_lhs => rw [← Int.emod_add_mul_ediv e m]
  rw [zpow_add₀ h0, zpow_mul, zpow_natCast, hz, one_zpow, mul_one]

theorem emod_pos {m : ℕ} (hm : 0 < m) {e : ℤ} (he : ¬ (m : ℤ) ∣ e) :
    0 < (e % (m : ℤ)).toNat ∧ (e % (m : ℤ)).toNat < m := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg e hmz.ne'
  have h2 := Int.emod_lt_of_pos e hmz
  have h3 : e % (m : ℤ) ≠ 0 := fun q => he (Int.dvd_of_emod_eq_zero q)
  omega

theorem envOf {m Q : ℕ} {t : k → L} (D : Dat m Q t) (hmk : (m : k) ≠ 0) :
    Env m Q t (RootsOfUnityFinset₃ k m) (insert 0 (RootsOfUnityFinset₃ k (Q - 1))) (insert 0 (RootsOfUnityFinset₃ k ((Q - 1) * m))) := by
  have hm0 := D.m0
  have hQ0 := D.Q0
  have hRm := rootsOfUnity_finsets_eq (k := k) hm0
  have hRQ := rootsOfUnity_finsets_eq (k := k) hQ0
  have h0Q : (0 : k) ∉ RootsOfUnityFinset₃ k (Q - 1) := fun q => ne_zero_of_mem_rootsOfUnityFinset₂ hQ0 q rfl
  have hpQ : 0 < Q := by have := D.hQ; omega
  refine ⟨hm0, Nat.cast_ne_zero.2 hm0.ne', hmk, D.hQ, D.dvd, fun z => mem_rootsOfUnityFinset_iff₂ hm0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, D.add, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst hx; simp [hpQ.ne']
    · rw [mem_insert, hRQ]
      constructor
      · rintro (q | q)
        · exact absurd q hx
        · exact D.S_Q q
      · exact fun q => Or.inr (D.S_of q hx)
  · intro x
    by_cases hx : x = 0
    · subst hx; simp [hm0.ne']
    · have hp : x ^ m ≠ 0 := pow_ne_zero _ hx
      simp only [mem_insert, hx, hp, false_or]
      rw [mem_rootsOfUnityFinset_iff₂ (Nat.mul_pos hQ0 hm0), mem_rootsOfUnityFinset_iff₂ hQ0, ← pow_mul, mul_comm]
  · rw [card_insert_of_notMem h0Q, hRQ, D.cQ]; have := D.hQ; omega
  · intro z hz; rw [hRm] at hz; exact D.t_ne hz
  · intro z hz w hw; rw [hRm] at hz hw; exact D.tmul z hz w hw
  · intro z hz; rw [hRm] at hz; exact D.eqOneOfMapEqOne z hz
  · intro e
    by_cases hd : (m : ℤ) ∣ e
    · rw [if_pos hd, hRm]
      have : ∀ η ∈ rt k m, t η ^ e = 1 := fun η hη => by
        obtain ⟨c, rfl⟩ := hd
        rw [zpow_mul, zpow_natCast, D.powEqOneOnRoots η hη, one_zpow]
      rw [sum_congr rfl this, sum_const, D.cm]; simp
    · rw [if_neg hd, hRm]
      have hd' : ¬ (m : ℤ) ∣ -e := by rwa [dvd_neg]
      obtain ⟨p1, p2⟩ := emod_pos hm0 hd'
      have : ∀ η ∈ rt k m, t η ^ e = (t η ^ (-e % (m : ℤ)).toNat)⁻¹ := fun η hη => by
        rw [← zpow_emod hm0 (D.powEqOneOnRoots η hη) (D.t_ne hη), zpow_neg, inv_inv]
      rw [sum_congr rfl this]
      exact D.sum_t p1 p2
  · intro y hy hy0
    have hyR : y ∈ RootsOfUnityFinset₃ k (Q - 1) := (mem_insert.1 hy).resolve_left hy0
    have : (insert 0 (RootsOfUnityFinset₃ k ((Q - 1) * m))).filter (fun u => u ^ m = y) =
        (RootsOfUnityFinset₃ k ((Q - 1) * m)).filter (fun u => u ^ m = y) := by
      ext u
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨q | q, q2⟩
        · exact absurd (by rw [← q2, q, zero_pow hm0.ne']) hy0
        · exact ⟨q, q2⟩
      · exact fun q => ⟨Or.inr q.1, q.2⟩
    rw [this]
    exact card_fib hQ0 hmk hyR
  · intro e he
    rw [erase_insert h0Q, hRQ]
    obtain ⟨p1, p2⟩ := emod_pos hm0 he
    have : ∀ y ∈ rt k (Q - 1), t (y ^ ((Q - 1) / m)) ^ e = DworkFamily.M.FiniteSubfieldCharSum.chi m Q t y ^ (e % (m : ℤ)).toNat := fun y hy => by
      rw [show t (y ^ ((Q - 1) / m)) = DworkFamily.M.FiniteSubfieldCharSum.chi m Q t y from rfl,
        zpow_emod hm0 (D.chi_pow hy) (D.chi_ne hy)]
    rw [sum_congr rfl this]
    exact D.sum_chi p1 p2

theorem sum_abs {M r Q : ℕ} {t : k → L} (D : Dat (M + 1) Q t) (hN : ((M + 1 : ℕ) : k) ≠ 0)
    (a : Fin (M + 1) → ℕ) (k1 : Fin (M + 1)) (ha0 : a 0 = 0) (hk1 : ¬ ((M + 1 : ℕ) : ℤ) ∣ a k1)
    (ha : ∀ j, a j = 0 ∨ ¬ ((M + 1 : ℕ) : ℤ) ∣ a j) (e : Fin r → Fin (M + 1))
    (he : Function.Injective e) (hr : ∀ j, j ∉ T0 a ↔ ∃ i, e i = j) (hlt : ∀ j, a j < M + 1) :
    ∑ s ∈ RootsOfUnityFinset₃ k (Q - 1), tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ j, ξ j ^ (M + 1) = 1) ∧ ∏ j, ξ j = 1} a Q =
      (-1) ^ ((T0 a).erase 0).card * (Q : L) *
        tcA t (DworkFamily.fer (M + 1) r) {ξ | ∀ i, ξ i ^ (M + 1) = 1} (fun i => a (e i)) Q := by
  have h := envOf D hN
  have hQ := D.hQ
  have hQ0 := D.Q0
  have hQE : (Q : L) - 1 ≠ 0 := by
    have : (Q : L) ≠ 1 := by exact_mod_cast hQ.ne'
    exact sub_ne_zero.2 this
  have hNE : ((M + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)
  have h0Q : (0 : k) ∉ RootsOfUnityFinset₃ k (Q - 1) := fun q => ne_zero_of_mem_rootsOfUnityFinset₂ hQ0 q rfl
  have her : (insert (0 : k) (RootsOfUnityFinset₃ k (Q - 1))).erase 0 = RootsOfUnityFinset₃ k (Q - 1) := erase_insert h0Q
  set Kf := insert (0 : k) (RootsOfUnityFinset₃ k (Q - 1)) with hKf
  set lam : k := ((M + 1 : ℕ) : k) * 1 with hlam
  have hl : lam ∈ Kf := h.mul_K (h.nat_K _) h.one_K
  have hl0 : lam ≠ 0 := by rw [hlam, mul_one]; exact hN
  have hr0 : 0 < r := by
    obtain ⟨i, _⟩ := (hr k1).1 (by
      simp only [T0, mem_filter, mem_univ, true_and]
      intro q; rw [q] at hk1; simp at hk1)
    exact Fin.pos i
  have hj := jacobi_count_closed_form (K := k) (E := L) hQ hr0 hN D.dvd hNE hQE t (fun i => a (e i)) (fun i => by
    have hnd : ¬ ((M + 1 : ℕ) : ℤ) ∣ a (e i) := (ha _).resolve_left (fun q => ((hr (e i)).2 ⟨i, rfl⟩) (by simp [T0, q]))
    have hp : 0 < a (e i) := Nat.pos_of_ne_zero fun q => hnd (by simp [q])
    rw [rootsOfUnity_finsets_eq D.m0]
    exact D.sum_t hp (hlt _))
  have hE := h.nonzeroLabelHyperplaneSum_reindex a e he hr ha
  rw [her] at hE
  have hH : {ξ : Fin (M + 1) → k | (∀ j, ξ j ^ (M + 1) = 1) ∧ ∏ j, ξ j = 1} =
      ↑((Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ k (M + 1))).filter (fun ξ => ∏ j, ξ j = 1)) := by
    ext ξ
    simp [mem_rootsOfUnityFinset_iff₂ (Nat.succ_pos M)]
  have hcard : Nat.card {ξ : Fin (M + 1) → k | (∀ j, ξ j ^ (M + 1) = 1) ∧ ∏ j, ξ j = 1} = (M + 1) ^ M := by
    rw [hH, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_Hf hN
  have hdw : ∀ s ∈ RootsOfUnityFinset₃ k (Q - 1), DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1 = DworkFormValue₂ (M + 1) (0 : Fin (M + 1)) lam s⁻¹ := by
    intro s hs
    have hs0 := ne_zero_of_mem_rootsOfUnityFinset₂ hQ0 hs
    have hs1 := (mem_rootsOfUnityFinset_iff₂ hQ0).1 hs
    have : s ^ (Q - 2) = s⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show Q - 2 + 1 = Q - 1 by omega, hs1])
    rw [this]
    funext x
    simp only [DworkFamily.dw, DworkFormValue₂, hlam, Fin.val_eq_zero_iff]
  have hsum : ∀ s ∈ RootsOfUnityFinset₃ k (Q - 1), tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ j, ξ j ^ (M + 1) = 1) ∧ ∏ j, ξ j = 1} a Q =
      (((M + 1 : ℕ) : L) ^ M * ((Q : L) - 1))⁻¹ * (((M + 1 : ℕ) : L)⁻¹ * ∑ j ∈ range (M + 1),
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₃ k ((Q - 1) * (M + 1)))).filter
          (fun x => x ≠ 0 ∧ DworkFormValue₂ (M + 1) (0 : Fin (M + 1)) lam s⁻¹ x = 0),
        ∏ i, om Q t (RootsOfUnityFinset₃ k (M + 1)) ((j : ℤ) - a i) (x i)) := fun s hs => by
    rw [tcA, hcard, hdw s hs, h.sum_card a]
    push_cast
    rfl
  rw [sum_congr rfl hsum, ← mul_sum]
  have hc := h.core a 0 k1 ha0 hk1 ha hl hl0
  rw [her] at hc
  rw [hc]
  simp only [Nat.add_sub_cancel]
  have hE' : NonzeroLabelHyperplaneSum (M + 1) Q t Kf a = ((Q : L) - 1) *
      tcA t (DworkFamily.fer (M + 1) r) {ξ | ∀ i, ξ i ^ (M + 1) = 1} (fun i => a (e i)) Q := by
    rw [hE, hj]; rfl
  rw [hE']
  have hNM : ((M + 1 : ℕ) : L) ^ M ≠ 0 := pow_ne_zero _ hNE
  field_simp

end DworkFamily.DworkMonodromyAllRanks.TwistedCountAnyRank
end
end
