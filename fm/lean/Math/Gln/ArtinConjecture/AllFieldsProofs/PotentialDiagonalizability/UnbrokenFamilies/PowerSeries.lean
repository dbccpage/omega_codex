import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NilpotencyTransferInFamily
open PowerSeries
open scoped Classical

section fr
variable {A : Type} [CommRing A]

theorem mulLeft_le (q : ℕ) (hq : q ≠ 0) (g g' : ℕ) :
    AddMonoidHom.mulLeft q g ≤ AddMonoidHom.mulLeft q g' ↔ g ≤ g' := by
  simp only [AddMonoidHom.coe_mulLeft]
  exact Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hq)

theorem mulLeft_inj (q : ℕ) (hq : q ≠ 0) : Function.Injective (AddMonoidHom.mulLeft q) := fun a b h => by
  simp only [AddMonoidHom.coe_mulLeft] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h

def fr (q : ℕ) (hq : q ≠ 0) : PowerSeries A →+* PowerSeries A :=
  (HahnSeries.toPowerSeries (R := A)).toRingHom.comp
    ((HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft q) (mulLeft_inj q hq) (mulLeft_le q hq)).comp
      (HahnSeries.toPowerSeries (R := A)).symm.toRingHom)

theorem coeff_fr (q : ℕ) (hq : q ≠ 0) (F : PowerSeries A) (l : ℕ) :
    coeff l (fr q hq F) = if q ∣ l then coeff (l / q) F else 0 := by
  simp only [fr, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HahnSeries.coeff_toPowerSeries, HahnSeries.embDomainRingHom_apply]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hq), ← HahnSeries.coeff_toPowerSeries_symm]
    convert HahnSeries.embDomain_coeff (a := c) using 2
    all_goals rfl
  · rw [HahnSeries.embDomain_of_notMem_range]
    rintro ⟨c, hc⟩
    exact h ⟨c, by simpa using hc.symm⟩

theorem map_fr {B : Type} [CommRing B] (f : A →+* B) (q : ℕ) (hq : q ≠ 0) (F : PowerSeries A) :
    map f (fr q hq F) = fr q hq (map f F) := by
  ext l
  simp only [coeff_map, coeff_fr]
  split_ifs <;> simp

theorem fr_C (q : ℕ) (hq : q ≠ 0) (a : A) : fr q hq (C a) = C a := by
  ext l
  simp only [coeff_fr, coeff_C]
  by_cases h0 : l = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs with h1 h2
    · exact absurd (Nat.eq_zero_of_dvd_of_div_eq_zero h1 h2) h0
    · rfl
    · rfl
end fr

section lc
variable {A : Type} [CommRing A]
def lc (F : PowerSeries A) : A := coeff F.order.toNat F

theorem lc_ne {F : PowerSeries A} (h : F ≠ 0) : lc F ≠ 0 := coeff_order h

theorem order_fr (q : ℕ) (hq : q ≠ 0) {F : PowerSeries A} (h : F ≠ 0) :
    (fr q hq F).order = ((q * F.order.toNat : ℕ) : ℕ∞) := by
  rw [order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [coeff_fr, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]
    exact coeff_order h
  · rw [coeff_fr]
    split_ifs with hd
    · obtain ⟨c, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hq)]
      exact coeff_of_lt_order_toNat c (by nlinarith [Nat.pos_of_ne_zero hq])
    · rfl

theorem lc_fr (q : ℕ) (hq : q ≠ 0) {F : PowerSeries A} (h : F ≠ 0) : lc (fr q hq F) = lc F := by
  rw [lc, order_fr q hq h, ENat.toNat_natCast, coeff_fr, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]
  rfl

theorem lc_map {B : Type} [CommRing B] (f : A →+* B) (hf : Function.Injective f) (F : PowerSeries A) :
    lc (map f F) = f (lc F) := by
  have : (map f F).order = F.order := by
    by_cases h : F = 0
    · subst h; simp
    have hF' : F.order ≠ ⊤ := by rwa [ne_eq, order_eq_top]
    conv_rhs => rw [← ENat.natCast_toNat hF']
    rw [order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [coeff_map]; exact fun e => coeff_order h (hf (e.trans (map_zero f).symm))
    · rw [coeff_map, coeff_of_lt_order_toNat i hi, map_zero]
  rw [lc, lc, this, coeff_map]

variable [IsDomain A]
theorem lc_mul {F G : PowerSeries A} (hF : F ≠ 0) (hG : G ≠ 0) : lc (F * G) = lc F * lc G := by
  have hF' : F.order ≠ ⊤ := by rwa [ne_eq, order_eq_top]
  have hG' : G.order ≠ ⊤ := by rwa [ne_eq, order_eq_top]
  rw [lc, order_mul, ENat.toNat_add hF' hG', coeff_mul,
    Finset.sum_eq_single (F.order.toNat, G.order.toNat)]
  · rfl
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    rcases lt_trichotomy x F.order.toNat with h | h | h
    · rw [coeff_of_lt_order_toNat x h, zero_mul]
    · exact absurd (Prod.ext h (by simp only at hxy ⊢; omega)) hne
    · rw [coeff_of_lt_order_toNat y (by simp only at hxy; omega), mul_zero]
  · intro h; exact absurd (by simp) h
end lc

section eig
variable {k : Type} [Field k] {ι : Type} [Fintype ι]

def xs (q : ℕ) (hq : 2 ≤ q) (B : Matrix ι ι (PowerSeries k)) (β : k) (v0 : ι → k) : ℕ → ι → k
  | 0 => v0
  | m + 1 => β⁻¹ • ∑ l : Fin (m + 2),
      if q ∣ l.val then (B.map (coeff (m + 1 - l.val))).mulVec (xs q hq B β v0 (l.val / q)) else 0
decreasing_by
  have := l.isLt
  exact lt_of_le_of_lt (Nat.div_le_div_right (by omega)) (Nat.div_lt_self (by omega) (by omega))

theorem ext_eig (q : ℕ) (hq : 2 ≤ q) (B : Matrix ι ι (PowerSeries k)) (β : k) (hβ : β ≠ 0) (v0 : ι → k)
    (hv : (B.map constantCoeff).mulVec v0 = β • v0) :
    B.mulVec (fun b => fr q (by omega) (mk fun m => xs q hq B β v0 m b)) =
      fun a => C β * mk (fun m => xs q hq B β v0 m a) := by
  funext a
  ext m
  rw [coeff_C_mul, coeff_mk, Matrix.mulVec, dotProduct, map_sum]
  simp_rw [coeff_mul, coeff_fr, coeff_mk]
  cases m with
  | zero =>
    have := congrFun hv a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this
    simp [xs, this]
  | succ m =>
    have lhs : ∀ b, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
        coeff p.1 (B a b) * (if q ∣ p.2 then xs q hq B β v0 (p.2 / q) b else 0) =
        ∑ l : Fin (m + 2), coeff (m + 1 - l.val) (B a b) *
          (if q ∣ l.val then xs q hq B β v0 (l.val / q) b else 0) := by
      intro b
      rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range]
      rfl
    simp_rw [lhs]
    rw [Finset.sum_comm]
    rw [xs, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · simp [Matrix.mulVec, dotProduct]
    · simp
end eig
end ArtinAllFieldsProofs.NilpotencyTransferInFamily
