import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O

private def EndFixedSubgroup {X : Type u} [AddCommGroup X] (P : X →+ X) : AddSubgroup X where
  carrier := {x | P x = x}
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  zero_mem' := by simp
  neg_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [map_neg, ha]

private def FixedPrimaryTorsionSubgroup {X : Type u} [AddCommGroup X] (P : X →+ X) (n₀ : ℕ) :
    AddSubgroup (EndFixedSubgroup P) where
  carrier := {h | ∃ n : ℕ, (n₀ ^ n) • (h : X) = 0}
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    have e1 : (n₀ ^ (i + j)) • (a : X) = 0 := by rw [pow_add, mul_nsmul, hi, nsmul_zero]
    have e2 : (n₀ ^ (i + j)) • (b : X) = 0 := by
      rw [pow_add, mul_comm, mul_nsmul, hj, nsmul_zero]
    simp only [AddSubgroup.coe_add, nsmul_add, e1, e2, add_zero]
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by simp only [AddSubgroup.coe_neg, smul_neg]; rw [hi, neg_zero]⟩

private def FixedPrimaryTorsionEquiv {X : Type u} [AddCommGroup X] (P : X →+ X) (n₀ : ℕ) :
    FixedPrimaryTorsionSubgroup P n₀ ≃ {x : X | P x = x ∧ ∃ n : ℕ, (n₀ ^ n) • x = 0} where
  toFun t := ⟨t.1.1, t.1.2, t.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem eq_zero_of_coprime_nsmul_eq_zero₂ {X : Type u} [AddCommGroup X] {y : X} {a c : ℕ} (hac : a.Coprime c)
    (ha : a • y = 0) (hc : c • y = 0) : y = 0 := by
  have h3 : addOrderOf y ∣ Nat.gcd a c :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero ha) (addOrderOf_dvd_of_nsmul_eq_zero hc)
  rw [Nat.Coprime.gcd_eq_one hac, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h3
  exact h3


theorem fixedPointsCoprimePartOrder_holds : FixedPointsCoprimePartOrder.{u} := by
  intro X _ P n₀ _ hfin
  classical
  have : Finite (EndFixedSubgroup P) := hfin.to_subtype
  have hH : Nat.card {x : X | P x = x} = Nat.card (EndFixedSubgroup P) := rfl
  have hT : Nat.card {x : X | P x = x ∧ ∃ n : ℕ, (n₀ ^ n) • x = 0} = Nat.card (FixedPrimaryTorsionSubgroup P n₀) :=
    (Nat.card_congr (FixedPrimaryTorsionEquiv P n₀)).symm
  have hcm := AddSubgroup.card_mul_index (FixedPrimaryTorsionSubgroup P n₀)
  have hpos : 0 < Nat.card (FixedPrimaryTorsionSubgroup P n₀) := Nat.card_pos
  have hN : Nat.card {x : X | P x = x} / Nat.card {x : X | P x = x ∧ ∃ n : ℕ, (n₀ ^ n) • x = 0}
      = (FixedPrimaryTorsionSubgroup P n₀).index := by
    rw [hH, hT, ← hcm, Nat.mul_div_cancel_left _ hpos]
  rw [hN]
  set T := FixedPrimaryTorsionSubgroup P n₀ with hTdef
  have hcop : T.index.Coprime n₀ := by
    apply Nat.coprime_of_dvd
    intro p hp hpN hpn
    have : Fact p.Prime := ⟨hp⟩
    have : Finite (EndFixedSubgroup P ⧸ T) := inferInstance
    obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' (G := EndFixedSubgroup P ⧸ T) p hpN
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
    have h1 : p • (h : EndFixedSubgroup P ⧸ T) = 0 := by rw [← hq]; exact addOrderOf_nsmul_eq_zero _
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    obtain ⟨c, hc⟩ := hpn
    have h2 : h ∈ T := by
      refine ⟨n + 1, ?_⟩
      have : (n₀ ^ (n + 1)) • (h : X) = c • ((n₀ ^ n) • ((p • h : EndFixedSubgroup P) : X)) := by
        rw [AddSubgroup.coe_nsmul, ← mul_nsmul, ← mul_nsmul, pow_succ, hc]
        congr 1; ring
      rw [this, hn, nsmul_zero]
    have h3 : ((h : EndFixedSubgroup P ⧸ T)) = 0 := (QuotientAddGroup.eq_zero_iff h).mpr h2
    rw [h3, addOrderOf_zero] at hq
    exact hp.one_lt.ne hq
  refine ⟨hcop, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hPx, n, hn⟩
    have : Finite T := inferInstance
    let f : T → T := fun t => T.index • t
    have hinj : Function.Injective f := by
      intro a b hab
      have hab' : T.index • (((a : EndFixedSubgroup P) : X) - ((b : EndFixedSubgroup P) : X)) = 0 := by
        have := congrArg (fun t : T => ((t : EndFixedSubgroup P) : X)) hab
        simp only [f, AddSubgroup.coe_nsmul] at this
        rw [nsmul_sub, this, sub_self]
      obtain ⟨i, hi⟩ := a.2
      obtain ⟨j, hj⟩ := b.2
      have hij : (n₀ ^ (i + j)) • (((a : EndFixedSubgroup P) : X) - ((b : EndFixedSubgroup P) : X)) = 0 := by
        rw [nsmul_sub, pow_add, mul_nsmul, hi, nsmul_zero, mul_comm, mul_nsmul, hj, nsmul_zero,
          sub_zero]
      have := eq_zero_of_coprime_nsmul_eq_zero₂ (Nat.Coprime.pow_right (i + j) hcop) hab' hij
      exact Subtype.ext (Subtype.ext (sub_eq_zero.mp this))
    obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨⟨x, hPx⟩, n, hn⟩
    refine ⟨((t : EndFixedSubgroup P) : X), (t : EndFixedSubgroup P).2, ?_⟩
    have := congrArg (fun t : T => ((t : EndFixedSubgroup P) : X)) ht
    simp only [f, AddSubgroup.coe_nsmul] at this
    exact this.symm
  · rintro ⟨y, hPy, rfl⟩
    have h1 : T.index • ((⟨y, hPy⟩ : EndFixedSubgroup P) : EndFixedSubgroup P ⧸ T) = 0 := by
      rw [AddSubgroup.index]; exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨?_, n, ?_⟩
    · rw [map_nsmul, hPy]
    · simpa [AddSubgroup.coe_nsmul] using hn

end O
end PadicSections
