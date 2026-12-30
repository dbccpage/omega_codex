import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FiniteFieldExtension

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable (ka Om : Type) [Field ka] [Finite ka] [Field Om] [Algebra ka Om] [IsAlgClosed Om]

omit [IsAlgClosed Om] in
theorem absDegE_rootSet {n : ℕ} (hn : 0 < n) :
    ((absDegE ka Om n : IntermediateField ka Om) : Set Om) =
      (X ^ (Nat.card ka ^ n) - X : ka[X]).rootSet Om := by
  have := Fintype.ofFinite ka
  have hq : 1 < Nat.card ka := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hne : (X ^ (Nat.card ka ^ n) - X : ka[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero ka hn.ne' hq
  ext x
  rw [mem_rootSet_of_ne hne]
  simp [absDegE_mem, sub_eq_zero]

theorem absDegE_card {n : ℕ} (hn : 0 < n) : Nat.card (absDegE ka Om n) = Nat.card ka ^ n := by
  have := Fintype.ofFinite ka
  have hq : 1 < Nat.card ka := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hc : CharP ka (ringChar ka) := ringChar.charP ka
  obtain ⟨k, hp, hk⟩ := FiniteField.card ka (ringChar ka)
  have hdvd : ringChar ka ∣ Nat.card ka ^ n := by
    rw [Nat.card_eq_fintype_card, hk]
    exact dvd_pow (dvd_pow_self _ k.ne_zero) hn.ne'
  have hsep := galois_poly_separable (K := ka) (ringChar ka) (Nat.card ka ^ n) hdvd
  have e := Nat.card_congr (CompatibilityTheory.Equiv.setCongr (absDegE_rootSet ka Om hn))
  rw [show Nat.card (absDegE ka Om n) = Nat.card ((absDegE ka Om n : IntermediateField ka Om) : Set Om)
    from rfl, e, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _),
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq ka hn.ne' hq]

theorem absDegE_finite {n : ℕ} (hn : 0 < n) : Finite (absDegE ka Om n) :=
  Nat.finite_of_card_ne_zero (by
    rw [absDegE_card ka Om hn]; exact pow_ne_zero _ Nat.card_pos.ne')

theorem absDegE_finrank {n : ℕ} (hn : 0 < n) : Module.finrank ka (absDegE ka Om n) = n := by
  have := Fintype.ofFinite ka
  have := absDegE_finite ka Om hn
  have := Fintype.ofFinite (absDegE ka Om n)
  have hq : 1 < Nat.card ka := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have h := absDegE_card ka Om hn
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ka), ← Nat.card_eq_fintype_card] at h
  exact Nat.pow_right_injective hq h

def absDegFr {n : ℕ} (hn : 0 < n) : absDegE ka Om n ≃ₐ[ka] absDegE ka Om n :=
  haveI := Fintype.ofFinite ka
  haveI := absDegE_finite ka Om hn
  FiniteField.frobeniusAlgEquivOfAlgebraic ka (absDegE ka Om n)

theorem absDegFr_pow_apply {n : ℕ} (hn : 0 < n) (j : ℕ) (x : absDegE ka Om n) :
    (((absDegFr ka Om hn ^ j) x : absDegE ka Om n) : Om) = (x : Om) ^ (Nat.card ka ^ j) := by
  letI := Fintype.ofFinite ka
  letI := absDegE_finite ka Om hn
  rw [absDegFr, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card]
  exact SubmonoidClass.coe_pow x _

theorem absDegFr_orderOf {n : ℕ} (hn : 0 < n) : orderOf (absDegFr ka Om hn) = n := by
  haveI := Fintype.ofFinite ka
  haveI := absDegE_finite ka Om hn
  rw [absDegFr, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, absDegE_finrank ka Om hn]

def absDegPhi {n : ℕ} (hn : 0 < n) :
    Multiplicative (ZMod n) →* (absDegE ka Om n ≃ₐ[ka] absDegE ka Om n) where
  toFun j := absDegFr ka Om hn ^ (Multiplicative.toAdd j).val
  map_one' := by simp
  map_mul' a b := by
    haveI : NeZero n := ⟨hn.ne'⟩
    have h := pow_mod_orderOf (absDegFr ka Om hn)
      ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
    rw [absDegFr_orderOf] at h
    rw [toAdd_mul, ZMod.val_add, h, pow_add]

theorem absDegPhi_apply {n : ℕ} (hn : 0 < n) (j : Multiplicative (ZMod n)) :
    absDegPhi ka Om hn j = absDegFr ka Om hn ^ (Multiplicative.toAdd j).val := rfl

theorem absDegPhi_bij {n : ℕ} (hn : 0 < n) : Function.Bijective (absDegPhi ka Om hn) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro a b hab
    rw [absDegPhi_apply, absDegPhi_apply, pow_eq_pow_iff_modEq, absDegFr_orderOf] at hab
    have := Nat.ModEq.eq_of_lt_of_lt hab (ZMod.val_lt _) (ZMod.val_lt _)
    exact Multiplicative.toAdd.injective (ZMod.val_injective n this)
  · intro f
    letI := Fintype.ofFinite ka
    letI := absDegE_finite ka Om hn
    obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow ka
      (absDegE ka Om n)).2 f
    have hin : i.1 < n := lt_of_lt_of_eq i.2 (absDegE_finrank ka Om hn)
    refine ⟨Multiplicative.ofAdd (i.1 : ZMod n), ?_⟩
    rw [absDegPhi_apply, toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hin]
    exact hi

def absDegPhiE {n : ℕ} (hn : 0 < n) :
    Multiplicative (ZMod n) ≃* (absDegE ka Om n ≃ₐ[ka] absDegE ka Om n) :=
  MulEquiv.ofBijective (absDegPhi ka Om hn) (absDegPhi_bij ka Om hn)

theorem absDegPhiE_apply {n : ℕ} (hn : 0 < n) (j : Multiplicative (ZMod n)) :
    absDegPhiE ka Om hn j = absDegFr ka Om hn ^ (Multiplicative.toAdd j).val := rfl

end G
end PadicSections

end
