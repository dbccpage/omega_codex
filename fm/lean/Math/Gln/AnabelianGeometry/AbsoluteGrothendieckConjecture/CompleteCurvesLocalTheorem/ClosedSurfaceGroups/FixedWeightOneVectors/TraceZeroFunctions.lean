import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
variable {Q O : Type} [CommGroup Q] [CommRing O] (Sb : Subgroup Q) [Fintype Sb]

def hc_K (f : Q → O) : Prop := ∀ q, ∑ t : Sb, f (t * q) = 0

theorem hc_beta : ∃ β : Q → O, ∀ q, ∑ t : Sb, β (t * q) = 1 := by
  classical
  refine ⟨fun q => if q = (q : Q ⧸ Sb).out then 1 else 0, fun q => ?_⟩
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul Sb q
  have e : ∀ j : Sb, (((j : Q) * q : Q) : Q ⧸ Sb) = (q : Q ⧸ Sb) := fun j => by
    rw [mul_comm]
    exact QuotientGroup.mk_mul_of_mem q j.2
  simp only [e, ht, mul_comm q, mul_left_inj, SetLike.coe_eq_coe]
  simp

def hc_J {J : Type} [Fintype J] (e : J → Q) : AddSubgroup (Q → O) where
  carrier := {f | ∃ κ : J → Q → O, (∀ j, hc_K Sb (κ j)) ∧ ∀ q, f q = ∑ j, (κ j (q * e j) - κ j q)}
  zero_mem' := ⟨0, fun j q => by simp, fun q => by simp⟩
  add_mem' := by
    rintro f g ⟨κ, h1, h2⟩ ⟨κ', h3, h4⟩
    refine ⟨κ + κ', fun j q => ?_, fun q => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [h1 j q, h3 j q, add_zero]
    · simp only [Pi.add_apply, h2, h4, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  neg_mem' := by
    rintro f ⟨κ, h1, h2⟩
    refine ⟨-κ, fun j q => ?_, fun q => ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      rw [h1 j q, neg_zero]
    · simp only [Pi.neg_apply, h2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem hc_K_sh {f : Q → O} (h : hc_K Sb f) (x : Q) : hc_K Sb fun q => f (q * x) := fun q => by
  simpa only [mul_assoc] using h (q * x)

theorem hc_J_one {J : Type} [Fintype J] (e : J → Q) (he : Subgroup.closure (Set.range e) = ⊤) (x : Q) :
    ∀ f : Q → O, hc_K Sb f → (fun q => f (q * x) - f q) ∈ hc_J Sb e := by
  classical
  have hx : x ∈ Subgroup.closure (Set.range e) := he ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro f hf
    refine ⟨fun i => if i = j then f else 0, fun i q => ?_, fun q => ?_⟩
    · by_cases h : i = j
      · simpa [h] using hf q
      · simp [h]
    · rw [Finset.sum_eq_single j] <;> simp +contextual
  | one =>
    intro f _
    simp only [mul_one, sub_self]
    exact (hc_J (O := O) Sb e).zero_mem
  | mul x y _ _ ihx ihy =>
    intro f hf
    convert (hc_J Sb e).add_mem (ihx _ (hc_K_sh Sb hf y)) (ihy f hf) using 1
    funext q
    simp [mul_assoc]
  | inv x _ ih =>
    intro f hf
    convert (hc_J Sb e).neg_mem (ih _ (hc_K_sh Sb hf x⁻¹)) using 1
    funext q
    simp

theorem hc_J_two {J : Type} [Fintype J] (e : J → Q) (he : Subgroup.closure (Set.range e) = ⊤) (n : ℕ)
    (hn : ∀ q : Q, q ^ n = 1) (s : Sb) (f : Q → O) :
    (fun q => (n : O) * (f q - f (q * s))) ∈ hc_J Sb e := by
  have hK : hc_K Sb fun q => f q - f (q * s) := fun q => by
    rw [Finset.sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp (Equiv.mulRight s)]
    exact Finset.sum_congr rfl fun t _ => congrArg f (by simp [mul_right_comm])
  have := (hc_J (O := O) Sb e).neg_mem ((hc_J (O := O) Sb e).sum_mem fun j (_ : j ∈ Finset.range n) =>
    hc_J_one Sb e he ((s : Q) ^ j) _ hK)
  convert this using 1
  funext q
  have t := Finset.sum_range_sub' (fun j => f (q * (s : Q) ^ j)) n
  simp only [pow_succ, hn, pow_zero, sub_self, ← mul_assoc] at t
  simp only [Pi.neg_apply, Finset.sum_apply]
  rw [Finset.sum_sub_distrib, t]
  simp [mul_sub]

theorem hc_alg {J : Type} [Fintype J] (e : J → Q) (he : Subgroup.closure (Set.range e) = ⊤) (n : ℕ)
    (hn : ∀ q : Q, q ^ n = 1) (f : Q → O) (hf : hc_K Sb f) : (fun q => (n : O) * f q) ∈ hc_J Sb e := by
  obtain ⟨β, hβ⟩ := hc_beta (O := O) Sb
  have := (hc_J (O := O) Sb e).sum_mem fun t (_ : t ∈ (Finset.univ : Finset Sb)) =>
    hc_J_two Sb e he n hn t fun q => f q * β ((t⁻¹ : Sb) * q)
  convert this using 1
  funext q
  have e1 : ∑ t : Sb, β ((t⁻¹ : Sb) * q) = 1 := (Equiv.sum_comp (Equiv.inv Sb) fun t : Sb => β (t * q)).trans (hβ q)
  have e2 : ∀ t : Sb, ((t⁻¹ : Sb) : Q) * (q * t) = q := fun t => by
    rw [Subgroup.coe_inv, mul_comm q, inv_mul_cancel_left]
  simp only [Finset.sum_apply, e2]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1]
  simp only [mul_comm q, hf q]
  ring
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
