import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem autPow_add_apply (s : ConstantPreservingAut₃ k F) (a b : ℕ) (x : F) :
    (ConstantPreservingAutPowers.pow s (a + b)).σ x = (ConstantPreservingAutPowers.pow s a).σ ((ConstantPreservingAutPowers.pow s b).σ x) := by
  induction a with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ a ih => rw [Nat.succ_add, ConstantPreservingAutPowers.pow_succ_apply, ih, ConstantPreservingAutPowers.pow_succ_apply]

theorem autPow_mul_apply_eq_self (s : ConstantPreservingAut₃ k F) (a : ℕ) (x : F) (hx : (ConstantPreservingAutPowers.pow s a).σ x = x) (n : ℕ) :
    (ConstantPreservingAutPowers.pow s (a * n)).σ x = x := by
  induction n with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ n ih => rw [Nat.mul_succ, autPow_add_apply, hx, ih]

theorem pow_pow_eq_self_of_pow_eq_self₁₁ {K : Type*} [CommMonoid K] (c : K) (a : ℕ) (hc : c ^ a = c) (s : ℕ) :
    c ^ (a ^ s) = c := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, pow_mul, ih, hc]

def FrobeniusPeriodicSubfield₂ {q : ℕ} (m : FrobeniusModel q k F) : Subfield F where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (ConstantPreservingAutPowers.pow m.pi n).σ x = x}
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    rw [map_mul, autPow_mul_apply_eq_self _ a x hx, mul_comm a b, autPow_mul_apply_eq_self _ b y hy]
  one_mem' := ⟨1, one_pos, map_one _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    rw [map_add, autPow_mul_apply_eq_self _ a x hx, mul_comm a b, autPow_mul_apply_eq_self _ b y hy]
  zero_mem' := ⟨1, one_pos, map_zero _⟩
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [map_neg, hx]⟩
  inv_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [map_inv₀, hx]⟩

theorem exists_frobenius_pow_fixing_function (q : ℕ) : FunctionFixedByFrobeniusPow.{u} q := by
  intro k F _ _ _ _ _ _ hk _ m x
  let K0 : IntermediateField k F := (FrobeniusPeriodicSubfield₂ m).toIntermediateField fun c => by
    obtain ⟨n, hn, hc⟩ := hk c
    refine ⟨n, hn, ?_⟩
    rw [FrobeniusModel.pow_const, pow_mul', pow_pow_eq_self_of_pow_eq_self₁₁ c (q ^ n) hc]
  have hS : {y : F | m.pi.σ y = y} ⊆ (K0 : Set F) := fun y hy => ⟨1, one_pos, by
    rw [ConstantPreservingAutPowers.pow_succ_apply, ConstantPreservingAutPowers.pow_zero_apply]; exact hy⟩
  have htop : K0 = ⊤ := by
    rw [eq_top_iff, ← m.gen]
    exact IntermediateField.adjoin_le_iff.2 hS
  have hx : x ∈ K0 := by rw [htop]; exact IntermediateField.mem_top
  exact hx

end O
end PadicSections
