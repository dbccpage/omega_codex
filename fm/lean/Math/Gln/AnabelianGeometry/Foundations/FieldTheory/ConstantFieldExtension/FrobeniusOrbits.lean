import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumField

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem galois_pow_mul_apply_eq_self (s : GK K) {N : ℕ} {x : Cl K} (h : (s ^ N) x = x) (M : ℕ) :
    (s ^ (N * M)) x = x := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, h, ih]

theorem pow_apply_constant_eq_frobenius_pow {p : ℕ} (s : GK K) (d : ℕ) {x : Cl K}
    (hd : ∀ y ∈ kSet (K := K) p, s y = y ^ (p ^ d)) (hx : x ∈ kSet (K := K) p) (m : ℕ) :
    (s ^ m) x = x ^ (p ^ (d * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hd x hx, map_pow, ih, ← pow_mul, ← pow_add, Nat.mul_succ]

theorem exists_pow_apply_eq_of_mem_kSet {p : ℕ} (s : GK K) (d : ℕ)
    (hd : ∀ y ∈ kSet (K := K) p, s y = y ^ (p ^ d)) {x : Cl K} (hx : x ∈ kSet (K := K) p) :
    ∃ N, 1 ≤ N ∧ (s ^ N) x = x := by
  obtain ⟨n, hn, h⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [pow_apply_constant_eq_frobenius_pow s d hd ⟨n, hn, h⟩, mul_comm, pow_mul]
  clear hd
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_mul, ih, h]

def FiniteOrbitSubfield (s : GK K) : Subfield (Cl K) where
  carrier := {x | ∃ N, 1 ≤ N ∧ (s ^ N) x = x}
  zero_mem' := ⟨1, le_rfl, map_zero _⟩
  one_mem' := ⟨1, le_rfl, map_one _⟩
  add_mem' := by
    rintro x y ⟨N, hN, hx⟩ ⟨M, hM, hy⟩
    refine ⟨N * M, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [map_add, galois_pow_mul_apply_eq_self s hx, Nat.mul_comm N M, galois_pow_mul_apply_eq_self s hy]
  mul_mem' := by
    rintro x y ⟨N, hN, hx⟩ ⟨M, hM, hy⟩
    refine ⟨N * M, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [map_mul, galois_pow_mul_apply_eq_self s hx, Nat.mul_comm N M, galois_pow_mul_apply_eq_self s hy]
  neg_mem' := by
    rintro x ⟨N, hN, hx⟩
    exact ⟨N, hN, by rw [map_neg, hx]⟩
  inv_mem' := by
    rintro x ⟨N, hN, hx⟩
    exact ⟨N, hN, by rw [map_inv₀, hx]⟩

variable {p : ℕ} (E : IntermediateField K (Cl K)) [FiniteDimensional K E]

theorem exists_pow_apply_eq_of_mem_constantExtensionField (s : GK K) (hs : s ∈ E.fixingSubgroup) (d : ℕ)
    (hd : ∀ y ∈ kSet (K := K) p, s y = y ^ (p ^ d)) {x : Cl K} (hx : x ∈ ConstantExtensionByBasis p E) :
    ∃ N, 1 ≤ N ∧ (s ^ N) x = x := by
  have : ConstantExtensionByBasis p E ≤ FiniteOrbitSubfield s := by
    refine Subfield.closure_le.2 ?_
    rintro y ((⟨a, rfl⟩ | hy) | hy)
    · exact ⟨1, le_rfl, by simp⟩
    · have : ClosureConstantField (K := K) p ≤ FiniteOrbitSubfield s :=
        Subfield.closure_le.2 fun z hz => exists_pow_apply_eq_of_mem_kSet s d hd hz
      exact this hy
    · exact ⟨1, le_rfl, by
        rw [pow_one]; exact (IntermediateField.mem_fixingSubgroup_iff E s).1 hs y
          (finiteExtensionBasisImage_sub E hy)⟩
  exact this hx

end G
end PadicSections

end
