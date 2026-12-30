import Mathlib

namespace PadicSections
namespace G

theorem mem_colon_span_singleton_iff {R : Type*} [CommRing R] (I : Ideal R) (d x : R) :
    x ∈ I.colon (Ideal.span {d}) ↔ x * d ∈ I := by
  rw [Submodule.mem_colon]
  constructor
  · intro h
    simpa [smul_eq_mul] using h d (Ideal.subset_span (Set.mem_singleton d))
  · intro h s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    rw [smul_eq_mul, mul_comm c d, ← mul_assoc]
    exact I.mul_mem_right c h

theorem mem_iSup_colon_span_pow_iff {R : Type*} [CommRing R] (I : Ideal R) (d x : R) :
    x ∈ (⨆ N : ℕ, I.colon (Ideal.span {d ^ N})) ↔ ∃ N : ℕ, x * d ^ N ∈ I := by
  have hdir : Directed (· ≤ ·) (fun N : ℕ => I.colon (Ideal.span {d ^ N})) := by
    apply Monotone.directed_le
    intro m n hmn y hy
    rw [mem_colon_span_singleton_iff] at hy ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [pow_add, ← mul_assoc]
    exact I.mul_mem_right _ hy
  rw [Submodule.mem_iSup_of_directed _ hdir]
  simp only [mem_colon_span_singleton_iff]

theorem sat_le_pow {R : Type*} [CommRing R] (I : Ideal R) (de H : R)
    (hH : H ∣ de)
    (hle : (⨆ N : ℕ, I.colon (Ideal.span {de ^ N})) ≤ Ideal.span {H}) (m : ℕ) :
    (⨆ N : ℕ, I.colon (Ideal.span {de ^ N})) ≤ Ideal.span {H} ^ m := by
  obtain ⟨e, he⟩ := hH
  induction m with
  | zero => simp
  | succ m ih =>
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp (hle hx)
    obtain ⟨N, hN⟩ := (mem_iSup_colon_span_pow_iff I de _).mp hx
    have hy : y ∈ (⨆ N : ℕ, I.colon (Ideal.span {de ^ N})) := by
      rw [mem_iSup_colon_span_pow_iff]
      refine ⟨N + 1, ?_⟩
      have : y * de ^ (N + 1) = e * (y * H * de ^ N) := by
        rw [pow_succ, he]; ring
      rw [this]
      exact I.mul_mem_left e hN
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih hy) (Ideal.mem_span_singleton_self H)

end G
end PadicSections
