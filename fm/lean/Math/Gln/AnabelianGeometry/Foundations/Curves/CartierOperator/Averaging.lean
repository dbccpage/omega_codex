import Mathlib

namespace PadicSections
namespace G

theorem sum_pow_primitiveRoot_pow_eq_zero {k : Type} [Field k] {n : ℕ} {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (m : ℕ) (hm : ¬ n ∣ m) : ∑ i ∈ Finset.range n, (ζ ^ m) ^ i = 0 := by
  have h1 : ζ ^ m ≠ 1 := fun h => hm ((hζ.pow_eq_one_iff_dvd m).1 h)
  have h2 : (ζ ^ m) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have h3 := geom_sum_mul (ζ ^ m) n
  rw [h2, sub_self] at h3
  exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h1)

theorem eigenComponent_mem_of_sum_mem {k M : Type} [Field k] [AddCommGroup M] [Module k M] {n : ℕ} {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : k) ≠ 0) (P : M →ₗ[k] M) (H : Submodule k M)
    (hP : ∀ x ∈ H, P x ∈ H) (w : ℕ → M) (hw : ∀ j, P (w j) = ζ ^ j • w j)
    (hs : (∑ j ∈ Finset.range n, w j) ∈ H) : ∀ j₀ < n, w j₀ ∈ H := by
  intro j₀ hj₀
  have hit : ∀ i j, (P ^ i) (w j) = (ζ ^ j) ^ i • w j := by
    intro i j
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.map_smul, hw, smul_smul,
        pow_succ, mul_comm]
  have hPi : ∀ i, ∀ x ∈ H, (P ^ i) x ∈ H := by
    intro i
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hP _ (ih x hx)
  have hmem : (∑ i ∈ Finset.range n, ζ ^ (i * (n - j₀)) • (P ^ i) (∑ j ∈ Finset.range n, w j))
      ∈ H := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hPi i _ hs)
  have heq : (∑ i ∈ Finset.range n, ζ ^ (i * (n - j₀)) • (P ^ i) (∑ j ∈ Finset.range n, w j))
      = (n : k) • w j₀ := by
    simp_rw [map_sum, hit, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_eq_single j₀]
    · congr 1
      have : ∀ i, ζ ^ (i * (n - j₀)) * (ζ ^ j₀) ^ i = 1 := by
        intro i
        rw [← pow_mul, ← pow_add, mul_comm j₀ i, ← mul_add, Nat.sub_add_cancel hj₀.le,
          mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      simp [this]
    · intro j hj hne
      have : ∀ i, ζ ^ (i * (n - j₀)) * (ζ ^ j) ^ i = (ζ ^ (n - j₀ + j)) ^ i := by
        intro i
        rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm i, ← add_mul]
      simp_rw [this]
      rw [sum_pow_primitiveRoot_pow_eq_zero hζ, zero_smul]
      rintro ⟨c, hc⟩
      have hj : j < n := Finset.mem_range.1 hj
      rcases c with _ | _ | c
      · omega
      · omega
      · have : n * (c + 1 + 1) = n * c + 2 * n := by ring
        omega
    · intro h; exact absurd hj₀ (by simpa using h)
  rw [heq] at hmem
  have := H.smul_mem (n : k)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at this

end G
end PadicSections
