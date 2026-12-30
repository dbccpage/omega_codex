import Gln.ForMathlib.Elimination.Arithmetic.Height

open Polynomial Set

namespace Size

variable {σ : GrowthScale} {s g : ℕ}

theorem finite_smallRoots {R : Type*} [CommRing R] [IsDomain R] {V : Set R} (hV : V.Finite) :
    (smallRoots g V).Finite := (ncard_smallRoots_le_mul hV).1

variable {𝕜 : Type*} [RCLike 𝕜] {a : 𝕜}

theorem norm_le_of_mem_smallRoots (ha : a ∈ smallRoots g ∅) : ‖a‖ ≤ 2 ^ (g + 1) := by
  obtain ⟨P, ne, root, -, small⟩ := exists_polynomial_of_mem_smallRoots ha
  have mem (i) (coeff_ne : P.coeff i ≠ 0) : ‖P.coeff i‖₊ ∈ Icc 1 (2 ^ g) := by
    obtain ⟨N, pos, le, eq | eq⟩ := exists_natCast_of_mem_smallPolyValues_empty (small i) coeff_ne
    all_goals simpa [eq] using ⟨pos, mod_cast le⟩
  have one_le : 1 ≤ ‖P.leadingCoeff‖₊ := (mem _ (leadingCoeff_ne_zero.2 ne)).1
  have sup_le : (Finset.range P.natDegree).sup (‖P.coeff ·‖₊) ≤ 2 ^ g := Finset.sup_le fun i _ => by
    obtain zero | coeff_ne := eq_or_ne (P.coeff i) 0
    · simp [zero]
    · exact (mem i coeff_ne).2
  have le : ‖a‖₊ ≤ 2 ^ (g + 1) :=
    calc ‖a‖₊ ≤ P.cauchyBound := (root.norm_lt_cauchyBound ne).le
      _ ≤ 2 ^ g + 1 := by grw [cauchyBound, sup_le, ← one_le, div_one]
      _ ≤ 2 ^ (g + 1) := mod_cast Nat.pow_lt_pow_succ one_lt_two
  exact_mod_cast le

theorem inv_le_norm_of_mem_smallRoots (ha : a ∈ smallRoots (σ s) ∅) (ne : a ≠ 0) :
    (2 ^ σ (s + 2))⁻¹ ≤ ‖a‖ := by
  refine inv_le_of_inv_le₀ (norm_pos_iff.2 ne) ?_
  have double : σ s + σ s ≤ σ (s + 1) := GrowthScale.add_le le_rfl le_rfl
  have quadruple : σ (s + 1) + σ (s + 1) ≤ σ (s + 2) := GrowthScale.add_le le_rfl le_rfl
  calc ‖a‖⁻¹ = ‖a⁻¹‖ := (norm_inv a).symm
    _ ≤ 2 ^ (3 * σ s + 1) := norm_le_of_mem_smallRoots (inv_mem_smallRoots_three_mul ha)
    _ ≤ 2 ^ σ (s + 2) := pow_le_pow_right₀ one_le_two (by linarith [σ.two_le s])

end Size
