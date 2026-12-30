import Mathlib

namespace PadicSections
namespace G
namespace AdicSeparatedness

theorem eq_zero_of_mem_span_pow (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (x : O)
    (hx : ∀ c : ℕ, 1 ≤ c → x ∈ Ideal.span {(l : O) ^ c}) : x = 0 := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := ℤ_[l]) (M := O)
    (IsLocalRing.maximalIdeal ℤ_[l]) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : x ∈ (⨅ i : ℕ, (IsLocalRing.maximalIdeal ℤ_[l]) ^ i • ⊤ : Submodule ℤ_[l] O) := by
    rw [Submodule.mem_iInf]
    intro i
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp (hx i hpos)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul]
    refine Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mpr ⟨y, Submodule.mem_top, ?_⟩
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
  rw [hK] at hmem
  simpa using hmem

end AdicSeparatedness
end G
end PadicSections
