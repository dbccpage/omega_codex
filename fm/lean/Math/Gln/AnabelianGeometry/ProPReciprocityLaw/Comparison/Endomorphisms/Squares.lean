import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.BasePointFreeTuples

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
open Matrix Polynomial MumfordTateTateForms MumfordTateTateForms.LG LevelRing.Q

theorem exists_nsmul_sub_pullback_mem {g : ℕ} {R : Subring (Mx g ℤ)} {W : AddSubmonoid (Mx g ℤ)}
    (hE : StandardAlternatingMatrix₂ ℤ g ∈ W) (hW : ∀ B ∈ W, ∀ α ∈ R, αᵀ * B * α ∈ W) {φ : Mx g ℤ} (hφ : φ ∈ R)
    (hφ' : adj φ ∈ R) : ∃ N : ℕ, N • StandardAlternatingMatrix₂ ℤ g - φᵀ * StandardAlternatingMatrix₂ ℤ g * φ ∈ W := by
  obtain ⟨s, hs, eq⟩ : ∃ s ∈ R, φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = StandardAlternatingMatrix₂ ℤ g * s :=
    ⟨_, mul_mem hφ' hφ, by rw [← mul_assoc, uEadj]⟩
  have symm : SemiconjBy (StandardAlternatingMatrix₂ ℤ g) s sᵀ := by
    have := congrArg transpose eq
    simp only [transpose_mul, transpose_transpose, transpose_standardRiemannForm_eq_neg, neg_mul, mul_neg, neg_inj] at this
    rwa [← mul_assoc, eq] at this
  let V : AddSubmonoid ℤ[X] := W.comap ((AddMonoidHom.mulLeft (StandardAlternatingMatrix₂ ℤ g)).comp (aeval (R := ℤ) s : ℤ[X] →+ _))
  have mem (q) : q ∈ V ↔ StandardAlternatingMatrix₂ ℤ g * aeval s q ∈ W := .rfl
  have square (u) (hu : u ∈ V) (q : ℤ[X]) : u * q ^ 2 ∈ V := by
    have : (aeval s q)ᵀ * StandardAlternatingMatrix₂ ℤ g = StandardAlternatingMatrix₂ ℤ g * aeval s q := by
      simp only [aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm, (symm.pow_right _).eq]
    have h := hW _ ((mem u).1 hu) (aeval s q) <| by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem hs i) _
    rw [← mul_assoc, this] at h
    rw [mem, show u * q ^ 2 = q * u * q by ring]
    simpa only [map_mul, mul_assoc] using h
  have monic : (s.charpoly * X ^ 2 - X).Monic := (s.charpoly_monic.mul (monic_X_pow 2)).sub_of_left <|
    degree_lt_degree (by rw [natDegree_mul_X_pow _ s.charpoly_monic.ne_zero, natDegree_X]; omega)
  obtain ⟨N, hN⟩ := ucone V (by simpa only [one_mul] using square 1 (by rwa [mem, map_one, mul_one]))
    (square X (by rw [mem, aeval_X, ← eq]; exact hW _ hE _ hφ)) monic
  rw [mem, map_add, map_sub, map_mul, aeval_self_charpoly, zero_mul, zero_sub, neg_add_eq_sub, aeval_X,
    map_natCast, mul_sub, ← eq, ← nsmul_eq_mul'] at hN
  exact ⟨N, hN⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
