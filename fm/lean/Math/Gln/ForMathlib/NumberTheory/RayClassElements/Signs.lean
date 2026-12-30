import Gln.ForMathlib.Complements

open scoped NumberField IntermediateField

namespace Science.RayClassElements

variable {K : Type*} [Field K] [NumberField K]

private theorem exists_injective_realEmbedding : ∃ θ : K, Function.Injective fun σ : K →+* ℝ => σ θ := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ K
  refine ⟨θ, fun σ τ h => RingHom.ext fun x => ?_⟩
  have hx : x ∈ ℚ⟮θ⟯ := hθ ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hx ▸ h
  | algebraMap x => simp
  | add x y _ _ h1 h2 => simp [h1, h2]
  | inv x _ h1 => simp [h1]
  | mul x y _ _ h1 h2 => simp [h1, h2]

private theorem exists_neg_pos (σ : K →+* ℝ) : ∃ x : K, σ x < 0 ∧ ∀ τ : K →+* ℝ, τ ≠ σ → 0 < τ x := by
  obtain ⟨θ, hθ⟩ := exists_injective_realEmbedding (K := K)
  have hT : ((fun τ : K →+* ℝ => τ θ) '' {σ}ᶜ)ᶜ ∈ nhds (σ θ) :=
    ((Set.toFinite _).image _).isClosed.compl_mem_nhds fun ⟨τ, h1, h2⟩ => h1 (hθ h2)
  obtain ⟨c, d, ⟨h1, h2⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 hT
  obtain ⟨l, l1, l2⟩ := exists_rat_btwn h1
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn h2
  refine ⟨(θ - l) * (θ - r), ?_, fun τ hτ => ?_⟩ <;> simp only [map_mul, map_sub, map_ratCast]
  · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rcases lt_or_ge c (τ θ) with h3 | h3
    · have : d ≤ τ θ := not_lt.1 fun h4 => h ⟨h3, h4⟩ ⟨τ, hτ, rfl⟩
      exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private theorem exists_neg_iff_mem (S : Finset (K →+* ℝ)) :
    ∃ x : K, x ≠ 0 ∧ ∀ σ : K →+* ℝ, σ x < 0 ↔ σ ∈ S := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert σ S hσ ih =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨y, h1, h2⟩ := exists_neg_pos σ
    refine ⟨y * x, mul_ne_zero (fun e => by simp [e] at h1) hx, fun τ => ?_⟩
    rw [map_mul, Finset.mem_insert]
    rcases eq_or_ne τ σ with rfl | e
    · exact iff_of_true (mul_neg_of_neg_of_pos h1
        ((not_lt.1 (mt (h τ).1 hσ)).lt_of_ne' ((map_ne_zero τ).2 hx))) (.inl rfl)
    · rw [or_iff_right e, ← h, ← not_le, ← not_le, mul_nonneg_iff_of_pos_left (h2 τ e)]

theorem exists_integer_neg_iff_mem (S : Set (K →+* ℝ)) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ ∀ σ : K →+* ℝ, σ x < 0 ↔ σ ∈ S := by
  obtain ⟨x, hx, h⟩ := exists_neg_iff_mem S.toFinite.toFinset
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  refine ⟨a * b, mul_ne_zero (fun e => by simp [e] at hx) (nonZeroDivisors.ne_zero hb), fun σ => ?_⟩
  rw [← S.toFinite.mem_toFinset, ← h, map_div₀, div_neg_iff, ← mul_neg_iff, ← map_mul, ← map_mul]

end Science.RayClassElements
