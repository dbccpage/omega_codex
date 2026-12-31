import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.PlacePullback

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

omit [CharZero k] in
theorem can_closureRestrictHom (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (ε : ℕ+ → Kb k) {q : k} {y : K}
    (hq : algebraMap k K q = (y - u) * v) {ν' : Ω' ≃ₐ[RatFunc K] Ω'}
    (h : Can K (fun M : ℕ+ => ι' (ε M)) (algebraMap K Ω' y) ν') :
    Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω q) (closureRestrictHom hι hι' u hv ν') := by
  obtain ⟨O', hO, hI, hr⟩ := h
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω'
  have e : closureEmbedding hι hι' u hv (tt k Ω) - closureEmbedding hι hι' u hv (algebraMap k Ω q) =
      (tt K Ω' - algebraMap K Ω' y) * algebraMap K Ω' v := by
    rw [closureEmbedding_coordinate, closureEmbedding_algebraMap₂, hq, bcS, map_mul, map_sub]; ring
  refine ⟨O'.comap (closureEmbedding hι hι' u hv), at_comap_closureEmbedding hι hι' u hv hO.2.1 (isAlgebraic_algebraMap q) ?_,
    inertia_closureRestrictHom hι hι' u hv hI, fun M r hrM => (closureEmbedding hι hι' u hv).injective ?_⟩
  · rw [e]; exact valuation_mul_lt_one_of_mem₅ ((ValuationSubring.mem_nonunits_iff _).1 hO.2.2) (hO.2.1 v)
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω' v) M.pos
  have hv' : algebraMap K Ω' v ≠ 0 := (_root_.map_ne_zero _).2 hv
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow M.pos.ne'] at hρ
    exact hv' hρ.symm
  have hρa : IsAlgebraic K ρ :=
    ⟨Polynomial.X ^ (M : ℕ) - Polynomial.C v, Polynomial.X_pow_sub_C_ne_zero M.pos v, by simp [hρ]⟩
  have h1 : closureEmbedding hι hι' u hv r ^ (M : ℕ) = (tt K Ω' - algebraMap K Ω' y) * algebraMap K Ω' v := by
    rw [← map_pow, hrM, map_sub]; exact e
  have h2 := hr M (closureEmbedding hι hι' u hv r / ρ) (by rw [div_pow, h1, hρ, mul_div_cancel_right₀ _ hv'])
  rw [map_div₀, hI.1 ρ hρa, ← mul_div_assoc, div_left_inj' hρ0] at h2
  rw [closureEmbedding_closureRestrictHom, map_mul, closureEmbedding_embedding]
  exact h2

end
end AbsoluteGrothendieck.GenusZeroProLGluing
