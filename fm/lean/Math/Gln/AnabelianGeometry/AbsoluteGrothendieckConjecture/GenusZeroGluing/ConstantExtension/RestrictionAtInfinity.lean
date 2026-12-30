import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.PlacePullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkAtInfinityStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem valuation_eq_one_of_pow {L : Type} [Field L] {O : ValuationSubring L} {w : L} {n : ℕ} (hn : 0 < n)
    (h : O.valuation (w ^ n) = 1) : O.valuation w = 1 := by
  rw [map_pow] at h
  rcases lt_trichotomy (O.valuation w) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ zero_le h1 hn.ne'
    rw [h] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := one_lt_pow₀ h1 hn.ne'
    rw [h] at this; exact absurd this (lt_irrefl _)

variable {k : Type} [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

theorem canI_closureRestrictHom (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (ε : ℕ+ → Kb k)
    {ν' : Ω' ≃ₐ[RatFunc K] Ω'} (h : CanI K (fun M : ℕ+ => ι' (ε M)) ν') :
    CanI k (fun M : ℕ+ => ι (ε M)) (closureRestrictHom hι hι' u hv ν') := by
  obtain ⟨O', hK, hX, hI, hr⟩ := h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω'
  have := ge_gal (K := K) (Ω := Ω')
  have hv' : algebraMap K Ω' v ≠ 0 := (_root_.map_ne_zero _).2 hv
  have ht0 : tt K Ω' ≠ 0 := fun h0 => hX (by rw [show algebraMap (RatFunc K) Ω' RatFunc.X = 0 from h0]; exact O'.zero_mem)
  refine ⟨O'.comap (closureEmbedding hι hι' u hv), algebraMap_mem_comap_closureEmbedding hι hι' u hv hK, fun hm => hX ?_, inertia_closureRestrictHom hι hι' u hv hI,
    fun M r hrM => (closureEmbedding hι hι' u hv).injective ?_⟩
  · have hm' : closureEmbedding hι hι' u hv (tt k Ω) ∈ O' := hm
    rw [closureEmbedding_coordinate] at hm'
    have e : tt K Ω' = bcS u v * algebraMap K Ω' v⁻¹ + algebraMap K Ω' u := by
      rw [bcS, mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, mul_one, sub_add_cancel]
    show tt K Ω' ∈ O'
    rw [e]
    exact O'.add_mem _ _ (O'.mul_mem _ _ hm' (hK _)) (hK _)
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (tt K Ω')⁻¹ M.pos
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow M.pos.ne'] at hρ
    exact inv_ne_zero ht0 hρ.symm
  have h1 : closureEmbedding hι hι' u hv r ^ (M : ℕ) = (bcS (Ω' := Ω') u v)⁻¹ := by
    rw [← map_pow, hrM, map_inv₀]; exact congrArg _ (closureEmbedding_coordinate hι hι' u hv)
  have h2 : (closureEmbedding hι hι' u hv r / ρ) ^ (M : ℕ) = (bcS (Ω' := Ω') u v * (tt K Ω')⁻¹)⁻¹ := by
    rw [div_pow, h1, hρ, mul_inv, div_eq_mul_inv]
  have hti : O'.valuation (tt K Ω')⁻¹ < 1 := by
    rw [FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ _ (inv_ne_zero ht0), inv_inv]; exact hX
  have h3 : O'.valuation (bcS (Ω' := Ω') u v * (tt K Ω')⁻¹) = 1 := by
    have e : bcS (Ω' := Ω') u v * (tt K Ω')⁻¹ = (1 - (tt K Ω')⁻¹ * algebraMap K Ω' u) * algebraMap K Ω' v := by
      rw [bcS]; field_simp
    rw [e, Valuation.map_mul, Valuation.map_one_sub_of_lt _ (valuation_mul_lt_one_of_mem₅ hti (hK u)),
      valuation_eq_one_of_isAlgebraic₂ hK (isAlgebraic_algebraMap v) hv', one_mul]
  have hw : O'.valuation (closureEmbedding hι hι' u hv r / ρ) = 1 := valuation_eq_one_of_pow M.pos (by rw [h2, map_inv₀, h3, inv_one])
  have hf : ν' ((closureEmbedding hι hι' u hv r / ρ) ^ (M : ℕ)) = (closureEmbedding hι hι' u hv r / ρ) ^ (M : ℕ) := by
    rw [h2, map_inv₀, map_mul, map_inv₀, aut_fixes_affine_coordinate, AlgEquiv.commutes]
  obtain ⟨hne, -⟩ := ge_inf hK hX
  have h4 : ν' (closureEmbedding hι hι' u hv r / ρ) = closureEmbedding hι hι' u hv r / ρ :=
    AbsoluteGrothendieck.CurveSurfaceGroup.stabiliser_fixes_root_of_unit (V := pl O' hK hne) rfl M.pos hw (δ := kap ν' hI.1) hI.2 hf
  have h5 := hr M ρ hρ
  rw [closureEmbedding_closureRestrictHom, map_mul, closureEmbedding_embedding]
  have e : closureEmbedding hι hι' u hv r = closureEmbedding hι hι' u hv r / ρ * ρ := (div_mul_cancel₀ _ hρ0).symm
  rw [e, map_mul, h4, h5]; ring

end
end AbsoluteGrothendieck.GenusZeroProLGluing
