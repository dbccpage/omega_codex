import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.KummerCharacters

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000


theorem generators_prod_one_canonical : Nu_Cut := by
  intro K _ _ Ω _ _ _ _ _ m y δ hy h
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  cases m with
  | zero =>
    obtain ⟨ζ, hζ⟩ := exists_primitiveRootSystem (K := K) (Ω := Ω)
    obtain ⟨O, ν, hO, hI, -, hr⟩ := exists_canonical_inertia_generator_at_infinity (K := K) hζ.1 hζ.2
    refine ⟨ζ, fun _ => ⟨ν, hI.1⟩, hζ, ⟨fun c => c.elim0, ⟨O, hO, hI⟩, fun V hV => ?_⟩, fun c => c.elim0,
      O, hO.1, hO.2, hI, hr⟩
    obtain ⟨h1, h2⟩ := h.2.2 V hV
    have h3 : V = ⊤ := by
      rw [← h2, eq_comm, sup_eq_right, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      simpa using h1
    rw [h3]
    exact ⟨Subgroup.mem_top _, sup_top_eq _⟩
  | succ m =>
    have ht : (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ ≠ 0 := inv_ne_zero (algebraMap_ratFunc_X_ne_zero (K := K))
    choose s hs using fun M : ℕ+ => IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ M.pos
    have hs0 : ∀ M : ℕ+, s M ≠ 0 := fun M e => by
      have h1 := hs M
      rw [e, zero_pow M.ne_zero] at h1
      exact ht h1.symm
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ+ → Ω, ∀ M : ℕ+, (δ (Fin.last (m + 1)) : Ω ≃ₐ[RatFunc K] Ω) (s M) = ζ M * s M :=
      ⟨fun M => (δ (Fin.last (m + 1)) : Ω ≃ₐ[RatFunc K] Ω) (s M) / s M, fun M => (div_mul_cancel₀ _ (hs0 M)).symm⟩
    have h0 : ∀ M : ℕ+, ζ M ≠ 0 := fun M e => by
      have h1 := hζ M
      rw [e, zero_mul, _root_.map_eq_zero] at h1
      exact hs0 M h1
    have hI : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ →
        (δ (Fin.last (m + 1)) : Ω ≃ₐ[RatFunc K] Ω) r = ζ M * r := fun M r hr =>
      map_eq_mul_of_pow_eq_pow (δ _).2 M.pos (hs0 M) (hr.trans (hs M).symm) (hζ M)
    refine ⟨ζ, δ, ⟨fun M => ⟨?_, ?_⟩, fun M N => ?_⟩, h, fun c => ?_, ?_⟩
    · have h1 := congrArg (· ^ (M : ℕ)) (hζ M)
      simp only [← map_pow, mul_pow, hs M, map_inv₀, AlgEquiv.commutes] at h1
      exact (mul_right_cancel₀ ht (h1.symm.trans (one_mul _).symm))
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
        (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y 0)) M.pos
      exact (generator_acts_on_root_by_primitiveRoot hy h 0 M.pos (h0 M) (hI M) hr).2
    · have h1 := hI M (s (M * N) ^ (N : ℕ)) (by rw [← pow_mul, mul_comm, ← PNat.mul_coe, hs])
      rw [map_pow, hζ, mul_pow] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ (hs0 _)) h1
    · obtain ⟨O, hO, hI'⟩ := h.1 c
      exact ⟨O, hO, hI', fun M r hr => (generator_acts_on_root_by_primitiveRoot hy h c M.pos (h0 M) (hI M) hr).1⟩
    · obtain ⟨O, hO, hI'⟩ := h.2.1
      exact ⟨O, hO.1, hO.2, hI', hI⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
