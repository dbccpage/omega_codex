import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.KernelCharacters

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin (m + 2) → K} {ε : ℕ+ → Ω}
  {O : Fin (m + 2) → ValuationSubring Ω} {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)} {OI : ValuationSubring Ω}
  {νI : Ω ≃ₐ[RatFunc K] Ω}

omit [CharZero K] in
theorem conj_mem_geometricGroup₂ {g : Ω ≃ₐ[RatFunc K] Ω} (hg : g ∈ Geo K Ω) (γ : Ω ≃ₐ[RatFunc K] Ω) : γ * g * γ⁻¹ ∈ Geo K Ω :=
  fun z hz => by
    have hs : ∀ w, γ⁻¹ w = γ.symm w := fun _ => rfl
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, hg _ (cl_alg γ.symm hz), AlgEquiv.apply_symm_apply]

theorem character_conj_generator_cyclotomic (h : LineCuspData y ε O ν OI νI) (hε0 : ∀ M : ℕ+, ∃ z : Kb K, rsι (K := K) (Ω := Ω) z = ε M) :
    ∀ (M : ℕ+) (l : PuncturedLineQuotientGroup (Ω := Ω) y → ZMod M), IsCharacterModOn (gp y).ker M l → ∀ (e : PuncturedLineQuotientGroup (Ω := Ω) y) (c : Fin (m + 3))
      (a : ℕ), Chi (gp y e) M a → l (e * xx y ν νI c * e⁻¹) = a * l (xx y ν νI c) := by
  intro M l hl e c a hχ
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective e
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  choose r hr using fun c : Fin (m + 2) =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) M.pos
  have hz := h.prim M
  have hR := prod_roots_pow_ne_zero hr (fun c => (l ((ν c : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y)).val)
  have hf := apply_prod_roots_pow_eq hr (fun c => (l ((ν c : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y)).val)
  set R := ∏ c, r c ^ (l ((ν c : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y)).val with hRdef
  set ν' := nv ν νI c with hν'def
  have hν' : ν' ∈ Geo K Ω := nv_mem_geo h c
  have hg : γ * ν' * γ⁻¹ ∈ Geo K Ω := conj_mem_geometricGroup₂ hν' γ
  have e1 : (γ : PuncturedLineQuotientGroup (Ω := Ω) y) * xx y ν νI c * (γ : PuncturedLineQuotientGroup (Ω := Ω) y)⁻¹ =
      ((γ * ν' * γ⁻¹ : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]; rfl
  rw [e1]
  have hkg := kernel_character_eq_kummerCharacter h hr hl _ hg
  have hkν := kernel_character_eq_kummerCharacter h hr hl _ hν'
  have hγε : γ (ε M) = ε M ^ a := by
    obtain ⟨z, hz'⟩ := hε0 M
    have hzM : z ^ (M : ℕ) = 1 := (rsι (K := K) (Ω := Ω)).injective (by rw [map_pow, hz', hz.pow_eq_one, map_one])
    have h2 : rs γ z = z ^ a := hχ z hzM
    rw [← hz', ← constantsRestriction_spec, h2, map_pow]
  have hξ : γ⁻¹ R = (γ⁻¹ R / R) * R := (div_mul_cancel₀ _ hR).symm
  have hξM : (γ⁻¹ R / R) ^ (M : ℕ) = 1 := by rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero _ hR)]
  have hξa : IsAlgebraic K (γ⁻¹ R / R) := isAlgebraic_of_pow_eq_one₂ M.pos hξM
  have hgR : (γ * ν' * γ⁻¹) R = ε M ^ (a * (l (ν' : PuncturedLineQuotientGroup (Ω := Ω) y)).val) * R := by
    calc (γ * ν' * γ⁻¹) R = γ (ν' ((γ⁻¹ R / R) * R)) := by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hξ]
      _ = γ ((γ⁻¹ R / R) * (ε M ^ (l (ν' : PuncturedLineQuotientGroup (Ω := Ω) y)).val * R)) := by rw [map_mul, hν' _ hξa, hkν]
      _ = γ (ε M) ^ (l (ν' : PuncturedLineQuotientGroup (Ω := Ω) y)).val * γ ((γ⁻¹ R / R) * R) := by
          rw [map_mul, map_mul, map_mul, map_pow]; ring
      _ = ε M ^ (a * (l (ν' : PuncturedLineQuotientGroup (Ω := Ω) y)).val) * R := by
          rw [hγε, ← hξ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, ← pow_mul]
  have e2 := kummerCharacterOfRoot_eq_of_apply_eq hz hR hf hgR
  rw [kummerCharacterOfRoot_eq_of_apply_eq hz hR hf hkg, ZMod.natCast_zmod_val] at e2
  rw [e2, Nat.cast_mul, ZMod.natCast_zmod_val]
  rfl

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
