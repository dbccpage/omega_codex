import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.UnramifiedAlmostEverywhere

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open IntermediateField NumberField Module

theorem finrank_normalClosure_le_pow_self {F A : Type} [Field F] [Field A] [Algebra F A] (M : IntermediateField F A) [FiniteDimensional F M]
    {d : ℕ} (hd : finrank F M ≤ d) : finrank F (normalClosure F M A) ≤ d ^ d := by
  classical
  have d0 : 0 < d := lt_of_lt_of_le finrank_pos hd
  have h1 : ∀ s : Finset (M →ₐ[F] A), finrank F (s.sup AlgHom.fieldRange : IntermediateField F A) ≤ d ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, IntermediateField.finrank_bot]; simp
    | insert f s hf ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
      exact le_of_eq_of_le (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm hd
  have : Fintype (M →ₐ[F] A) := Fintype.ofFinite _
  have h2 := h1 Finset.univ
  rw [Finset.sup_univ_eq_iSup, ← normalClosure_def] at h2
  refine h2.trans (Nat.pow_le_pow_right d0 (le_trans ?_ hd))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact card_algHom_le_finrank F M A

theorem apply_eq_self_on_normalClosure_of_conj {F A : Type} [Field F] [Field A] [Algebra F A] [Normal F A] (M : IntermediateField F A)
    (σ : A ≃ₐ[F] A) (h : ∀ τ : A ≃ₐ[F] A, ∀ z ∈ M, (τ⁻¹ * σ * τ) z = z) :
    ∀ z ∈ normalClosure F M A, σ z = z := by
  have h1 : normalClosure F M A ≤ fixedField (Subgroup.zpowers σ) := by
    refine normalClosure_le_iff.2 fun f => ?_
    rw [le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    let τ : A ≃ₐ[F] A := AlgEquiv.ofBijective (f.liftNormal A) (Algebra.IsAlgebraic.algHom_bijective _)
    have e : τ x = f x := f.liftNormal_commutes A x
    have h2 := congrArg τ (h τ x x.2)
    rw [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, AlgEquiv.mul_apply, e] at h2
    exact h2
  exact fun z hz => (mem_fixedField_iff _ z).1 (h1 hz) σ (Subgroup.mem_zpowers σ)

theorem finite_intermediateField_le {F A : Type} [Field F] [CharZero F] [Field A] [Algebra F A] (N : IntermediateField F A)
    [FiniteDimensional F N] : {M : IntermediateField F A | M ≤ N}.Finite := by
  have : Finite (IntermediateField F N) :=
    Field.finite_intermediateField_of_exists_primitive_element F N (Field.exists_primitive_element F N)
  refine (Set.finite_range (fun E : IntermediateField F N => lift E)).subset fun M hM => ⟨restrict hM, ?_⟩
  exact lift_restrict hM

theorem exists_prime_natCast_mem_of_ne_bot {L : Type} [Field L] [NumberField L] (Q : Ideal (𝓞 L)) (hQ : Q.IsPrime) (h0 : Q ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ Q := by
  have h : ∀ n : ℕ, n ≠ 0 → (n : 𝓞 L) ∈ Q → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ Q := by
    intro n
    induction n using induction_on_primes with
    | zero => exact fun h => absurd rfl h
    | one => exact fun _ h => absurd ((Ideal.eq_top_iff_one Q).2 (by simpa using h)) hQ.ne_top
    | prime_mul p a hp ih =>
      intro h1 h2
      rw [Nat.cast_mul] at h2
      exact (hQ.mem_or_mem h2).elim (fun h => ⟨p, hp, h⟩) (ih (right_ne_zero_of_mul h1))
  exact h _ (fun h1 => h0 (Ideal.absNorm_eq_zero_iff.1 h1)) (Ideal.absNorm_mem Q)

end AbsoluteGrothendieck.FrobeniusInertiaGalois
