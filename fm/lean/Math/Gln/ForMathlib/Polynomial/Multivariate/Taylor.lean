import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

namespace MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] {P : MvPolynomial σ R} {x : σ → R} {t : ℕ}

noncomputable def taylor (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  .ofAlgHom (aeval fun i ↦ X i + C (x i)) (aeval fun i ↦ X i - C (x i))
    (algHom_ext (by simp)) (algHom_ext (by simp))

@[simp] theorem taylor_X (i) : taylor x (X i) = X i + C (x i) := aeval_X ..

@[simp] theorem taylor_symm_X (i) : (taylor x).symm (X i) = X i - C (x i) := aeval_X ..

@[simp] theorem taylor_C (r) : taylor x (C r) = C r := (taylor x).commutes r

theorem taylor_monomial (m r) :
    taylor x (monomial m r) = C r * m.prod fun i (n : ℕ) ↦ (X i + C (x i)) ^ n :=
  aeval_monomial ..

theorem constantCoeff_taylor : constantCoeff (taylor x P) = eval x P := by
  induction P using induction_on <;> simp_all

theorem taylor_pderiv (i) (P) : taylor x (pderiv i P) = pderiv i (taylor x P) := by
  classical
  induction P using induction_on <;> simp_all [pderiv_X, Pi.single_apply, apply_ite]

theorem mem_ker_eval_pow_iff : P ∈ RingHom.ker (eval x) ^ t ↔ taylor x P ∈ idealOfVars σ R ^ t := by
  have eq : (idealOfVars σ R).comap (taylor x) = RingHom.ker (eval x) := by
    ext P
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ..), mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, ← constantCoeff_taylor, constantCoeff_eq]
  rw [← Ideal.map_comap_of_surjective _ (taylor x).surjective (idealOfVars ..), eq, ← Ideal.map_pow,
    ← Ideal.mem_comap, Ideal.comap_map_of_bijective _ (taylor x).bijective]

theorem map_mem_ker_eval_pow_iff (f : R →+* S) : map f P ∈ RingHom.ker (eval (f ∘ x)) ^ t ↔
    ∀ α, α.degree < t → f ((taylor x P).coeff α) = 0 := by
  have commutes : taylor (f ∘ x) (map f P) = map f (taylor x P) := by
    induction P using induction_on <;> simp_all
  simp only [mem_ker_eval_pow_iff, mem_pow_idealOfVars_iff', commutes, coeff_map]

theorem mem_ker_eval_pow_succ [IsDomain R] [CharZero R] (zero : eval x P = 0)
    (order : ∀ i, pderiv i P ∈ RingHom.ker (eval x) ^ t) : P ∈ RingHom.ker (eval x) ^ (t + 1) := by
  classical
  simp only [mem_ker_eval_pow_iff, mem_pow_idealOfVars_iff'] at order ⊢
  intro α lt
  obtain rfl | ⟨i, ne⟩ := (eq_or_ne α 0).imp_right Finsupp.ne_iff.1
  · exact constantCoeff_taylor.trans zero
  have le : .single i 1 ≤ α := Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero ne)
  obtain ⟨β, rfl⟩ := le_iff_exists_add'.1 le
  simpa [taylor_pderiv, coeff_pderiv, Nat.cast_add_one_ne_zero] using order i β (by simpa using lt)

end MvPolynomial

theorem MvPowerSeries.algebraicIndependent_C_add_X {σ A : Type*} [CommRing A] (y : σ → A) :
    AlgebraicIndependent A fun i ↦ (C (y i) + X i : MvPowerSeries σ A) := by
  have factor : MvPolynomial.aeval (fun i ↦ (C (y i) + X i : MvPowerSeries σ A)) =
      (MvPolynomial.coeToMvPowerSeries.algHom A).comp (MvPolynomial.taylor y).toAlgHom :=
    MvPolynomial.algHom_ext (by simp [add_comm])
  rw [AlgebraicIndependent, factor]
  exact fun P Q eq ↦ (MvPolynomial.taylor y).injective (by simpa using eq)
