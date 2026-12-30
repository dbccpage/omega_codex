import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.AnalyticZeros

open Filter Topology Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K
section
variable {R : Type} [CommRing R] [IsDomain R]

theorem exists_monic_prime_generator [IsIntegrallyClosed R] (I : Ideal R[X]) [I.IsPrime] {M : R[X]} (hM : M.Monic) (hI : M ∈ I)
    (h0 : ∀ r, C r ∈ I → r = 0) : ∃ A : R[X], A.Monic ∧ Prime A ∧ ∀ B, B ∈ I ↔ A ∣ B := by
  have e : ∀ B : R[X], aeval (Ideal.Quotient.mk I X) B = Ideal.Quotient.mk I B := fun B => by
    have := aeval_algHom_apply (Ideal.Quotient.mkₐ R I) X B
    simpa using this
  haveI : FaithfulSMul R (R[X] ⧸ I) := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((injective_iff_map_eq_zero _).2 fun r hr => h0 r (Ideal.Quotient.eq_zero_iff_mem.1 hr))
  have i : IsIntegral R (Ideal.Quotient.mk I X) :=
    ⟨M, hM, (e M).trans (Ideal.Quotient.eq_zero_iff_mem.2 hI)⟩
  refine ⟨_, minpoly.monic i, minpoly.prime_of_isIntegrallyClosed i, fun B => ?_⟩
  rw [← minpoly.isIntegrallyClosed_dvd_iff i, e, Ideal.Quotient.eq_zero_iff_mem]

theorem bez {A B : R[X]} (hA : Prime A) (h : ¬A ∣ B) : ∃ r ≠ 0, ∃ u v, u * A + v * B = C r := by
  haveI := AdjoinRoot.isDomain_of_prime hA
  have a : IsAlgebraic R (AdjoinRoot.root A) := ⟨A, hA.ne_zero, by simp⟩
  have b : IsAlgebraic R (AdjoinRoot.mk A B) := by
    clear h
    induction B using Polynomial.induction_on' with
    | add p q a b => rw [map_add]; exact a.add b
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact (isAlgebraic_algebraMap c).mul (a.pow k)
  obtain ⟨r, hr, s, hs⟩ := b.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (mt AdjoinRoot.mk_eq_zero.1 h))
  obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective s
  obtain ⟨u, hu⟩ : A ∣ C r - B * v := AdjoinRoot.mk_eq_mk.1 (by rw [map_mul, ← hs]; rfl)
  exact ⟨r, hr, u, v, by linear_combination -hu⟩
end

variable {n : ℕ} {K : Type} [Field K]

def auxiliaryTransform (v : Fin n → K) : (MvPolynomial (Fin n) K)[X] →+* (MvPolynomial (Fin n) K)[X] :=
  eval₂RingHom (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X) X

theorem translate_comp_translate₂ (v : Fin n → K) : (auxiliaryTransform v).comp (auxiliaryTransform (-v)) = RingHom.id _ := by
  refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_) ?_ <;> simp [auxiliaryTransform]

def polynomialTranslationEquiv (v : Fin n → K) : (MvPolynomial (Fin n) K)[X] ≃+* (MvPolynomial (Fin n) K)[X] :=
  RingEquiv.ofRingHom (auxiliaryTransform v) (auxiliaryTransform (-v)) (translate_comp_translate₂ v) (by simpa using translate_comp_translate₂ (-v))

variable [Algebra K ℂ]

theorem eval_polynomialTranslationEquiv_C (v : Fin n → K) (x : Fin n → ℂ) (t : ℂ) (P : MvPolynomial (Fin n) K) :
    eval₂RingHom (MvPolynomial.aeval x).toRingHom t (polynomialTranslationEquiv v (C P))
      = MvPolynomial.aeval (x + t • fun i => algebraMap K ℂ (v i)) P := by
  have : (eval₂RingHom (MvPolynomial.aeval x).toRingHom t).comp ((auxiliaryTransform v).comp C)
      = (MvPolynomial.aeval (R := K) (x + t • fun i => algebraMap K ℂ (v i))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [auxiliaryTransform]) fun i => by simp [auxiliaryTransform, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
  exact RingHom.congr_fun this P

theorem loc [Infinite K] {π P : MvPolynomial (Fin n) K} {x₀ : Fin n → ℂ} (hπ : Prime π) (h0 : MvPolynomial.aeval x₀ π = 0)
    (h : ∀ᶠ x in 𝓝 x₀, MvPolynomial.aeval x π = 0 → MvPolynomial.aeval x P = 0) : π ∣ P := by
  by_contra k
  obtain ⟨v, hv⟩ : ∃ v : Fin n → K, MvPolynomial.aeval (x₀ + fun i => algebraMap K ℂ (v i)) π ≠ 0 := by
    by_contra e
    refine hπ.ne_zero (MvPolynomial.map_injective _ (algebraMap K ℂ).injective (MvPolynomial.funext_set
      (fun i => Set.range fun a => x₀ i + algebraMap K ℂ a) (fun i => Set.infinite_range_of_injective
        fun a b hab => (algebraMap K ℂ).injective (add_left_cancel hab)) fun x hx => ?_))
    choose v hv using fun i => hx i (Set.mem_univ i)
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_zero, map_zero]
    exact by_contra fun k => e ⟨v, by rwa [show (x₀ + fun i => algebraMap K ℂ (v i)) = x from funext hv]⟩
  obtain ⟨r, hr, a, b, e⟩ := bez (A := polynomialTranslationEquiv v (C π)) (B := polynomialTranslationEquiv v (C P))
    ((MulEquiv.prime_iff _).2 (prime_C_iff.2 hπ)) fun d => k (by
      simpa using (C_dvd_iff_dvd_coeff _ _).1 ((map_dvd_iff _).1 d) 0)
  refine hr (poly_zero (x₀ := x₀) ?_)
  filter_upwards [root_near (F := fun x => MvPolynomial.aeval x π)
    (fun x => (analyticOnNhd_mvPolynomial_aeval (T := Set.univ) analyticOnNhd_id π x trivial).differentiableAt) h0 hv h]
  rintro x ⟨t, h1, h2⟩
  have := congrArg (eval₂RingHom (MvPolynomial.aeval x).toRingHom t) e
  rw [map_add, map_mul, map_mul, eval_polynomialTranslationEquiv_C, eval_polynomialTranslationEquiv_C, h2, h1 h2] at this
  simpa using this.symm

end MumfordTateTateForms.LG.LevelRing.K
