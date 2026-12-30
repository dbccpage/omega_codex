import Gln.AnabelianGeometry.RiemannExistence.FiniteEtale.Statement

namespace NonPolarizableAndCovers

theorem brInt_proof : FiniteEtaleDef1 := by
  unfold FiniteEtaleDef1
  intro n h hh e he Y _ p f
  have hev : ∀ (φ : Pts (Localization.Away h)) (a : MvPolynomial (Fin n) ℂ),
      φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) a) =
        MvPolynomial.eval (e φ : Fin n → ℂ) a := by
    intro φ a
    have key : (φ.hom).comp
        (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ) (Localization.Away h)) =
        MvPolynomial.aeval (fun i => (e φ : Fin n → ℂ) i) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [he]
    exact (AlgHom.congr_fun key a).trans rfl
  have hne : ∀ φ : Pts (Localization.Away h), MvPolynomial.eval (e φ : Fin n → ℂ) h ≠ 0 :=
    fun φ => (e φ).2
  have hE : ∀ (Q : Polynomial (Localization.Away h)) (y : Y),
      (Polynomial.eval₂ (pull p) f Q) y =
        Polynomial.eval₂ ((p y).hom : Localization.Away h →+* ℂ) (f y) Q := by
    intro Q y
    rw [show (Polynomial.eval₂ (pull p) f Q) y =
      (ContinuousMap.evalAlgHom ℂ ℂ y : C(Y, ℂ) →+* ℂ) (Polynomial.eval₂ (pull p) f Q) from rfl,
      Polynomial.hom_eval₂]
    congr 1
  change (pull p).IsIntegralElem f ↔ _
  simp only [IntegralContinuousFunctions, IntegralOverLocalizationAway, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hPm, hP⟩
    refine ⟨f.continuous, ?_⟩
    obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (Submonoid.powers h) (fun i : Fin P.natDegree => P.coeff i)
    obtain ⟨N, rfl⟩ := hb
    choose a ha using fun i => RingHom.mem_rangeS.1 (hbint i)
    refine ⟨P.natDegree, N, a, fun y => ?_⟩
    have hy := hE P y
    rw [hP, hPm.as_sum] at hy
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Finset.sum_range] at hy
    have hcoef : ∀ i : Fin P.natDegree,
        MvPolynomial.eval (e (p y) : Fin n → ℂ) (a i) / MvPolynomial.eval (e (p y) : Fin n → ℂ) h ^ N =
          ((p y).hom : Localization.Away h →+* ℂ) (P.coeff i) := by
      intro i
      have := congrArg (p y).hom (ha i)
      rw [Algebra.smul_def, map_mul, hev, hev] at this
      change MvPolynomial.eval _ (a i) = MvPolynomial.eval _ (h ^ N) * _ at this
      rw [map_pow] at this
      rw [div_eq_iff (pow_ne_zero _ (hne _)), this]
      exact mul_comm _ _
    simp only [hcoef]
    exact hy.symm
  · rintro ⟨-, d, N, a, ha⟩
    let s : Submonoid.powers h := ⟨h ^ N, N, rfl⟩
    let c : Fin d → Localization.Away h := fun i => IsLocalization.mk' (Localization.Away h) (a i) s
    refine ⟨Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c), ?_⟩
    ext y
    have hc : ∀ i, ((p y).hom : Localization.Away h →+* ℂ) (c i) =
        MvPolynomial.eval (e (p y) : Fin n → ℂ) (a i) / MvPolynomial.eval (e (p y) : Fin n → ℂ) h ^ N := by
      intro i
      have := congrArg (p y).hom (IsLocalization.mk'_spec (Localization.Away h) (a i) s)
      rw [map_mul, hev, hev] at this
      change _ * MvPolynomial.eval _ (h ^ N) = _ at this
      rw [map_pow] at this
      rw [eq_div_iff (pow_ne_zero _ (hne _))]
      exact this
    rw [hE]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hc]
    exact ha y

end NonPolarizableAndCovers
