import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Size

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Polynomial ProP.Bound ProP.Bound.Approximate

variable {σ R S : Type} [Fintype σ] [CommRing R] [CommRing S] {D : ℕ}

variable (σ D) in
theorem exists_kronecker : ∃ κ : MvPolynomial σ ℤ →ₐ[ℤ] ℤ[X], ∀ P, P.totalDegree ≤ D →
    (κ P).natDegree ≤ (D + 1) ^ Fintype.card σ ∧ (∀ μ ∈ P.support, ∃ n, (κ P).coeff n = P.coeff μ) ∧
      ∀ n ∈ (κ P).support, ∃ μ, (κ P).coeff n = P.coeff μ := by
  let e := Fintype.equivFin σ
  let κ : MvPolynomial σ ℤ →ₐ[ℤ] ℤ[X] := MvPolynomial.aeval fun i => X ^ (D + 1) ^ (e i : ℕ)
  refine ⟨κ, fun P hP => ?_⟩
  let W (μ : P.support) := finFunctionFinEquiv (m := D + 1) fun i => ⟨μ.1 (e.symm i), Nat.lt_succ_of_le
    ((MvPolynomial.monomial_le_degreeOf _ μ.2).trans ((P.degreeOf_le_totalDegree _).trans hP))⟩
  have inj : W.Injective := fun μ ν h => by
    ext i
    simpa using congrFun (finFunctionFinEquiv.injective h) (e i)
  have sum : κ P = ∑ μ, monomial (W μ) (P.coeff μ) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [finFunctionFinEquiv_apply, ← e.sum_comp, ← C_mul_X_pow_eq_monomial]
    simp [← pow_mul', Finset.prod_pow_eq_pow_sum]
  have val (μ) : (κ P).coeff (W μ) = P.coeff μ := by
    classical
    simp [sum, coeff_monomial, Fin.val_inj, inj.eq_iff]
  refine ⟨sum ▸ natDegree_sum_le_of_forall_le _ _ fun μ _ => (natDegree_monomial_le _).trans (W μ).2.le,
    fun μ h => ⟨_, val ⟨μ, h⟩⟩, fun n hn => ?_⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, W μ = n := by
    contrapose! hn
    simp [sum, coeff_monomial, hn]
  exact ⟨μ, val μ⟩

theorem sizeLE_of_dvd {P Q : MvPolynomial σ ℤ} (h : Q ∣ P) (h0 : P ≠ 0) (hP : SizeLE D P) :
    SizeLE (2 * (D + 1) ^ Fintype.card σ + D) Q := by
  have hQ := (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h h0).trans hP.1
  refine ⟨hQ.trans (by omega), fun μ => ?_⟩
  by_cases hμ : Q.coeff μ = 0
  · simp [hμ]
  obtain ⟨κ, hκ⟩ := exists_kronecker σ D
  obtain ⟨⟨dP, aP, bP⟩, dQ, aQ, -⟩ := And.intro (hκ P hP.1) (hκ Q hQ)
  generalize (D + 1) ^ Fintype.card σ = N at *
  obtain ⟨⟨n, hn⟩, T, e⟩ := And.intro (aQ μ (by simpa)) (map_dvd κ h)
  have hT : T ≠ 0 := by
    obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.2 h0
    obtain ⟨k, hk⟩ := aP ν hν
    rintro rfl
    simp [← hk, e] at hν
  have hM : ((κ P).map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ N * 2 ^ D := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ D) fun k hk => ?_).trans ?_)
    · obtain ⟨ν, hν⟩ := bP k (support_map_subset _ _ hk)
      simp only [coeff_map, hν, eq_intCast, Complex.norm_intCast]
      exact_mod_cast hP.2 ν
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast (card_supp_le_succ_natDegree _).trans ((natDegree_map_le.trans dP).trans_lt Nat.lt_two_pow_self)
  have := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n ((κ Q).map (Int.castRingHom ℂ)) _
    (one_le_mahlerMeasure_of_ne_zero hT)
  grw [← Polynomial.map_mul, ← e, hM, Nat.choose_le_two_pow,
    Nat.pow_le_pow_right two_pos (natDegree_map_le.trans dQ)] at this
  rw [coeff_map, hn, eq_intCast, Complex.norm_intCast] at this
  rw [two_mul, pow_add, pow_add, mul_assoc]
  exact_mod_cast this

def resultantDeriv (Q : R[X]) : R := Q.resultant Q.derivative Q.natDegree (Q.natDegree - 1)

theorem resultantDeriv_map {Q : R[X]} {φ : R →+* S} (h : φ Q.leadingCoeff ≠ 0) :
    resultantDeriv (Q.map φ) = φ (resultantDeriv Q) := by
  rw [resultantDeriv, natDegree_map_of_leadingCoeff_ne_zero _ h, derivative_map, resultant_map_map, resultantDeriv]

theorem separable_map_iff {K : Type} [Field K] [CharZero K] {Q : R[X]} {φ : R →+* K} (h : φ Q.leadingCoeff ≠ 0) :
    (Q.map φ).Separable ↔ φ (resultantDeriv Q) ≠ 0 := by
  have h0 : Q.map φ ≠ 0 := by rwa [← leadingCoeff_ne_zero, leadingCoeff_map_of_leadingCoeff_ne_zero _ h]
  rw [← resultantDeriv_map h, resultantDeriv, ← natDegree_derivative, Ne, resultant_eq_zero_iff]
  simp [h0, Separable]

theorem resultantDeriv_ne_zero [IsDomain R] [CharZero R] [UniqueFactorizationMonoid R] {Q : R[X]}
    (h : Squarefree Q) : resultantDeriv Q ≠ 0 := by
  let K := FractionRing R
  let _ := Polynomial.algebra R K
  have := Polynomial.isLocalization (nonZeroDivisors R) K
  have e := IsLocalization.map_radical ((nonZeroDivisors R).map C) K[X] (Ideal.span {Q})
  rw [(isRadical_iff_span_singleton.1 h.isRadical).radical, Ideal.map_span, Set.image_singleton] at e
  exact ne_zero_of_map ((separable_map_iff (φ := algebraMap R K) (by simpa using h.ne_zero)).1
    (PerfectField.separable_iff_squarefree.2 ((isRadical_iff_span_singleton.2 e.ge).squarefree
      ((Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).2 h.ne_zero))))

theorem sizeLE_resultantDeriv {Q : (MvPolynomial σ ℤ)[X]} (hd : Q.natDegree ≤ D) (h : ∀ i, SizeLE D (Q.coeff i)) :
    SizeLE (4 * (Fintype.card σ + 2) * D ^ 2) (resultantDeriv Q) := by
  refine sizeLE_mono (sizeLE_resultant (a := D + D) (fun i => sizeLE_mono (h i) (by omega)) (fun i => ?_) _ _) ?_
  · rw [coeff_derivative]
    rcases le_or_gt i D with hi | hi
    · simpa [mul_comm] using sizeLE_sum (S := .range (i + 1)) (b := D) (fun _ _ => h (i + 1))
        (by simpa using hi.trans_lt Nat.lt_two_pow_self)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact sizeLE_zero
  grw [Nat.sub_le, hd]
  exact le_of_eq (by ring)

variable (σ) in
theorem exists_squarefree : ∃ f : ℕ[X], ∀ (D : ℕ) (P : MvPolynomial (Option σ) ℤ), P ≠ 0 → SizeLE D P →
    ∃ Q : (MvPolynomial σ ℤ)[X], Q.natDegree ≤ D ∧ (∀ i, SizeLE (f.eval D) (Q.coeff i)) ∧
      SizeLE (f.eval D) (resultantDeriv Q) ∧ Q.leadingCoeff * resultantDeriv Q ≠ 0 ∧ ∀ (u : σ → ℂ) z,
      Q.eval₂ (MvPolynomial.aeval u).toRingHom z = 0 ↔ MvPolynomial.aeval (fun o : Option σ => o.elim z u) P = 0 := by
  let f : ℕ[X] := 2 * (X + 1) ^ Fintype.card (Option σ) + X
  refine ⟨f + C (4 * (Fintype.card σ + 2)) * f ^ 2, fun D P h0 hP => ?_⟩
  let e := MvPolynomial.optionEquivLeft ℤ σ
  obtain ⟨Q, n, sq, h, k⟩ := exists_squarefree_dvd_pow_of_ne_zero (x := e P) (by simpa)
  obtain ⟨Q, rfl⟩ := e.surjective Q
  simp only [← map_pow, map_dvd_iff] at h k
  have size : SizeLE (f.eval D) Q := by simpa [f] using sizeLE_of_dvd h h0 hP
  have deg : (e Q).natDegree ≤ Q.totalDegree :=
    (MvPolynomial.natDegree_optionEquivLeft ..).trans_le (Q.degreeOf_le_totalDegree _)
  refine ⟨e Q, deg.trans ((MvPolynomial.totalDegree_le_of_dvd_of_isDomain h h0).trans hP.1),
    fun i => sizeLE_mono (sizeLE_coeff size i) (by simp),
    sizeLE_mono (sizeLE_resultantDeriv (deg.trans size.1) (sizeLE_coeff size)) (by simp),
    mul_ne_zero (leadingCoeff_ne_zero.2 sq.ne_zero) (resultantDeriv_ne_zero sq), fun u z => ?_⟩
  have val (Q) : (e Q).eval₂ (MvPolynomial.aeval u).toRingHom z =
      MvPolynomial.aeval (fun o : Option σ => o.elim z u) Q := by
    refine RingHom.congr_fun (f := (eval₂RingHom _ z).comp e.toRingHom) (g := (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_) Q
    rintro (_ | i) <;> simp [e]
  rw [val]
  generalize MvPolynomial.aeval (R := ℤ) (fun o : Option σ => o.elim z u) = φ
  exact ⟨fun e => zero_dvd_iff.1 (e ▸ _root_.map_dvd φ h), fun e =>
    eq_zero_of_pow_eq_zero ((map_pow φ Q n).symm.trans (zero_dvd_iff.1 (e ▸ _root_.map_dvd φ k)))⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
