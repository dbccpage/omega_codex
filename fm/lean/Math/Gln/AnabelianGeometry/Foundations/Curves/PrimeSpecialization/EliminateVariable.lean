import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_bezout_const_of_prime_not_dvd {R : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    [UniqueFactorizationMonoid R[X]] (h g : R[X]) (hh : Prime h) (hd : h.natDegree ≠ 0)
    (hg : ¬ h ∣ g) : ∃ u v : R[X], ∃ c : R, c ≠ 0 ∧ u * h + v * g = C c := by
  have hprim := hh.irreducible.isPrimitive hd
  let K := FractionRing R
  have hirr : Irreducible (h.map (algebraMap R K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hh.irreducible
  have hndvd : ¬ h.map (algebraMap R K) ∣ g.map (algebraMap R K) := fun hd' =>
    hg ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).2 hd')
  obtain ⟨u, v, huv⟩ := (hirr.coprime_iff_not_dvd).2 hndvd
  obtain ⟨b1, hb1, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b2, hb2, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  refine ⟨C b2 * IsLocalization.integerNormalization (nonZeroDivisors R) u,
    C b1 * IsLocalization.integerNormalization (nonZeroDivisors R) v, b1 * b2,
    mul_ne_zero (nonZeroDivisors.ne_zero hb1) (nonZeroDivisors.ne_zero hb2), ?_⟩
  apply map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hU, hV, Algebra.smul_def,
    Polynomial.algebraMap_apply, map_mul]
  linear_combination (C (algebraMap R K b1) * C (algebraMap R K b2)) * huv

theorem exists_combination_ne_zero_notMem_vars {K σ : Type} [Field K] [DecidableEq σ] (j : σ) (H g : MvPolynomial σ K)
    (hH : Prime H) (hj : j ∈ H.vars) (hg : ¬ H ∣ g) :
    ∃ a b : MvPolynomial σ K, a * H + b * g ≠ 0 ∧ j ∉ (a * H + b * g).vars := by
  classical
  let S := {i : σ // i ≠ j}
  let φ : MvPolynomial σ K ≃+* Polynomial (MvPolynomial S K) :=
    ((MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe j).symm).trans
      (MvPolynomial.optionEquivLeft K S)).toRingEquiv
  have hform : ∀ c : MvPolynomial S K, φ.symm (C c) = MvPolynomial.rename Subtype.val c := by
    intro c
    simp only [φ]
    change MvPolynomial.rename (Equiv.optionSubtypeNe j)
      ((MvPolynomial.optionEquivLeft K S).symm (C c)) = _
    rw [MvPolynomial.optionEquivLeft_symm_apply, Polynomial.aevalTower_C, MvPolynomial.rename_rename]
    rfl
  have hfree : ∀ c : MvPolynomial S K, j ∉ (MvPolynomial.rename (Subtype.val : S → σ) c).vars := by
    intro c hj'
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ c hj')
    exact i.2 hi
  have hP : Prime (φ H) := (MulEquiv.prime_iff φ).2 hH
  have hd : (φ H).natDegree ≠ 0 := by
    intro h0
    apply hfree ((φ H).coeff 0)
    rw [← hform, ← Polynomial.eq_C_of_natDegree_eq_zero h0, RingEquiv.symm_apply_apply]
    exact hj
  have hg' : ¬ φ H ∣ φ g := fun hd' => hg (by
    have := map_dvd φ.symm hd'
    rwa [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this)
  obtain ⟨u, v, c, hc, huv⟩ := exists_bezout_const_of_prime_not_dvd (φ H) (φ g) hP hd hg'
  refine ⟨φ.symm u, φ.symm v, ?_, ?_⟩
  · have e : φ.symm u * H + φ.symm v * g = φ.symm (C c) := by
      rw [← huv, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    rw [e]
    intro h0
    apply hc
    have := congrArg φ h0
    rwa [RingEquiv.apply_symm_apply, map_zero, C_eq_zero] at this
  · have e : φ.symm u * H + φ.symm v * g = φ.symm (C c) := by
      rw [← huv, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    rw [e, hform]
    exact hfree c

end G
end PadicSections

end
