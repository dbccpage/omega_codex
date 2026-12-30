import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.AlgebraicStatements

noncomputable section

namespace PadicSections
namespace G
namespace LPolynomialDvdAlgebra

open Polynomial

private lemma finite_primes_ringChar_map_eq_zero {K : Type*} [Field K] (R : Subring K)
    (hR : ∀ x ∈ R, IsIntegral ℤ x) (c : R) (hc : c ≠ 0) :
    {l : ℕ | l.Prime ∧ ∃ (F : Type) (_ : Field F), ringChar F = l ∧
      ∃ ρ : R →+* F, ρ c = 0}.Finite := by
  have hci : IsIntegral ℤ c :=
    (isIntegral_algHom_iff (R.subtype.toIntAlgHom) Subtype.val_injective).mp (hR c c.2)
  have h := Ideal.comap_ne_bot_of_integral_mem hc (Ideal.mem_span_singleton_self c) hci
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hm
  obtain ⟨t, ht⟩ := hm
  refine (Nat.divisors m.natAbs).finite_toSet.subset ?_
  rintro l ⟨-, F, _, hl, ρ, hρ⟩
  have hmF : ((m : ℤ) : F) = 0 := by
    have : ρ (algebraMap ℤ R m) = 0 := by rw [← ht, map_mul, hρ, mul_zero]
    simpa using this
  have : CharP F l := hl ▸ ringChar.charP F
  have hdiv : (l : ℤ) ∣ m := (CharP.intCast_eq_zero_iff F l m).mp hmF
  simp only [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp hdiv, Int.natAbs_ne_zero.mpr hm0⟩

private lemma polynomial_lift_reduction_core {R F : Type*} [CommRing R] [Field F] (ρ : R →+* F)
    (A' B' : R[X]) (hA0 : A'.coeff 0 = 1) :
    let d := A'.natDegree
    (A'.map ρ ∣ B'.map ρ) →
      ((reflect (d + B'.natDegree) B') %ₘ (reflect d A')).map ρ = 0 := by
  intro d hdiv
  have hmon : (reflect d A').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_
    · exact natDegree_reflect_le.trans (by simp [d])
    · rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hA0]
  rw [map_modByMonic ρ hmon, modByMonic_eq_zero_iff_dvd (hmon.map ρ), ← reflect_map,
    ← reflect_map]
  obtain ⟨S, hS⟩ := hdiv
  have hA'0 : A'.map ρ ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp [coeff_map, hA0] at this
  have hSd : S.natDegree ≤ B'.natDegree := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · refine (natDegree_le_of_dvd (dvd_mul_left S _) (mul_ne_zero hA'0 hS0)).trans ?_
      rw [← hS]; exact natDegree_map_le
  rw [hS, reflect_mul _ _ (natDegree_map_le) hSd]
  exact dvd_mul_right _ _

theorem lift_holds : DivisibilityLiftingStatement := by
  intro p _ G _hG hGi A B hA hB hA0 hinf
  set R := Subring.closure G
  have hR : ∀ x ∈ R, IsIntegral ℤ x := by
    have : R ≤ (integralClosure ℤ (PadicAlgCl p)).toSubring :=
      Subring.closure_le.mpr (fun g hg => hGi g hg)
    exact fun x hx => this hx
  set A' := A.toSubring R hA
  set B' := B.toSubring R hB
  have hA'0 : A'.coeff 0 = 1 := Subtype.ext (by simp [A', coeff_toSubring, hA0])
  set d := A'.natDegree
  have hmon : (reflect d A').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_
    · exact natDegree_reflect_le.trans (by simp [d])
    · rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hA'0]
  have hRm : (reflect (d + B'.natDegree) B') %ₘ (reflect d A') = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [coeff_zero]
    by_contra hc
    apply hinf
    refine (finite_primes_ringChar_map_eq_zero R hR _ hc).subset ?_
    rintro l ⟨hl, F, hF, hlF, ρ, hρ⟩
    refine ⟨hl, F, hF, hlF, ρ, ?_⟩
    have := polynomial_lift_reduction_core ρ A' B' hA'0 hρ
    have h2 := congrArg (fun q => q.coeff i) this
    simpa [coeff_map] using h2
  rw [modByMonic_eq_zero_iff_dvd hmon] at hRm
  have hK := Polynomial.map_dvd R.subtype hRm
  rw [← reflect_map, ← reflect_map, map_toSubring, map_toSubring] at hK
  have hd : d = A.natDegree := natDegree_toSubring _ _ _
  have hn : B'.natDegree = B.natDegree := natDegree_toSubring _ _ _
  rw [hd, hn] at hK
  by_cases hB0 : B = 0
  · simp [hB0]
  obtain ⟨T, hT⟩ := hK
  have hAr1 : (reflect A.natDegree A).coeff A.natDegree = 1 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hA0]
  have hArd : (reflect A.natDegree A).natDegree = A.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reflect_le.trans (by simp))
      (by rw [hAr1]; exact one_ne_zero)
  have hAr0 : reflect A.natDegree A ≠ 0 := by
    intro h; rw [h, coeff_zero] at hAr1; exact zero_ne_one hAr1
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [mul_zero, reflect_eq_zero_iff] at hT
    exact hB0 hT
  have hTd : T.natDegree ≤ B.natDegree := by
    have h1 : (reflect (A.natDegree + B.natDegree) B).natDegree ≤ A.natDegree + B.natDegree :=
      natDegree_reflect_le.trans (by simp)
    rw [hT, natDegree_mul hAr0 hT0, hArd] at h1
    omega
  refine ⟨reflect B.natDegree T, ?_⟩
  have := congrArg (reflect (A.natDegree + B.natDegree)) hT
  rw [reflect_reflect, reflect_mul _ _ hArd.le hTd, reflect_reflect] at this
  exact this

end LPolynomialDvdAlgebra
end G
end PadicSections
