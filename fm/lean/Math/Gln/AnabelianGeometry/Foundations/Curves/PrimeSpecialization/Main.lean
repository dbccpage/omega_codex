import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.PlaceAndSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.WeightedHomogeneousFactor
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.EliminateVariable
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.DegreeInVariable
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.GaussLemma

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem e2Spec_holds : PadicSections.G.E2Spec := by
  intro k K₁ _ _ _ _ hF D hy H hH hnd hall hex
  classical
  obtain ⟨h0, hh0, hyp416⟩ := hex
  have hHne : H ≠ 0 := hH.ne_zero
  obtain ⟨m0, hm0s, hm0⟩ : ∃ m0 ∈ H.support, m0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hH.not_isUnit
    have hC : H = MvPolynomial.C (H.coeff 0) := by
      ext d
      rw [CompatibilityTheory.MvPolynomial.coeff_C]
      split_ifs with hd
      · rw [hd]
      · by_contra hne
        exact hd (hc d (CompatibilityTheory.MvPolynomial.mem_support_iff.2 hne)).symm
    have hc0 : H.coeff 0 ≠ 0 := fun h' => hHne (by rw [hC, h', map_zero])
    rw [hC]
    exact (Ne.isUnit hc0).map MvPolynomial.C
  obtain ⟨j, hj⟩ : ∃ j, m0 j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm0 (Finsupp.ext hc)
  have hu : H.coeff m0 ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm0s
  set H' := H * MvPolynomial.C (H.coeff m0)⁻¹ with hH'
  have hunit : IsUnit (MvPolynomial.C (H.coeff m0)⁻¹ : MvPolynomial (Fin 3 ⊕ Fin 3) K₁) :=
    (Ne.isUnit (inv_ne_zero hu)).map MvPolynomial.C
  have hass : Associated H H' := associated_mul_unit_right H _ hunit
  have hH'p : Prime H' := hass.prime hH
  have hH'c : H'.coeff m0 = 1 := by
    rw [hH', mul_comm, CompatibilityTheory.MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hu]
  have hnd' : ¬ H' ∣ NetDenominatorProduct D := fun h' => hnd (hass.dvd_iff_dvd_left.2 h')
  have hall' : ∀ h ∈ D.HH, H' ∣ h := fun h hh => hass.dvd_iff_dvd_left.1 (hall h hh)
  have hH'b : IsBihomogeneousForm H' := bihomogeneous_of_dvd (hall' h0 hh0) hyp416 (hy.Forms_bihom h0 hh0)
  have hm0s' : m0 ∈ H'.support := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hH'c]; exact one_ne_zero
  have hjv : j ∈ H'.vars := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero]
    exact (degreeOf_pos_of_mem_support j hm0s' (Nat.pos_of_ne_zero hj)).ne'
  obtain ⟨a, b, hrho0, hrhoj⟩ := exists_combination_ne_zero_notMem_vars j H' (NetDenominatorProduct D) hH'p hjv hnd'
  set rho := a * H' + b * NetDenominatorProduct D with hrho
  obtain ⟨m1, hm1⟩ : ∃ m1, rho.coeff m1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hrho0 (CompatibilityTheory.MvPolynomial.ext _ _ fun m => by simpa using hc m)
  have hfin := ((((((finite_places_coeff_not_integral hF H').union (finite_places_coeff_not_integral hF a)).union
    (finite_places_coeff_not_integral hF b)).union (PadicSections.Y.finite_places_valuation_ne_one_of_algClosed hF hm1)).union hy.evaluation_property).union hy.cut)
  obtain ⟨P, ⟨hPn1, hPn2⟩, hPbad⟩ := (hy.net.sdiff hfin).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hPbad
  obtain ⟨⟨⟨⟨⟨hPH, hPa⟩, hPb⟩, hPm1⟩, hPev, -⟩, hPcut⟩ := hPbad
  obtain ⟨Hb, hHb⟩ := exists_polynomial_reduction_of_valuation_le_one hF P hPH
  obtain ⟨ab, hab⟩ := exists_polynomial_reduction_of_valuation_le_one hF P hPa
  obtain ⟨bb, hbb⟩ := exists_polynomial_reduction_of_valuation_le_one hF P hPb
  have hdeb : E2RedAt P (NetDenominatorProduct D) (MvPolynomial.rename Sum.inl D.De *
      MvPolynomial.rename Sum.inr D.De * MvPolynomial.rename Sum.inl (D.reducedPolynomial P)) :=
    polynomial_reduction_mul (polynomial_reduction_mul
      (polynomial_reduction_rename Sum.inl Sum.inl_injective (polynomial_reduction_map_algebraMap P D.De))
      (polynomial_reduction_rename Sum.inr Sum.inr_injective (polynomial_reduction_map_algebraMap P D.De)))
      (polynomial_reduction_rename Sum.inl Sum.inl_injective hPev)
  have hrhob := polynomial_reduction_add (polynomial_reduction_mul hab hHb) (polynomial_reduction_mul hbb hdeb)
  have hrhob0 : ab * Hb + bb * (MvPolynomial.rename Sum.inl D.De *
      MvPolynomial.rename Sum.inr D.De * MvPolynomial.rename Sum.inl (D.reducedPolynomial P)) ≠ 0 := by
    intro h'
    have := reduction_coeff_ne_zero_of_valuation_eq_one hrhob hPm1
    rw [h', CompatibilityTheory.MvPolynomial.coeff_zero] at this
    exact this rfl
  have hrj : MvPolynomial.degreeOf j rho = 0 := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not] at hrhoj
    exact hrhoj
  have hrhobj : MvPolynomial.degreeOf j (ab * Hb + bb * (MvPolynomial.rename Sum.inl D.De *
      MvPolynomial.rename Sum.inr D.De * MvPolynomial.rename Sum.inl (D.reducedPolynomial P))) = 0 := by
    refine (degreeOf_eq_zero_iff_forall_support j _).2 fun d hd => ?_
    have hdr := coeff_ne_zero_of_reduction_coeff_ne_zero hrhob (CompatibilityTheory.MvPolynomial.mem_support_iff.1 hd)
    exact (degreeOf_eq_zero_iff_forall_support j rho).1 hrj d (CompatibilityTheory.MvPolynomial.mem_support_iff.2 hdr)
  have hHb1 : Hb.coeff m0 = 1 := reduction_coeff_eq_one hHb hH'c
  have hHbs : m0 ∈ Hb.support := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hHb1]; exact one_ne_zero
  have hHb0 : Hb ≠ 0 := by
    intro h'
    rw [h', CompatibilityTheory.MvPolynomial.coeff_zero] at hHb1
    exact zero_ne_one hHb1
  have hHbj : 0 < MvPolynomial.degreeOf j Hb := degreeOf_pos_of_mem_support j hHbs (Nat.pos_of_ne_zero hj)
  have hHbb : IsBihomogeneousForm Hb := by
    obtain ⟨p, q, hpq⟩ := hH'b
    exact ⟨p, q, fun d hd => hpq d
      (CompatibilityTheory.MvPolynomial.mem_support_iff.2 (coeff_ne_zero_of_reduction_coeff_ne_zero hHb (CompatibilityTheory.MvPolynomial.mem_support_iff.1 hd)))⟩
  obtain ⟨La, hLi, hLd, hLj⟩ := exists_irreducible_dvd_degreeOf_pos j Hb hHb0 hHbj
  refine ⟨P, hPn1, hPn2, hPcut, La, bihomogeneous_of_dvd hLd hHb0 hHbb, hLi, ?_, ?_⟩
  · intro hL
    have hLr : La ∣ ab * Hb + bb * (MvPolynomial.rename Sum.inl D.De *
        MvPolynomial.rename Sum.inr D.De * MvPolynomial.rename Sum.inl (D.reducedPolynomial P)) :=
      dvd_add (dvd_mul_of_dvd_right hLd ab) (dvd_mul_of_dvd_right hL bb)
    have := degreeOf_eq_zero_of_dvd j hLr hrhob0 hrhobj
    omega
  · intro h hh
    have hhH : h ∈ D.HH := hy.RegularForms_subset P hh
    obtain ⟨q, hq⟩ := hall' h hhH
    have hred := hy.RegularForms_reduction P h hh
    rw [hq] at hred
    have hqr : ∀ d, P.1.valuation (q.coeff d) ≤ 1 :=
      gauss_lemma_coeff_valuation_le_one hF P hHb hHb0 (fun d => valuation_coeff_le_one_of_polynomial_reduction hred d)
    obtain ⟨qb, hqb⟩ := exists_polynomial_reduction_of_valuation_le_one hF P hqr
    have := polynomial_reduction_unique hred (polynomial_reduction_mul hHb hqb)
    rw [hq, this]
    exact dvd_mul_of_dvd_left hLd qb

end G
end PadicSections

end
