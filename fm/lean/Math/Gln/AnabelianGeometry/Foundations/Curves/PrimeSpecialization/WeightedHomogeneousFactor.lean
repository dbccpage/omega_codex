import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.WeightGrading

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {R σ : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem weightGradingHom_of_isWeightedHomogeneous (w : σ → ℕ) {h : MvPolynomial σ R} {n : ℕ}
    (hh : MvPolynomial.IsWeightedHomogeneous w h n) :
    WeightGradingHom (R := R) w h = Polynomial.C h * Polynomial.X ^ n := by
  ext m : 1
  rw [coeff_weightGradingHom, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hm
  · rw [hm, hh.weightedHomogeneousComponent_same]
  · exact hh.weightedHomogeneousComponent_ne m hm

theorem weightedHomFactor_factor (w : σ → ℕ) {f g : MvPolynomial σ R} {n : ℕ} (hfg : f * g ≠ 0)
    (hh : MvPolynomial.IsWeightedHomogeneous w (f * g) n) :
    ∃ m, MvPolynomial.IsWeightedHomogeneous w f m := by
  classical
  set F := WeightGradingHom (R := R) w f
  set G := WeightGradingHom (R := R) w g
  have hFG : F * G = Polynomial.C (f * g) * Polynomial.X ^ n := by
    rw [← weightGradingHom_of_isWeightedHomogeneous w hh, map_mul]
  have hC : Polynomial.C (f * g) * Polynomial.X ^ n ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.2 hfg) (pow_ne_zero _ Polynomial.X_ne_zero)
  have hF : F ≠ 0 := fun h0 => hC (by rw [← hFG, h0, zero_mul])
  have hG : G ≠ 0 := fun h0 => hC (by rw [← hFG, h0, mul_zero])
  have h1 := Polynomial.natDegree_mul hF hG
  have h2 := Polynomial.natTrailingDegree_mul hF hG
  rw [hFG, Polynomial.natDegree_C_mul_X_pow _ _ hfg] at h1
  rw [hFG, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.natTrailingDegree_monomial hfg] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree F
  have h4 := Polynomial.natTrailingDegree_le_natDegree G
  refine ⟨F.natDegree, fun d hd => ?_⟩
  have hc : (MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w d) f) ≠ 0 := by
    intro h0
    apply hd
    have := congrArg (MvPolynomial.coeff d) h0
    rwa [CompatibilityTheory.MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl,
      CompatibilityTheory.MvPolynomial.coeff_zero] at this
  rw [← coeff_weightGradingHom] at hc
  change F.coeff _ ≠ 0 at hc
  have h5 := Polynomial.le_natDegree_of_ne_zero hc
  have h6 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  change Finsupp.weight w d = F.natDegree
  omega

theorem weight_inl_indicator_eq_sum (d : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0) : Fin 3 ⊕ Fin 3 → ℕ) d =
      ∑ i : Fin 3, d (Sum.inl i) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]; simp

theorem weight_inr_indicator_eq_sum (d : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 0) (fun _ => 1) : Fin 3 ⊕ Fin 3 → ℕ) d =
      ∑ i : Fin 3, d (Sum.inr i) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]; simp

theorem bihomogeneous_of_dvd {K : Type} [Field K] {f h : MvPolynomial (Fin 3 ⊕ Fin 3) K}
    (hfh : f ∣ h) (h0 : h ≠ 0) (hb : IsBihomogeneousForm h) : IsBihomogeneousForm f := by
  obtain ⟨g, rfl⟩ := hfh
  obtain ⟨a, b, hab⟩ := hb
  have H1 : MvPolynomial.IsWeightedHomogeneous
      (Sum.elim (fun _ => 1) (fun _ => 0) : Fin 3 ⊕ Fin 3 → ℕ) (f * g) a := by
    intro d hd
    rw [weight_inl_indicator_eq_sum]; exact (hab d (MvPolynomial.mem_support_iff.2 hd)).1
  have H2 : MvPolynomial.IsWeightedHomogeneous
      (Sum.elim (fun _ => 0) (fun _ => 1) : Fin 3 ⊕ Fin 3 → ℕ) (f * g) b := by
    intro d hd
    rw [weight_inr_indicator_eq_sum]; exact (hab d (MvPolynomial.mem_support_iff.2 hd)).2
  obtain ⟨m1, hm1⟩ := weightedHomFactor_factor _ h0 H1
  obtain ⟨m2, hm2⟩ := weightedHomFactor_factor _ h0 H2
  refine ⟨m1, m2, fun d hd => ⟨?_, ?_⟩⟩
  · rw [← weight_inl_indicator_eq_sum]; exact hm1 (MvPolynomial.mem_support_iff.1 hd)
  · rw [← weight_inr_indicator_eq_sum]; exact hm2 (MvPolynomial.mem_support_iff.1 hd)

end G
end PadicSections

end
