import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
noncomputable section
namespace ArtinGaloisProofs.SmallParameterLocalFactorBounds

theorem gammaR_zero {z : ℂ} (h : (Gammaℝ z)⁻¹ = 0) : z.re ≤ 0 := by
  obtain ⟨k, rfl⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 h)
  simp

theorem gammaC_zero {z : ℂ} (h : (Gammaℂ z)⁻¹ = 0) : z.re ≤ 0 := by
  by_contra! hz
  rw [inv_eq_zero, Gammaℂ] at h
  have h1 : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hz
  simp [h1, Real.pi_ne_zero] at h

theorem re_nonpos_of_realInvLFactor_eq_zero {a : SymmetricPowerDeduction.RI} {z : ℂ} (h : SymmetricPowerDeduction.RI.RealWeilLFactorInv a z = 0) : z.re ≤ 0 := by
  rcases a with ⟨b, t⟩ | ⟨k, t⟩
  · have := gammaR_zero h
    simp at this
    linarith [(Nat.cast_nonneg b.toNat : (0 : ℝ) ≤ b.toNat)]
  · have := gammaC_zero h
    simp at this
    linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]

theorem real_place (P : ArtinGalois.Par.RealParameter₄) (s : ℂ) (hP : ∀ c ∈ P, |c.2| < 1 / 2) (h : ArtinGalois.Par.invLFactorReal P s = 0) :
    s.re < 1 / 2 := by
  obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  have := re_nonpos_of_realInvLFactor_eq_zero (show SymmetricPowerDeduction.RI.RealWeilLFactorInv c.1 (s + c.2) = 0 from e)
  simp at this
  linarith [(abs_lt.1 (hP c hc)).1]

theorem complex_place (P : ArtinGalois.Par.ComplexParameter₅) (s : ℂ) (hP : ∀ c ∈ P, |c.2.re| < 1 / 2) (h : ArtinGalois.Par.invLFactorComplex P s = 0) :
    s.re < 1 / 2 := by
  obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  have := gammaC_zero e
  simp at this
  linarith [(abs_lt.1 (hP c hc)).1, abs_nonneg (c.1 : ℝ)]

end ArtinGaloisProofs.SmallParameterLocalFactorBounds

namespace ArtinGalois.E

theorem smallParameterNoCommonPole_holds : SmallParameterNoCommonPole := by
  refine ⟨fun _ _ U U' Φ s hU hd hΦ h => ArtinGaloisProofs.SmallParameterLocalFactorBounds.finite_place U U' Φ s hU hd hΦ h, ?_, ?_⟩
  · intro P s hP h h'
    have l1 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.real_place P s hP.1 h
    have l2 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.real_place (ArtinGalois.Par.dualReal P) (1 - s) (fun c hc => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc
      simpa using hP.1 a ha) h'
    simp only [sub_re, one_re] at l2
    linarith
  · intro P s hP h h'
    have l1 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.complex_place P s hP.1 h
    have l2 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.complex_place (ArtinGalois.Par.dualComplex P) (1 - s) (fun c hc => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc
      simpa using hP.1 a ha) h'
    simp only [sub_re, one_re] at l2
    linarith

end ArtinGalois.E
