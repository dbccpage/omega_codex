import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.TwoCyclePrimes
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FrobeniusPowerAction
open ArtinGalois.Fam ArtinGalois.Fam.FrobeniusPowerValuation
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob qN)

theorem primesApart : PrimesApart := by
  unfold PrimesApart
  intro B D A
  have fdK : FiniteDimensional ℚ D.K := inferInstance
  have fdF : FiniteDimensional ℚ D.F := inferInstance
  have fdkF : FiniteDimensional ℚ D.kF := ((RegularReciprocity.fGal.1 D.kF D.K).2.2.2 fdK (sup_le D.hEK D.hFK)).1
  obtain ⟨b, hb⟩ := exists_moved (B := B) A.hc0
  obtain ⟨N, hN0, hN⟩ := exists_nat_mem (sub_ne_zero.2 hb)
  filter_upwards [ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := D.K) (eventually_frobenius_pow_mem_gal_iff_resDeg_dvd D.F fdF),
    ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := D.K) (eventually_frobenius_pow_mem_gal_iff_resDeg_dvd D.kF fdkF), ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := D.K) (eventually_frobenius_pow_mem_gal_iff_resDeg_dvd D.K fdK),
    ArtinGaloisProofs.FrobeniusPowerValuation.eventually_natCast_notMem_asIdeal (K := D.K) N hN0] with w hF hkF hK hNw
  intro P f hP hf hω bl hinj
  have hNP : (N : Zb) ∉ P := fun h => hNw (by rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
  have hγP : A.c0 • algebraMap (𝓞 B.E) Zb b - algebraMap (𝓞 B.E) Zb b ∉ P :=
    fun h => hNP ((Ideal.span_singleton_le_iff_mem P).2 h hN)
  have hF1 := hF P hP 1
  have hkF1 := hkF P hP 1
  have hK1 := hK P hP 1
  rw [one_smul] at hF1 hkF1 hK1
  have hmax : ∀ g : AbsGaloisRat, (g • P).IsMaximal := fun g => ArtinGaloisProofs.FrobeniusPowerValuation.smul_max hP.1 g
  refine ⟨fun k k' hkk e => ?_, fun k k' e => ?_⟩
  · have := (hmax (A.t (bl.x k))⁻¹).isPrime
    have := (hmax (A.t (bl.x k'))⁻¹).isPrime
    obtain ⟨s, hs, hsP⟩ := CharactersWithLocalConditions.trans_primes (D.kF ⊔ A.M) _ _ e
    exact part1 A hP.1 hf hω bl hinj hkk hs hsP
  · have := (ArtinGaloisProofs.FrobeniusPowerValuation.smul_max (hmax (A.t (bl.x k))⁻¹) A.c0⁻¹).isPrime
    have := (hmax (A.t (bl.x k'))⁻¹).isPrime
    obtain ⟨s, hs, hsP⟩ := CharactersWithLocalConditions.trans_primes (D.kF ⊔ A.M) _ _ e
    have tE : ∀ j, A.t j ∈ Gal B.E := fun j => CharactersWithLocalConditions.Gal_anti D.hEK (t_K A j)
    have sE : s ∈ Gal B.E := CharactersWithLocalConditions.Gal_anti (le_sup_left : B.E ≤ D.kF) (mem_gal_kF_of_mem_gal_sup A hs)
    have hhP : (A.t (bl.x k') * s * A.c0⁻¹ * (A.t (bl.x k))⁻¹) • P = P := by
      rw [mul_smul, mul_smul, mul_smul, ← hsP, smul_inv_smul]
    have hhF : A.t (bl.x k') * s * A.c0⁻¹ * (A.t (bl.x k))⁻¹ ∈ Gal D.F :=
      mul_mem (mul_mem (mul_mem (gal_F_of_K (t_K A _)) (gal_F_of_L A hs)) (inv_mem (c0_F A)))
        (inv_mem (gal_F_of_K (t_K A _)))
    have hhE : A.t (bl.x k') * s * A.c0⁻¹ * (A.t (bl.x k))⁻¹ ∉ Gal B.E := by
      intro hin
      apply (ArtinGaloisProofs.F8E_8b.cc_E (B := B) A.hc0).1
      have e2 : A.c0 = (s⁻¹ * (A.t (bl.x k'))⁻¹ * (A.t (bl.x k') * s * A.c0⁻¹ * (A.t (bl.x k))⁻¹) * A.t (bl.x k))⁻¹ := by group
      rw [e2]
      exact inv_mem (mul_mem (mul_mem (mul_mem (inv_mem sE) (inv_mem (tE _))) hin) (tE _))
    exact noX A fdF fdkF fdK hP.1 hF1 hkF1 hK1 b hγP hf hω hhF hhE hhP

end ArtinGaloisProofs.FrobeniusPowerAction
