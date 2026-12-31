import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.TorVanishing
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.TorsionFree
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.CharacterNorm
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGaloisProofs.qfacts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dvd_pow_coeff (n : ℕ) : ∀ r : Polynomial ℤ_[p], algebraMap (Polynomial ℤ_[p]) (ArtinGalois.AinfAnnulus.Q p) r = 0 →
    ∀ i : ℕ, (p : ℤ_[p]) ^ n ∣ r.coeff i := by
  induction n with
  | zero => intro r _ i; simp
  | succ n ih =>
    intro r hr i
    have hd : ∀ j : ℕ, (p : ℤ_[p]) ∣ r.coeff j := by
      intro j
      apply ArtinGaloisProofs.annulusQuotModPIsoCircle_holds.chi_zero
      have h1 := ArtinGaloisProofs.annulusQuotModPIsoCircle_holds.constantCoeff_cf_algebraMap_polynomial r j
      rw [hr, map_zero, Finsupp.zero_apply, map_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (pow_ne_zero _ ArtinGaloisProofs.annulusQuotModPIsoCircle_holds.pflat_ne_zero)
    obtain ⟨r', rfl⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hd
    have h0 : algebraMap (Polynomial ℤ_[p]) (ArtinGalois.AinfAnnulus.Q p) r' = 0 := by
      apply ArtinGaloisProofs.annulusQuotModPIsoCircle_holds.Q_p_torsionFree
      rwa [map_mul, map_natCast Polynomial.C, map_natCast] at hr
    rw [Polynomial.coeff_C_mul, pow_succ']
    exact mul_dvd_mul_left _ (ih r' h0 i)

theorem inj : Function.Injective (algebraMap (Polynomial ℤ_[p]) (ArtinGalois.AinfAnnulus.Q p)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  ext i
  rw [Polynomial.coeff_zero]
  by_contra hne
  have h := dvd_pow_coeff ((r.coeff i).valuation + 1) r hr i
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne] at h
  omega

theorem exists_isZeta : ∃ z : Fl p, ArtinGalois.FrobeniusAnnulusCircle.IsZeta z := by
  refine ⟨ArtinSoluble.L.Blk.Tilt.zetaFlat (ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (p := p)) 1, fun n => ?_⟩
  have pr := (ArtinGaloisProofs.CyclotomicTiltDivisibility.isPrimitiveRoot_ee (p := p) n).map_of_injective (algebraMap (Qp p) ℂ_[p]).injective
  have e := ArtinSoluble.L.Blk.Tilt.untilt_rt_zetaFlat (ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (p := p)) 1 n
  rw [one_div, ← ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaRoot_eq_root] at e
  rw [← e] at pr
  exact ⟨pr.pow_eq_one, fun m hm h => pr.pow_ne_one_of_pos_of_lt (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hm) h⟩

end
end ArtinGaloisProofs.qfacts

theorem ArtinGalois.TorVanishingStrictness.qFactsC_holds : ArtinGalois.TorVanishingStrictness.QFactsC := by
  unfold ArtinGalois.TorVanishingStrictness.QFactsC
  intro q _ _
  exact ⟨ArtinGaloisProofs.qfacts.inj, ArtinGaloisProofs.qfacts.exists_isZeta⟩
