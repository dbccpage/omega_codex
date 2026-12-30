import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialIdentity.PowerSums
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped ComplexConjugate Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalFactorExponentialIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

section w
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem local_series_term_eq_sum (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (p : (base T).P) (hp : pl p ∉ (W0 T Tw n gc).S) :
    DualShiftDifference (W0 T Tw n gc) π t u p = ∑ b, (normalizedPowerSumDatum ((base T).star (π b)).out.1 p * ((nm p : ℕ) : ℂ) ^ (u + t b * I) -
      normalizedPowerSumDatum (π b).out.1 p * ((nm p : ℕ) : ℂ) ^ (-(u + t b * I))) := by
  simp only [DualShiftDifference, ArtinGalois.AutomorphicHeckeAnalysis.L6.dz, Pi.sub_apply, Finset.sum_apply, sh, TowerWithFamilies.dat, off, if_neg hp, neg_neg]
  rw [← Finset.sum_sub_distrib]; rfl
end w

theorem cp (N d : ℕ) (hN : 0 < N) (y : ℂ) : (((N ^ d : ℕ) : ℂ)) ^ y = (((N : ℝ) : ℂ) ^ y) ^ d := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Complex.cpow_nat_mul]
  have e : (((N ^ d : ℕ) : ℂ)) = ((N : ℝ) : ℂ) ^ (d : ℂ) := by
    rw [Complex.cpow_natCast]; push_cast; ring
  have him : (Complex.log ((N:ℝ):ℂ) * (d:ℂ)).im = 0 := by
    rw [← Complex.ofReal_log h0.le, ← Complex.ofReal_natCast d, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [e, ← Complex.cpow_mul _ (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos.le)]

theorem term_alg (N d : ℕ) (hN : 0 < N) (hd : 0 < d) (P tr z : ℂ) :
    P / (Real.sqrt (d * (N : ℝ) ^ d) : ℂ) * ((N ^ d : ℕ) : ℂ) ^ z * tr / (Real.sqrt d : ℂ) =
      P * tr * (((N : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * ((N : ℝ) : ℂ) ^ z) ^ d / d := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : ((N : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt N)⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le, Complex.ofReal_cpow h0.le]; push_cast; ring_nf
  have e2 : Real.sqrt (d * (N : ℝ) ^ d) = Real.sqrt d * Real.sqrt N ^ d := by
    have hsq : Real.sqrt ((N:ℝ)^d) = Real.sqrt N ^ d := by
      rw [show ((N:ℝ))^d = (Real.sqrt N ^ d)^2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h0.le]]
      exact Real.sqrt_sq (by positivity)
    rw [Real.sqrt_mul hd0.le, hsq]
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 h0
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hr2 : (Real.sqrt d : ℂ) ^ 2 = d := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd0.le]; push_cast; rfl
  rw [cp N d hN, e1, e2, mul_pow]
  have hs' : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hr' : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [← hr2]
  field_simp
  rw [one_div, inv_pow]; field_simp

theorem cpow_mul_cpow_eq_cpow_neg_half_mul (q : ℝ) (hq : 0 < q) (s : ℝ) (u : ℂ) :
    ((q : ℂ) ^ (-(s * I)) * (q : ℂ) ^ (-(1 / 2 + u)) = (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) ^ (-(u + s * I))) ∧
    ((q : ℂ) ^ (s * I) * (q : ℂ) ^ (u - 1 / 2) = (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) ^ (u + s * I)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]; ring_nf
  · rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]; ring_nf

section w2
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem absNorm_placeOf_eq_q (p : (places k).P) : Ideal.absNorm (wOf p).asIdeal = (places k).q (pl p) := by
  unfold wOf; split_ifs
  · rw [ArtinGaloisProofs.g1true.absNorm_conjOf]; rfl
  · rfl

theorem side_term (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (p : (base T).P) (hp : pl p ∉ (W0 T Tw n gc).S) (tr : ℂ) :
    DualShiftDifference (W0 T Tw n gc) π t u p * tr / (Real.sqrt (deg p) : ℂ) =
      ∑ b, (psum (roots ((base T).star (π b)).out.1 (wOf p)) (deg p) * tr *
          (((RamanujanSelberg.q (wOf p) : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q (wOf p) : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (deg p) / (deg p : ℕ) -
        psum (roots (π b).out.1 (wOf p)) (deg p) * tr *
          (((RamanujanSelberg.q (wOf p) : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q (wOf p) : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (deg p) / (deg p : ℕ)) := by
  rw [local_series_term_eq_sum T Tw n gc π t u p hp, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl; intro b _
  have hN0 : 0 < Ideal.absNorm (wOf p).asIdeal :=
    lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm (wOf p))
  have hq : (0 : ℝ) < RamanujanSelberg.q (wOf p) := by unfold RamanujanSelberg.q; exact_mod_cast hN0
  have hd : 0 < deg p := p.1.2.2.pos
  obtain ⟨e1, e2⟩ := cpow_mul_cpow_eq_cpow_neg_half_mul (RamanujanSelberg.q (wOf p)) hq (t b) u
  rw [e1, e2, sub_mul, sub_div]
  have hnm : nm p = Ideal.absNorm (wOf p).asIdeal ^ deg p := by
    have h := absNorm_placeOf_eq_q (k := k) p
    unfold nm; exact congrArg (· ^ deg p) h.symm
  unfold ArtinGalois.PW.normalizedPowerSumDatum; rw [hnm]
  unfold RamanujanSelberg.q
  congr 1
  · exact term_alg _ _ hN0 hd _ tr _
  · exact term_alg _ _ hN0 hd _ tr _
end w2

end ArtinGaloisProofs.LocalFactorExponentialIdentity
