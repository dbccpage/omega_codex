import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.CoefficientMap
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tiltNorm_nonneg₅ (x : Fl p) : 0 ≤ nF x := norm_nonneg _

theorem tiltNorm_pos₂ {x : Fl p} (hx : x ≠ 0) : 0 < nF x :=
  lt_of_le_of_ne (tiltNorm_nonneg₅ x) (Ne.symm ((PadicHodge.fl1.zero x).not.2 hx))

theorem tiltNorm_pflat_lt_one : nF (tiltOfP p) < 1 := by
  rw [PadicHodge.tiltNorm_pFlat₄]
  exact PadicHodge.norm_p_lt

theorem tiltNorm_varpi_eq_tiltNorm_pflat (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) : nF (ArtinGalois.FrobeniusAnnulusCircle.varpi z) = nF (tiltOfP p) := by
  rw [tiltNorm_varpi_eq_norm_p z hz, PadicHodge.tiltNorm_pFlat₄]

theorem fC_mul_pflat_pow_eq_zero (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (k : ℕ) (κ : Fl p) (h : κ ^ p = κ) :
    fC z k (κ * tiltOfP p ^ k) = 0 := by
  have hk : fr κ = κ := by conv_lhs => rw [← h]
                           exact fr_of_pow κ
  rw [fC_natCast, fr_mul, fr_pow, hk]
  have e1 : tiltOfP p ^ k * (wz z : Fl p) ^ k = ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ k := by rw [← mul_pow, ← varpi_eq_pflat_mul_wz z hz]
  have e2 : fr (tiltOfP p) ^ k * rz z ^ k = ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ k := by rw [← mul_pow, ← varpi_eq_fr_pflat_mul_rz z hz]
  linear_combination κ * e1 - κ * e2

theorem exists_eq_mul_pflat_pow_of_fC_eq_zero (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (k : ℕ) (c : Fl p) (h : fC z k c = 0) :
    ∃ κ : Fl p, κ ^ p = κ ∧ c = κ * tiltOfP p ^ k := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [fC_natCast, sub_eq_zero] at h
  have hw := varpi_eq_pflat_mul_wz z hz
  have hr := varpi_eq_fr_pflat_mul_rz z hz
  have htp : fr (tiltOfP p) ^ p = tiltOfP p := fr_pow_p _
  have ht0 : fr (tiltOfP p) ≠ 0 := fr_ne_zero (pflat_ne_zero (p := p))
  have e3 : tiltOfP p ^ k = fr (tiltOfP p) ^ (p * k) := by rw [pow_mul, htp]
  have e2 : fr (tiltOfP p) ^ (p * k) = fr (tiltOfP p) ^ k * fr (tiltOfP p) ^ ((p - 1) * k) := by
    rw [← pow_add]; congr 1; zify [hp1]; ring
  have key : ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ k * c = ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ k * (fr c * fr (tiltOfP p) ^ ((p - 1) * k)) := by
    have e1 : ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ k * c = tiltOfP p ^ k * (c * (wz z : Fl p) ^ k) := by rw [hw]; ring
    rw [e1, h, e3, e2, hr]; ring
  have h2 : c = fr c * fr (tiltOfP p) ^ ((p - 1) * k) := tilt_mul_left_cancel (pow_ne_zero k (varpi_ne_zero z hz)) key
  have hc : fr c ^ p = c := fr_pow_p c
  by_cases hd : fr c = 0
  · refine ⟨0, zero_pow (by omega), ?_⟩
    rw [h2, hd]; ring
  · have e := hc.trans h2
    have hn : nF (fr (tiltOfP p) ^ k) = nF (fr c) := by
      have e' := congrArg nF e
      rw [PadicHodge.fl1.mul, tiltNorm_pow₅, tiltNorm_pow₅] at e'
      have hpos := tiltNorm_pos₂ hd
      have hs : nF (fr c) ^ p = nF (fr c) * nF (fr c) ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp1]
      rw [hs] at e'
      have e'' : nF (fr c) ^ (p - 1) = (nF (fr (tiltOfP p)) ^ k) ^ (p - 1) := by
        rw [← pow_mul, mul_comm k]; exact mul_left_cancel₀ hpos.ne' e'
      rw [tiltNorm_pow₅]
      exact ((pow_left_inj₀ (tiltNorm_nonneg₅ _) (pow_nonneg (tiltNorm_nonneg₅ _) _) (by omega : p - 1 ≠ 0)).1 e'').symm
    obtain ⟨v, hv⟩ := exists_unit_of_tiltNorm_eq (pow_ne_zero k ht0) hn
    have hvp : (v : Fl p) ^ p = v := by
      apply tilt_mul_left_cancel (pow_ne_zero (p * k) ht0)
      rw [hv] at e
      linear_combination e - (v : Fl p) * e2
    refine ⟨v, hvp, ?_⟩
    rw [← hc, hv, mul_pow, ← pow_mul, mul_comm k p, ← e3, hvp, mul_comm]

theorem eq_zero_of_fC_neg_succ_eq_zero (z : Fl p) (k : ℕ) (c : Fl p) (h : fC z (-((k + 1 : ℕ) : ℤ)) c = 0) : c = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [fC_neg_succ] at h
  have h1 : c * tiltOfP p ^ ((p - 1) * (k + 1)) = fr c := by
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (pow_ne_zero _ (Units.ne_zero _))
  by_contra hc0
  have hd : fr c ≠ 0 := fun h0 => hc0 (by rw [← fr_pow_p c, h0, zero_pow (by omega)])
  have e : fr c * fr c ^ (p - 1) = c := by rw [← pow_succ', Nat.sub_add_cancel hp1, fr_pow_p]
  have h2 : fr c * (fr c ^ (p - 1) * tiltOfP p ^ ((p - 1) * (k + 1))) = fr c * 1 := by
    rw [mul_one, ← mul_assoc, e, h1]
  have h3 := tilt_mul_left_cancel hd h2
  have h4 : tiltOfP p ^ ((p - 1) * (k + 1)) ∣ 1 := ⟨fr c ^ (p - 1), by rw [← h3]; ring⟩
  rw [PadicHodge.fl1.dvd, tiltNorm_one₅, tiltNorm_pow₅] at h4
  have h5 : nF (tiltOfP p) ^ ((p - 1) * (k + 1)) < 1 :=
    pow_lt_one₀ (tiltNorm_nonneg₅ _) tiltNorm_pflat_lt_one (Nat.mul_ne_zero (by omega) (by omega))
  linarith


theorem fC_natCast_surjective (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (k : ℕ) (e : Fl p) : ∃ c, fC z k c = e := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  set a : Fl p := fr (tiltOfP p) ^ ((p - 1) * k) with ha
  set b : Fl p := e * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ k with hb
  have hq : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree < (Polynomial.X ^ p : Polynomial (Fl p)).natDegree := by
    rw [Polynomial.natDegree_X_pow]; exact lt_of_le_of_lt Polynomial.natDegree_linear_le hp1
  have hmon : (Polynomial.X ^ p - (Polynomial.C a * Polynomial.X + Polynomial.C b)).Monic :=
    Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast hp1))
  have hdeg : 0 < (Polynomial.X ^ p - (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hq, Polynomial.natDegree_X_pow]; omega
  obtain ⟨s, hs⟩ := PadicHodge.fl1.root _ hmon hdeg
  have hs' : s ^ p = a * s + b := by
    have := hs
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at this
    exact sub_eq_zero.1 this
  refine ⟨s ^ p, ?_⟩
  rw [fC_natCast, fr_of_pow]
  have hrk : a * (wz z : Fl p) ^ k = rz z ^ k := by
    rw [ha, pow_mul, ← mul_pow, r_eq z hz]
  have hwk : (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ k * (wz z : Fl p) ^ k = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  rw [hs', hb]
  linear_combination s * hrk + e * hwk

theorem fC_neg_succ_surjective (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (k : ℕ) (e : Fl p) :
    ∃ c, fC z (-((k + 1 : ℕ) : ℤ)) c = e := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  set E : Fl p := e * ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ (k + 1) with hE
  have hEn : nF E ≤ nF (tiltOfP p) ^ (k + 1) := by
    rw [hE, PadicHodge.fl1.mul, tiltNorm_pow₅, tiltNorm_varpi_eq_tiltNorm_pflat z hz]
    exact mul_le_of_le_one_left (pow_nonneg (tiltNorm_nonneg₅ _) _) (tiltNorm_le_one₅ e)
  have hE1 : nF E < 1 := lt_of_le_of_lt hEn (pow_lt_one₀ (tiltNorm_nonneg₅ _) tiltNorm_pflat_lt_one (by omega))
  have hq : (Polynomial.C (1 : Fl p) * Polynomial.X + Polynomial.C E).natDegree <
      (Polynomial.X ^ p : Polynomial (Fl p)).natDegree := by
    rw [Polynomial.natDegree_X_pow]; exact lt_of_le_of_lt Polynomial.natDegree_linear_le hp1
  have hmon : (Polynomial.X ^ p - (Polynomial.C (1 : Fl p) * Polynomial.X + Polynomial.C E)).Monic :=
    Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast hp1))
  have hdeg : 0 < (Polynomial.X ^ p - (Polynomial.C (1 : Fl p) * Polynomial.X + Polynomial.C E)).natDegree := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hq, Polynomial.natDegree_X_pow]; omega
  obtain ⟨s, hs⟩ := PadicHodge.fl1.root _ hmon hdeg
  have hs' : s ^ p = s + E := by
    have := hs
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, one_mul] at this
    exact sub_eq_zero.1 this
  have hπE : PadicHodge.pi0 p E = 0 := by
    obtain ⟨h1, m, hm, h2⟩ := PadicHodge.fl1.pi0 E
    have h3 : nF (PadicHodge.pi0 p E) < 1 := by
      have h := PadicHodge.fl1.add E (-(E - PadicHodge.pi0 p E))
      rw [show E + -(E - PadicHodge.pi0 p E) = PadicHodge.pi0 p E by ring, PadicHodge.fl1.neg] at h
      exact lt_of_le_of_lt h (max_lt hE1 h1)
    by_contra hne
    have h4 := congrArg nF h2
    rw [tiltNorm_pow₅] at h4
    have h5 : nF (PadicHodge.pi0 p E) ^ (p ^ m) < nF (PadicHodge.pi0 p E) :=
      pow_lt_self_of_lt_one₀ (tiltNorm_pos₂ hne) h3 (Nat.one_lt_pow hm.ne' hp1)
    linarith
  have hε : PadicHodge.pi0 p s ^ p = PadicHodge.pi0 p s := by
    have := congrArg (PadicHodge.pi0 p) hs'
    rw [map_pow, map_add, hπE, add_zero] at this
    exact this
  set s' := s - PadicHodge.pi0 p s with hs'def
  have hs'' : s' ^ p = s' + E := by
    rw [hs'def, sub_pow_char, hs', hε]; ring
  have hsm : nF s' < 1 := (PadicHodge.fl1.pi0 s).1
  have hn : nF s' = nF E := by
    have e1 : s' * (s' ^ (p - 1) - 1) = E := by
      have : s' * s' ^ (p - 1) = s' ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp1.le]
      linear_combination this + hs''
    have e2 : nF (s' ^ (p - 1) - 1) = 1 := by
      apply tiltNorm_sub_one
      rw [tiltNorm_pow₅]; exact pow_lt_one₀ (tiltNorm_nonneg₅ _) hsm (by omega)
    rw [← e1, PadicHodge.fl1.mul, e2, mul_one]
  have hdvd : tiltOfP p ^ (k + 1) ∣ s' := by
    rw [PadicHodge.fl1.dvd, tiltNorm_pow₅, hn]; exact hEn
  obtain ⟨d, hd⟩ := hdvd
  refine ⟨d ^ p, ?_⟩
  rw [fC_neg_succ, fr_of_pow]
  have hp1' : 1 ≤ p := hp1.le
  have e4 : (tiltOfP p ^ (k + 1)) ^ p = tiltOfP p ^ (k + 1) * tiltOfP p ^ ((p - 1) * (k + 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1; zify [hp1']; ring
  have hwj : ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ (k + 1) = tiltOfP p ^ (k + 1) * (wz z : Fl p) ^ (k + 1) := by
    rw [varpi_eq_pflat_mul_wz z hz, mul_pow]
  have hwwj : (wz z : Fl p) ^ (k + 1) * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hd, hE] at hs''
  apply tilt_mul_left_cancel (pow_ne_zero (k + 1) (pflat_ne_zero (p := p)))
  linear_combination (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) * hs'' + (e * tiltOfP p ^ (k + 1)) * hwwj +
    (e * (((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1)) * hwj - ((((wz z)⁻¹ : (Fl p)ˣ) : Fl p) ^ (k + 1) * d ^ p) * e4

theorem fC_surjective (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (n : ℤ) (e : Fl p) : ∃ c, fC z n c = e := by
  rcases le_or_gt 0 n with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact fC_natCast_surjective z hz k e
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
    exact fC_neg_succ_surjective z hz k e

end
end ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
