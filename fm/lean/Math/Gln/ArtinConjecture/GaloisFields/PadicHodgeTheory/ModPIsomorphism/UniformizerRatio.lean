import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tiltNorm_pow₅ (x : Fl p) (k : ℕ) : nF (x ^ k) = nF x ^ k := by
  simp [nF, map_pow, norm_pow]

theorem zeta_root (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) :
    ((((iterateFrobeniusEquiv (Fl p) p 1).symm z) ^ p).untilt = 1) ∧
      (((iterateFrobeniusEquiv (Fl p) p 1).symm z).untilt ≠ 1) := by
  obtain ⟨h1, h2⟩ := hz 1
  refine ⟨?_, fun h => h2 0 Nat.zero_lt_one ?_⟩
  · apply Subtype.ext
    rw [map_pow]
    simpa using h1
  · rw [h]; simp

theorem varpi_eq (z : Fl p) : ArtinGalois.FrobeniusAnnulusCircle.varpi z = (((iterateFrobeniusEquiv (Fl p) p 1).symm z) - 1) ^ (p - 1) := by
  rw [ArtinGalois.FrobeniusAnnulusCircle.varpi, map_sub, map_one]

theorem tiltNorm_varpi_eq_norm_p (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) : nF (ArtinGalois.FrobeniusAnnulusCircle.varpi z) = ‖(p : ℂ_[p])‖ := by
  obtain ⟨h1, h2⟩ := zeta_root z hz
  rw [varpi_eq, tiltNorm_pow₅]
  exact PadicHodge.fl1.epsilonValuation _ h1 h2

theorem tiltNorm_galois₅ (g : Γ p) (x : Fl p) : nF (σF g x) = nF x := by
  rw [nF, nF, untilt_σF]
  exact norm_σC g _

theorem varpi_ne_zero (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) : ArtinGalois.FrobeniusAnnulusCircle.varpi z ≠ 0 := by
  intro h
  have := tiltNorm_varpi_eq_norm_p z hz
  rw [h, (PadicHodge.fl1.zero 0).2 rfl] at this
  exact p_ne_zero (norm_eq_zero.1 this.symm)

theorem ratio_spec (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (g : Γ p) :
    ArtinGalois.FrobeniusAnnulusCircle.varpi z = σF g (ArtinGalois.FrobeniusAnnulusCircle.varpi z) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p) := by
  have hex : ∃ v : (Fl p)ˣ, ArtinGalois.FrobeniusAnnulusCircle.varpi z = σF g (ArtinGalois.FrobeniusAnnulusCircle.varpi z) * v := by
    have h1 : σF g (ArtinGalois.FrobeniusAnnulusCircle.varpi z) ∣ ArtinGalois.FrobeniusAnnulusCircle.varpi z := (PadicHodge.fl1.dvd _ _).2 (by rw [tiltNorm_galois₅])
    obtain ⟨c, hc⟩ := h1
    have hne : σF g (ArtinGalois.FrobeniusAnnulusCircle.varpi z) ≠ 0 := fun h => varpi_ne_zero z hz (by
      rw [hc, h, zero_mul])
    have h2 : c ∣ 1 := by
      refine (PadicHodge.fl1.dvd _ _).2 ?_
      have e := congrArg nF hc
      rw [PadicHodge.fl1.mul, tiltNorm_galois₅] at e
      have hpos : 0 < nF (ArtinGalois.FrobeniusAnnulusCircle.varpi z) := by
        rw [tiltNorm_varpi_eq_norm_p z hz]; exact norm_pos_iff.2 p_ne_zero
      have : nF c = 1 := by
        field_simp at e
        nlinarith [e]
      rw [this]; simp [nF]
    exact ⟨(isUnit_of_dvd_one h2).unit, by rw [IsUnit.unit_spec]; exact hc⟩
  exact Classical.epsilon_spec hex


theorem exists_unit_of_tiltNorm_eq {x y : Fl p} (hx : x ≠ 0) (h : nF x = nF y) : ∃ v : (Fl p)ˣ, y = x * v := by
  obtain ⟨c, hc⟩ := (PadicHodge.fl1.dvd x y).2 h.symm.le
  have hpos : 0 < nF x := by
    rcases (PadicHodge.fl1.zero x).not.2 hx |> fun h => lt_of_le_of_ne (norm_nonneg _) (Ne.symm h) with h'
    exact h'
  have h2 : c ∣ 1 := by
    refine (PadicHodge.fl1.dvd _ _).2 ?_
    have e := congrArg nF hc
    rw [PadicHodge.fl1.mul, ← h] at e
    have : nF c = 1 := by
      field_simp at e
      nlinarith [e]
    rw [this]; simp [nF]
  exact ⟨(isUnit_of_dvd_one h2).unit, by rw [IsUnit.unit_spec]; exact hc⟩

abbrev fr (x : Fl p) : Fl p := (frobeniusEquiv (Fl p) p).symm x

def wz (z : Fl p) : (Fl p)ˣ := Classical.epsilon fun v : (Fl p)ˣ => ArtinGalois.FrobeniusAnnulusCircle.varpi z = tiltOfP p * v

def rz (z : Fl p) : Fl p := Classical.epsilon fun r : Fl p => ArtinGalois.FrobeniusAnnulusCircle.varpi z = fr (tiltOfP p) * r

theorem varpi_eq_pflat_mul_wz (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) : ArtinGalois.FrobeniusAnnulusCircle.varpi z = tiltOfP p * (wz z : Fl p) := by
  have hpb : tiltOfP p ≠ 0 := fun h => by
    change PadicHodge.pb p = 0 at h
    have := PadicHodge.tiltNorm_pFlat₄ (p := p)
    rw [h, (PadicHodge.fl1.zero 0).2 rfl] at this
    exact p_ne_zero (norm_eq_zero.1 this.symm)
  have hn : nF (tiltOfP p) = nF (ArtinGalois.FrobeniusAnnulusCircle.varpi z) := by rw [tiltNorm_varpi_eq_norm_p z hz, PadicHodge.tiltNorm_pFlat₄]
  exact Classical.epsilon_spec (exists_unit_of_tiltNorm_eq hpb hn)

theorem varpi_eq_fr_pflat_mul_rz (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) : ArtinGalois.FrobeniusAnnulusCircle.varpi z = fr (tiltOfP p) * rz z := by
  have h : fr (tiltOfP p) ∣ ArtinGalois.FrobeniusAnnulusCircle.varpi z := by
    refine (PadicHodge.fl1.dvd _ _).2 ?_
    have e : nF (fr (tiltOfP p)) ^ p = nF (tiltOfP p) := by
      rw [← tiltNorm_pow₅]; congr 1; exact (frobeniusEquiv (Fl p) p).apply_symm_apply _
    rw [tiltNorm_varpi_eq_norm_p z hz, ← PadicHodge.tiltNorm_pFlat₄, ← e]
    have h0 : 0 ≤ nF (fr (tiltOfP p)) := norm_nonneg _
    have h1 : nF (fr (tiltOfP p)) ≤ 1 := by
      rw [nF]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (fr (tiltOfP p)).untilt.2
    calc nF (fr (tiltOfP p)) ^ p ≤ nF (fr (tiltOfP p)) ^ 1 :=
          pow_le_pow_of_le_one h0 h1 (Fact.out : p.Prime).one_lt.le
      _ = _ := pow_one _
  obtain ⟨c, hc⟩ := h
  exact Classical.epsilon_spec (p := fun r : Fl p => ArtinGalois.FrobeniusAnnulusCircle.varpi z = fr (tiltOfP p) * r) ⟨c, hc⟩


theorem fr_pow_p (x : Fl p) : fr x ^ p = x := (frobeniusEquiv (Fl p) p).apply_symm_apply x

theorem tilt_eq_zero_or_eq_zero_of_mul_eq_zero₂ {x y : Fl p} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have e := congrArg nF h
  rw [PadicHodge.fl1.mul, (PadicHodge.fl1.zero 0).2 rfl, mul_eq_zero] at e
  exact e.imp (PadicHodge.fl1.zero x).1 (PadicHodge.fl1.zero y).1

theorem tilt_mul_left_cancel {a x y : Fl p} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases tilt_eq_zero_or_eq_zero_of_mul_eq_zero₂ this with h1 | h1
  · exact absurd h1 ha
  · exact sub_eq_zero.1 h1

theorem pflat_ne_zero : tiltOfP p ≠ 0 := fun h => by
  change PadicHodge.pb p = 0 at h
  have := PadicHodge.tiltNorm_pFlat₄ (p := p)
  rw [h, (PadicHodge.fl1.zero 0).2 rfl] at this
  exact p_ne_zero (norm_eq_zero.1 this.symm)

theorem fr_ne_zero {x : Fl p} (hx : x ≠ 0) : fr x ≠ 0 := fun h => hx (by
  have := fr_pow_p x; rw [h, zero_pow (Fact.out : p.Prime).ne_zero] at this; exact this.symm)

theorem fr_mul (x y : Fl p) : fr (x * y) = fr x * fr y := map_mul _ _ _

theorem σF_fr (g : Γ p) (x : Fl p) : σF g (fr x) = fr (σF g x) := by
  conv_rhs => rw [← fr_pow_p x, map_pow]
  exact ((frobeniusEquiv (Fl p) p).symm_apply_apply _).symm

theorem galois_mul_ratio_mul_ratio (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (g : Γ p) :
    σF g (wz z : Fl p) * (ratio p g : Fl p) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p) = wz z := by
  have h1 := ratio_spec z hz g
  have hw := varpi_eq_pflat_mul_wz z hz
  have h2 : σF g (ArtinGalois.FrobeniusAnnulusCircle.varpi z) = tiltOfP p * (ratio p g : Fl p) * σF g (wz z : Fl p) := by
    rw [hw, map_mul, good]
  apply tilt_mul_left_cancel (pflat_ne_zero (p := p))
  rw [← hw, h1, h2]; ring

theorem galois_mul_frobenius_ratio_mul_ratio (z : Fl p) (hz : ArtinGalois.FrobeniusAnnulusCircle.IsZeta z) (g : Γ p) :
    σF g (rz z) * fr (ratio p g : Fl p) * (ArtinGalois.FrobeniusAnnulusCircle.ratio z g : Fl p) = rz z := by
  have h1 := ratio_spec z hz g
  have hr := varpi_eq_fr_pflat_mul_rz z hz
  have h2 : σF g (ArtinGalois.FrobeniusAnnulusCircle.varpi z) = fr (tiltOfP p) * fr (ratio p g : Fl p) * σF g (rz z) := by
    rw [hr, map_mul, σF_fr, good, fr_mul]
  apply tilt_mul_left_cancel (fr_ne_zero (pflat_ne_zero (p := p)))
  rw [← hr, h1, h2]; ring

theorem mapW_single (z : Fl p) (g : Γ p) (n : ℤ) (a : Fl p) :
    ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (Finsupp.single n a) =
      Finsupp.single n (σF g a * (((ArtinGalois.FrobeniusAnnulusCircle.ratio z g) ^ n : (Fl p)ˣ) : Fl p)) := by
  rw [ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction, Finsupp.sum_single_index]
  rw [map_zero, zero_mul, Finsupp.single_zero]

theorem mapW_add (z : Fl p) (g : Γ p) (x y : ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (x + y) = ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x + ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g y := by
  rw [ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction, ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction, ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction, Finsupp.sum_add_index']
  · intro n; rw [map_zero, zero_mul, Finsupp.single_zero]
  · intro n a b; rw [map_add, add_mul, Finsupp.single_add]



theorem fr_of_pow (x : Fl p) : fr (x ^ p) = x := by
  have : x ^ p = frobeniusEquiv (Fl p) p x := rfl
  rw [this]; exact (frobeniusEquiv (Fl p) p).symm_apply_apply x

theorem tiltNorm_one₅ : nF (1 : Fl p) = 1 := by simp [nF]

theorem tiltNorm_le_one₅ (x : Fl p) : nF x ≤ 1 := by
  rw [nF]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 x.untilt.2

theorem tiltNorm_sub_one {a : Fl p} (h : nF a < 1) : nF (a - 1) = 1 := by
  refine le_antisymm (tiltNorm_le_one₅ _) ?_
  by_contra hlt
  push Not at hlt
  have h2 := PadicHodge.fl1.add (a - 1) (-a)
  have e : a - 1 + -a = -1 := by ring
  rw [e, PadicHodge.fl1.neg, PadicHodge.fl1.neg, tiltNorm_one₅] at h2
  have : max (nF (a - 1)) (nF a) < 1 := max_lt hlt h
  linarith

theorem witt_dvd (x : Ainf p) (h : WittVector.constantCoeff x = 0) : ∃ y : Ainf p, x = y * p := by
  have hx := WittVector.eq_iterate_verschiebung (x := x) (n := 1) (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact h)
  refine ⟨WittVector.map (frobeniusEquiv (Fl p) p).symm.toRingHom (x.shift 1), ?_⟩
  rw [← WittVector.verschiebung_frobenius, WittVector.frobenius_eq_map_frobenius]
  conv_lhs => rw [hx]
  simp only [Function.iterate_one]
  congr 1
  ext n
  rw [WittVector.map_coeff, WittVector.map_coeff]
  exact ((frobeniusEquiv (Fl p) p).apply_symm_apply _).symm

def chi : ℤ_[p] →+* Fl p := WittVector.constantCoeff.comp (algebraMap ℤ_[p] (Ainf p))

theorem chi_eq (a : ℤ_[p]) : chi a = (a.zmodRepr : Fl p) := by
  have h := PadicInt.sub_zmodRepr_mem a
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  have e : a = (a.zmodRepr : ℤ_[p]) + p * b := by rw [← hb]; ring
  conv_lhs => rw [e]
  rw [map_add, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero (Fl p) p, zero_mul, add_zero]

theorem natCast_frob (k : ℕ) : (k : Fl p) ^ p = k := by
  have := map_natCast (frobenius (Fl p) p) k
  rwa [frobenius_def] at this

theorem chi_frob (a : ℤ_[p]) : chi a ^ p = chi a := by rw [chi_eq]; exact natCast_frob _

theorem chi_zero (a : ℤ_[p]) (h : chi a = 0) : (p : ℤ_[p]) ∣ a := by
  rw [chi_eq, CharP.cast_eq_zero_iff (Fl p) p] at h
  have h0 : a.zmodRepr = 0 := Nat.eq_zero_of_dvd_of_lt h (PadicInt.zmodRepr_lt_p a)
  have h2 := PadicInt.sub_zmodRepr_mem a
  rw [h0, Nat.cast_zero, sub_zero, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
  exact h2

theorem fix_lift (κ : Fl p) (h : κ ^ p = κ) : ∃ a : ℤ_[p], chi a = κ := by
  obtain ⟨a, ha⟩ := PadicHodge.ai.fix (tm κ) (by
    show WittVector.map (frobenius (Fl p) p) (tm κ) = tm κ
    rw [WittVector.map_teichmuller, frobenius_def, h])
  refine ⟨a, ?_⟩
  change WittVector.constantCoeff (algebraMap ℤ_[p] (Ainf p) a) = κ
  rw [← ha]; exact WittVector.teichmuller_coeff_zero p κ

end
end ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
