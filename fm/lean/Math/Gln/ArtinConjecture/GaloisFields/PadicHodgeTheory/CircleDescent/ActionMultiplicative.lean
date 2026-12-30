import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.PolynomialAction
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent Polynomial
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem varpi_ne_zero {z : Fl p} (hz : IsZeta z) : varpi z ≠ 0 := by
  intro h
  unfold varpi at h
  have h1 := pow_eq_zero_iff (n := p - 1) (by have := (Fact.out : p.Prime).two_le; omega) |>.1 h
  rw [map_eq_zero_iff _ (RingEquiv.injective _), sub_eq_zero] at h1
  have := (hz 1).2 0 (by omega)
  rw [h1, map_one] at this
  exact this (by simp)

theorem ratio_mul {z : Fl p} (hz : IsZeta z) (g h : Γ p) :
    (ratio z (g * h) : Fl p) = σF g (ratio z h) * ratio z g := by
  have h0 : σF (g * h) (varpi z) ≠ 0 := by
    intro e
    apply varpi_ne_zero hz
    have := tiltNorm_galois₆ (g * h) (varpi z); rw [e] at this
    exact zero_dvd_iff.1 ((tilt_dvd_iff_nF_le _ _).2 this.symm.le)
  apply mul_left_cancel₀ h0
  rw [← ratio_spec z (g * h)]
  conv_lhs => rw [ratio_spec z g, ratio_spec z h]
  rw [map_mul, σF_mul]; ring

theorem ratio_zpow {z : Fl p} (hz : IsZeta z) (g h : Γ p) (n : ℤ) :
    (((ratio z (g * h)) ^ n : (Fl p)ˣ) : Fl p) = σF g (((ratio z h) ^ n : (Fl p)ˣ) : Fl p) * (((ratio z g) ^ n : (Fl p)ˣ) : Fl p) := by
  have e : ratio z (g * h) = Units.map (σF g : Fl p →* Fl p) (ratio z h) * ratio z g :=
    Units.ext (by rw [Units.val_mul, Units.coe_map, ratio_mul hz]; rfl)
  rw [e, mul_zpow, Units.val_mul, ← map_zpow, Units.coe_map]; rfl

theorem galoisMapCirc_galoisMapCirc {z : Fl p} (hz : IsZeta z) (g h : Γ p) (x : Circ p) :
    untwistedCircleAction z g (untwistedCircleAction z h x) = untwistedCircleAction z (g * h) x := by
  ext n
  simp only [untwistedCircleAction_apply, map_mul, ratio_zpow hz, σF_mul]; ring

theorem cong_T_le (z : Fl p) (c : ℕ) {A B : ℕ} (hAB : A ≤ B) (h : p ^ c ∣ B - A) (y : Circ p) :
    Cong z c (T z ((X + 1) ^ B) y) (T z ((X + 1) ^ A) y) := by
  obtain ⟨t, ht⟩ := h
  have hB : B = A + p ^ c * t := by omega
  have e1 : ((X + 1 : (Fl p)[X]) ^ p ^ c) = X ^ p ^ c + 1 := by rw [add_pow_char_pow, one_pow]
  obtain ⟨Q, hQ⟩ : (X ^ p ^ c : (Fl p)[X]) ∣ (X ^ p ^ c + 1) ^ t - 1 := by
    have := sub_dvd_pow_sub_pow (X ^ p ^ c + 1 : (Fl p)[X]) 1 t
    rwa [add_sub_cancel_right, one_pow] at this
  have e2 : (X + 1 : (Fl p)[X]) ^ B = (X + 1) ^ A + monomial (p ^ c) 1 * (Q * (X + 1) ^ A) := by
    rw [hB, pow_add, pow_mul, e1, ← sub_add_cancel ((X ^ p ^ c + 1 : (Fl p)[X]) ^ t) 1, hQ,
      ← Polynomial.X_pow_eq_monomial]; ring
  rw [e2, T_add, T_mul, T_monomial, one_smul]
  intro n
  have := cong_mulX_zero_of_le z (Nat.lt_pow_self (n := c) (Fact.out : p.Prime).one_lt).le (T z (Q * (X + 1) ^ A) y) n
  rw [add_sub_cancel_left]; simpa using this

theorem cong_T (z : Fl p) (c : ℕ) {A B : ℕ} (h : A ≡ B [MOD p ^ c]) (y : Circ p) :
    Cong z c (T z ((X + 1) ^ A) y) (T z ((X + 1) ^ B) y) := by
  rcases le_total A B with hAB | hAB
  · exact cong_symm (cong_T_le z c hAB ((Nat.modEq_iff_dvd' hAB).1 h) y)
  · exact cong_T_le z c hAB ((Nat.modEq_iff_dvd' hAB).1 h.symm) y

theorem appr_cast (c : ℕ) (x : ℤ_[p]) : ((x.appr c : ℕ) : ZMod (p ^ c)) = PadicInt.toZModPow c x := by
  have h := PadicInt.appr_spec c x
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at h
  exact h.symm

theorem appr_add (c : ℕ) (x y : ℤ_[p]) : (x + y).appr c ≡ x.appr c + y.appr c [MOD p ^ c] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, appr_cast, appr_cast, appr_cast, map_add]

theorem act_mul {z : Fl p} (hz : IsZeta z) (hp3 : 3 ≤ p) (c : ℕ) (g h : Γ p) (x : Circ p) :
    Cong z c (act z c (g * h) x) (act z c g (act z c h x)) := by
  have e : act z c g (act z c h x) = T z ((X + 1) ^ ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c + (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ h).appr c)) (untwistedCircleAction z (g * h) x) := by
    rw [act_eq_T, act_eq_T, galoisMapCirc_polyAction, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      galoisMapCirc_galoisMapCirc hz, ← T_mul, ← pow_add]
  rw [e, act_eq_T, ArtinGaloisProofs.PadicLogarithmBounds.cyclotomicLog_mul hp3]
  exact cong_T z c (appr_add c _ _) _

end
end ArtinGaloisProofs.CircleCohomologyDescent
