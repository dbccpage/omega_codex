import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.ApproximateInvariants
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.OrderRaisingBound
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt
namespace ArtinGaloisProofs.CyclotomicTiltValuation
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem iterateFrobeniusEquiv_symm_sub_one_pow (z : Fl p) : ((iterateFrobeniusEquiv (Fl p) p 1).symm (z - 1)) ^ p = piT z := by
  have := (iterateFrobeniusEquiv (Fl p) p 1).apply_symm_apply (z - 1)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_one] at this
  exact this

theorem varpi_dvd_pi (z : Fl p) : varpi z ∣ piT z := by
  refine ⟨(iterateFrobeniusEquiv (Fl p) p 1).symm (z - 1), ?_⟩
  rw [varpi, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, iterateFrobeniusEquiv_symm_sub_one_pow]

theorem pi_dvd_varpi_sq (z : Fl p) : piT z ∣ varpi z ^ 2 := by
  refine ⟨((iterateFrobeniusEquiv (Fl p) p 1).symm (z - 1)) ^ (p - 2), ?_⟩
  rw [varpi, ← iterateFrobeniusEquiv_symm_sub_one_pow, ← pow_mul, ← pow_add]
  congr 1
  have := hp.out.two_le
  rw [Nat.sub_mul]; omega

theorem varpi_of_pi {z x : Fl p} {k : ℕ} (h : piT z ^ k ∣ x) : varpi z ^ k ∣ x :=
  (pow_dvd_pow_of_dvd (varpi_dvd_pi z) k).trans h

theorem pi_of_varpi {z x : Fl p} {k : ℕ} (h : varpi z ^ (2 * k) ∣ x) : piT z ^ k ∣ x := by
  refine (pow_dvd_pow_of_dvd (pi_dvd_varpi_sq z) k).trans ?_
  rw [← pow_mul]; exact h

theorem eq_zero_of_pi {z : Fl p} (hz : IsZeta z) {x : Fl p} (h : ∀ k, piT z ^ k ∣ x) : x = 0 :=
  ArtinGaloisProofs.CyclotomicDescentTrace.dvd_zero_of_all hz fun k => varpi_of_pi (h k)

theorem pi_chain {z : Fl p} (f : ℕ → Fl p) (h : ∀ k, piT z ^ k ∣ f (k + 1) - f k) :
    ∀ i j, i ≤ j → piT z ^ i ∣ f j - f i := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have e : f (j + 1) - f i = (f (j + 1) - f j) + (f j - f i) := by ring
    rw [e]; exact dvd_add ((pow_dvd_pow _ hij).trans (h j)) ih

theorem pi_lim {z : Fl p} (hz : IsZeta z) (f : ℕ → Fl p) (h : ∀ k, piT z ^ k ∣ f (k + 1) - f k) :
    ∃ L, ∀ k, piT z ^ k ∣ L - f k := by
  obtain ⟨L, hL⟩ := ArtinGaloisProofs.CyclotomicDescentTrace.lim_exists hz f fun k => varpi_of_pi (h k)
  refine ⟨L, fun k => ?_⟩
  have e : L - f k = (L - f (2 * k)) + (f (2 * k) - f k) := by ring
  rw [e]
  exact dvd_add (pi_of_varpi (hL _)) (pi_chain f h k (2 * k) (by omega))

theorem sq_dvd_one_add_pow {R : Type} [CommRing R] (x : R) (n : ℕ) : x ^ 2 ∣ (1 + x) ^ n - 1 - n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(1 + x) * q + n, ?_⟩
    have e : (1 + x) ^ (n + 1) - 1 - ((n + 1 : ℕ) : R) * x = (1 + x) * ((1 + x) ^ n - 1 - n * x) + n * x ^ 2 := by
      push_cast; ring
    rw [e, hq]; ring

theorem chi_mul' (g h : Γ p) : chi (g * h) = chi g * chi h := by
  unfold chi
  rw [← Units.val_mul, ← map_mul]
  rfl

theorem chi_pow' (g : Γ p) (n : ℕ) : chi (g ^ n) = chi g ^ n := by
  induction n with
  | zero =>
    unfold chi
    rw [pow_zero, pow_zero]
    rw [show ((1 : Γ p).toRingEquiv) = 1 from rfl, map_one]; rfl
  | succ n ih => rw [pow_succ, chi_mul', ih, pow_succ]

theorem σF_pow_succ (g : Γ p) (n : ℕ) (x : Fl p) : σF (g ^ (n + 1)) x = σF g (σF (g ^ n) x) := by
  rw [pow_succ', σF_mul]

def Z (ω : ℤ_[p]) (a : ℚ_[p]) : Fl p := ArtinGaloisProofs.CyclotomicTiltDivisibility.ZetaFlatScaledPower ω a

theorem Z_def (ω : ℤ_[p]) (a : ℚ_[p]) : Z ω a = ArtinGaloisProofs.CyclotomicTiltDivisibility.ZetaFlatScaledPower ω a := rfl

theorem Z_add (ω : ℤ_[p]) (a b : ℚ_[p]) : Z ω (a + b) = Z ω a * Z ω b := ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaFlatScaledPower_add ω a b

theorem Z_zero (ω : ℤ_[p]) : Z ω 0 = 1 := by simp [Z, ArtinGaloisProofs.CyclotomicTiltDivisibility.ZetaFlatScaledPower]

theorem Z_natCast_mul (ω : ℤ_[p]) (n : ℕ) (a : ℚ_[p]) : Z ω ((n : ℚ_[p]) * a) = Z ω a ^ n := by
  unfold Z ArtinGaloisProofs.CyclotomicTiltDivisibility.ZetaFlatScaledPower
  rw [show (ω : ℚ_[p]) * ((n : ℚ_[p]) * a) = n • ((ω : ℚ_[p]) * a) by rw [nsmul_eq_mul]; ring,
    AddChar.map_nsmul_eq_pow]

theorem σF_Z (g : Γ p) (ω : ℤ_[p]) (a : ℚ_[p]) : σF g (Z ω a) = Z ω ((chi g : ℚ_[p]) * a) :=
  ArtinGaloisProofs.CyclotomicTiltDivisibility.sigmaF_Zc_eq_Zc_chi_mul ω g a

theorem Z_one {z : Fl p} {ω : ℤ_[p]} (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) : Z ω 1 = z := by
  rw [hω, ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaFlat_Zc_one]; rfl

theorem pi_eq {z : Fl p} {ω : ℤ_[p]} (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) : piT z = Z ω 1 - 1 := by
  rw [Z_one hω]; rfl

theorem zr_eq_Z_inv_pow {z : Fl p} {ω : ℤ_[p]} (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) (j : ℕ) :
    zr z j = Z ω (((p : ℚ_[p]) ^ j)⁻¹) := by
  unfold zr
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← Z_natCast_mul, ← Z_one hω]
  congr 1
  have : (p : ℚ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  push_cast
  exact (mul_inv_cancel₀ this).symm

theorem Z_near {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1) (c : ℚ_[p]) (M : ℕ) (w : ℤ_[p]) :
    piT z ^ p ^ M ∣ Z ω (c + (p : ℚ_[p]) ^ M * (w : ℚ_[p])) - Z ω c := by
  set b : ℚ_[p] := (p : ℚ_[p]) ^ M * (w : ℚ_[p]) with hb
  have e : Z ω (c + b) - Z ω c = Z ω c * (Z ω b - 1) := by rw [Z_add]; ring
  rw [e]
  by_cases hb0 : b = 0
  · rw [hb0, Z_zero]; simp
  have hn : ‖b‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
    rw [hb, norm_mul, norm_pow, Padic.norm_p, PadicInt.padic_norm_e_of_padicInt]
    calc ((p : ℝ)⁻¹) ^ M * ‖w‖ ≤ (p : ℝ)⁻¹ ^ M * 1 :=
          mul_le_mul_of_nonneg_left w.norm_le_one (by positivity)
      _ = _ := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
  have hpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hinv : ((p ^ M : ℕ) : ℝ) ≤ ‖b‖⁻¹ := by
    rw [le_inv_comm₀ (by exact_mod_cast pow_pos hp.out.pos M) hpos]
    refine hn.trans_eq ?_
    simp [zpow_neg, zpow_natCast]
  rw [tilt_dvd_iff_nF_le, fl1.mul, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_map_pow₂, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_pi_eq_rho hz, Z_def, Z_def, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_zetaFlatScaledPower_sub_one ω hω1 hb0]
  calc nF (ArtinGaloisProofs.CyclotomicTiltDivisibility.ZetaFlatScaledPower ω c) * rho p ^ ‖b‖⁻¹ ≤ 1 * rho p ^ ‖b‖⁻¹ :=
        mul_le_mul_of_nonneg_right (ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_apply_le_one₃ _) (Real.rpow_nonneg rho_pos.le _)
    _ ≤ rho p ^ (((p ^ M : ℕ)) : ℝ) := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_ge rho_pos rho_lt.le hinv
    _ = rho p ^ p ^ M := by rw [Real.rpow_natCast]

theorem unit_of_not_dvd {u : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ u) : IsUnit u :=
  PadicInt.isUnit_iff.2 (le_antisymm u.norm_le_one (not_lt.1 (mt (PadicInt.norm_lt_one_iff_dvd u).1 h)))

theorem not_dvd_of_unit {u : ℤ_[p]} (h : IsUnit u) : ¬ (p : ℤ_[p]) ∣ u := by
  intro hd
  have := (PadicInt.norm_lt_one_iff_dvd u).2 hd
  rw [PadicInt.isUnit_iff.1 h] at this
  exact lt_irrefl _ this

theorem eps_unit {γ : Γ p} {m : ℕ} (h1 : EpsNear m γ) (h2 : ¬ EpsNear (m + 1) γ) :
    ∃ u : ℤ_[p], IsUnit u ∧ chi γ - 1 = (p : ℤ_[p]) ^ m * u := by
  have h1' : ((chi γ : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := h1
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 h1'
  refine ⟨u, unit_of_not_dvd fun hd => h2 ?_, hu⟩
  obtain ⟨v, hv⟩ := hd
  change ((chi γ : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ (m + 1)}
  exact Ideal.mem_span_singleton.2 ⟨v, by rw [hu, hv]; ring⟩

theorem pow_p_step {x w : ℤ_[p]} {n : ℕ} (hn : 2 ≤ n) (hw : IsUnit w) (hx : x - 1 = (p : ℤ_[p]) ^ n * w) :
    ∃ w' : ℤ_[p], IsUnit w' ∧ x ^ p - 1 = (p : ℤ_[p]) ^ (n + 1) * w' := by
  have hg : x ^ p - 1 = (x - 1) * ∑ i ∈ Finset.range p, x ^ i := by rw [mul_comm, geom_sum_mul]
  have hs : (p : ℤ_[p]) ^ 2 ∣ ∑ i ∈ Finset.range p, (x ^ i - 1) := by
    refine Finset.dvd_sum fun i _ => ?_
    have := sub_dvd_pow_sub_pow x 1 i
    rw [one_pow] at this
    exact (pow_dvd_pow _ hn).trans ((Dvd.intro _ hx.symm).trans this)
  obtain ⟨s, hs⟩ := hs
  have e : ∑ i ∈ Finset.range p, x ^ i = (p : ℤ_[p]) * (1 + p * s) := by
    have : ∑ i ∈ Finset.range p, x ^ i = ∑ i ∈ Finset.range p, (x ^ i - 1) + p := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this, hs]; ring
  refine ⟨w * (1 + p * s), hw.mul (unit_of_not_dvd fun hd => ?_), ?_⟩
  · have h1 : (p : ℤ_[p]) ∣ 1 := by
      have := dvd_sub hd (dvd_mul_right (p : ℤ_[p]) s)
      simpa using this
    exact not_dvd_of_unit isUnit_one h1
  · rw [hg, hx, e]; ring

theorem chi_pow_val {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (h1 : EpsNear m γ) (h2 : ¬ EpsNear (m + 1) γ) (r : ℕ) :
    ∃ u : ℤ_[p], IsUnit u ∧ chi (γ ^ p ^ r) - 1 = (p : ℤ_[p]) ^ (m + r) * u := by
  induction r with
  | zero => simpa using eps_unit h1 h2
  | succ r ih =>
    obtain ⟨u, hu, e⟩ := ih
    rw [chi_pow'] at e ⊢
    obtain ⟨w', hw', e'⟩ := pow_p_step (by omega) hu e
    refine ⟨w', hw', ?_⟩
    rw [pow_succ, pow_mul, e', ← add_assoc]

end
end ArtinGaloisProofs.CyclotomicTiltValuation
