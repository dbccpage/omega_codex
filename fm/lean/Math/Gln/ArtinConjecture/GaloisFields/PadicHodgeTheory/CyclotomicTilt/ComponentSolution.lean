import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.ComplementStable
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltValuation
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem zeta_pow_unit_sub_one_eq_pi_mul {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1)
    (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) {b0 : ℤ_[p]} (hb : IsUnit b0) :
    ∃ (B0 : ℕ) (h : Fl p), ¬ p ∣ B0 ∧ Z ω (b0 : ℚ_[p]) - 1 = piT z * (B0 + piT z * h) := by
  obtain ⟨B0, w, hB, hb0⟩ := approxE hb 0
  have h1 : piT z ^ 2 ∣ Z ω (b0 : ℚ_[p]) - Z ω (B0 : ℚ_[p]) := by
    have hq : (b0 : ℚ_[p]) = (B0 : ℚ_[p]) + (p : ℚ_[p]) ^ 1 * (w : ℚ_[p]) := by rw [hb0]; push_cast; ring
    rw [hq]
    exact (pow_dvd_pow _ (by simpa using hp.out.two_le)).trans (Z_near hz hω1 _ 1 _)
  have h2 := sq_dvd_one_add_pow (piT z) B0
  rw [← Z_pi_pow hω] at h2
  obtain ⟨h, hh⟩ := dvd_add h1 h2
  exact ⟨B0, h, hB, by linear_combination hh⟩

theorem comp {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1)
    (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (h1 : EpsNear m γ)
    (h2 : ¬ EpsNear (m + 1) γ) {j e : ℕ} (he : IsExp (p := p) (j, e)) (K c : ℕ) (hK : p ^ (m - 1) ≤ K) :
    ∃ y, MemFractionalPowerSpan z y ∧ piT z ^ (K - p ^ (m - 1)) ∣ y ∧
      piT z ^ (K + 1) ∣ (c : Fl p) * zr z j ^ e * piT z ^ K - (σF γ y - y) := by
  obtain ⟨hj, he0, hel, hep⟩ := he
  set r := j - m with hr
  set d := m - j with hd
  set k := m + r with hkdef
  have hk : k = j + d := by omega
  have hpd : p ^ d ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
  obtain ⟨L, rfl⟩ : ∃ L, K = L + p ^ d := ⟨K - p ^ d, by omega⟩
  obtain ⟨u', hu', hχ'⟩ := chi_pow_val hm h1 h2 r
  have hεk : EpsNear k (γ ^ p ^ r) := by
    show ((chi (γ ^ p ^ r) : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ k}
    exact Ideal.mem_span_singleton.2 ⟨u', hχ'⟩
  set b0 : ℤ_[p] := (e : ℤ_[p]) * u' with hyp363
  have hb0 : IsUnit b0 := (nat_unit hep).mul hu'
  obtain ⟨B0, h, hB0, hZ⟩ := zeta_pow_unit_sub_one_eq_pi_mul hz hω1 hω hb0
  have hB1 : ¬ p ∣ B0 ^ p ^ d := fun hdv => hB0 (hp.out.dvd_of_dvd_pow hdv)
  have hD : piT z ^ (p ^ d + 1) ∣ Z ω ((p : ℚ_[p]) ^ d * b0) - 1 - ((B0 : Fl p)) ^ p ^ d * piT z ^ p ^ d := by
    have e1 : Z ω ((p : ℚ_[p]) ^ d * b0) - 1 = (Z ω b0 - 1) ^ p ^ d := by
      rw [sub_pow_char_pow, one_pow, ← Z_natCast_mul, Nat.cast_pow]
    rw [e1, hZ, mul_pow, add_pow_char_pow, mul_pow]
    refine Dvd.intro (piT z ^ (p ^ d - 1) * h ^ p ^ d) ?_
    have hpd1 := Nat.one_le_pow d p hp.out.pos
    rw [← mul_assoc, ← pow_add, show p ^ d + 1 + (p ^ d - 1) = p ^ d + p ^ d by omega, pow_add]
    ring
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, (c' : Fl p) * ((B0 : Fl p)) ^ p ^ d = 1 := by
    have hB1z : ((B0 ^ p ^ d : ℕ) : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    refine ⟨(((B0 ^ p ^ d : ℕ) : ZMod p)⁻¹).val, ?_⟩
    rw [← zmodToTilt_eq_val, ← Nat.cast_pow, ← zmodToTilt_natCast, ← map_mul, inv_mul_cancel₀ hB1z, map_one]
  set y' : Fl p := ((c : Fl p) * c') * zr z j ^ e * piT z ^ L with hy'
  have hy'fin : IsFiniteZetaPolynomialSum z y' := by
    have : y' = zr z j ^ e * ev z (C ((c * c' : ℕ) : ZMod p) * X ^ L) := by
      rw [map_mul, ev_C, map_pow, ev_X, zmodToTilt_natCast]; push_cast; ring
    rw [this]; exact finV'_single ⟨hj, he0, hel, hep⟩ _
  have hσz : σF (γ ^ p ^ r) (zr z j ^ e) = zr z j ^ e * Z ω ((p : ℚ_[p]) ^ d * b0) := by
    rw [zr_eq_Z_inv_pow hω, ← Z_natCast_mul, σF_Z, ← Z_add]
    congr 1
    have hχ'' : ((chi (γ ^ p ^ r) : ℤ_[p]) : ℚ_[p]) = 1 + (p : ℚ_[p]) ^ k * (u' : ℚ_[p]) := by
      have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hχ'
      push_cast at this; linear_combination this
    rw [hχ'', hk, hyp363]
    have hp0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
    push_cast
    field_simp
    ring
  have hpk : p ^ d + 2 ≤ p ^ k := by
    have a1 : p ^ d * p ≤ p ^ k := by rw [← pow_succ]; exact Nat.pow_le_pow_right hp.out.pos (by omega)
    have a2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos (by omega)
    have a4 : 2 * p ^ d ≤ p ^ d * p := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hp.out.two_le
    have a5 : 4 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
    have a3 : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp.out.pos
    omega
  have hmain : piT z ^ (L + p ^ d + 1) ∣ (c : Fl p) * zr z j ^ e * piT z ^ (L + p ^ d) -
      (σF (γ ^ p ^ r) y' - y') := by
    obtain ⟨q1, hq1⟩ := hD
    obtain ⟨q2, hq2⟩ := ArtinGaloisProofs.CyclotomicTiltDivisibility.pow_step hz hεk L
    obtain ⟨s1, hs1⟩ : ∃ s, L + p ^ k - 1 = L + p ^ d + 1 + s := ⟨L + p ^ k - 1 - (L + p ^ d + 1), by omega⟩
    rw [hs1] at hq2
    have eσ : σF (γ ^ p ^ r) y' = ((c : Fl p) * c') * (zr z j ^ e * Z ω ((p : ℚ_[p]) ^ d * b0)) *
        σF (γ ^ p ^ r) (piT z ^ L) := by
      rw [hy', map_mul, map_mul, map_mul, map_natCast, map_natCast, hσz]
    rw [eσ]
    have eD : Z ω ((p : ℚ_[p]) ^ d * b0) = 1 + ((B0 : Fl p)) ^ p ^ d * piT z ^ p ^ d + piT z ^ (p ^ d + 1) * q1 := by
      linear_combination hq1
    have eS : σF (γ ^ p ^ r) (piT z ^ L) = piT z ^ L + piT z ^ (L + p ^ d + 1 + s1) * q2 := by
      linear_combination hq2
    rw [eD, eS, hy']
    refine Dvd.intro (-((c : Fl p) * c') * zr z j ^ e * (q1 + (1 + ((B0 : Fl p)) ^ p ^ d * piT z ^ p ^ d +
      piT z ^ (p ^ d + 1) * q1) * piT z ^ s1 * q2)) ?_
    linear_combination ((c : Fl p) * zr z j ^ e * piT z ^ (L + p ^ d)) * hc'
  refine ⟨∑ i ∈ Finset.range (p ^ r), σF (γ ^ i) y', ?_, ?_, ?_⟩
  · exact inV'_sum _ _ fun i _ => inV'_σF hz hω1 hω _ (inV'_of_fin hy'fin)
  · refine (pow_dvd_pow _ (by omega : L + p ^ d - p ^ (m - 1) ≤ L)).trans (Finset.dvd_sum fun i _ => ?_)
    exact ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF (Dvd.intro_left _ hy'.symm)
  · have htel : σF γ (∑ i ∈ Finset.range (p ^ r), σF (γ ^ i) y') - ∑ i ∈ Finset.range (p ^ r), σF (γ ^ i) y' =
        σF (γ ^ p ^ r) y' - y' := by
      rw [map_sum]
      simp_rw [← σF_pow_succ]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => σF (γ ^ i) y'), pow_zero, σF_one]
    rw [htel]
    exact hmain

end
end ArtinGaloisProofs.CyclotomicTiltValuation
