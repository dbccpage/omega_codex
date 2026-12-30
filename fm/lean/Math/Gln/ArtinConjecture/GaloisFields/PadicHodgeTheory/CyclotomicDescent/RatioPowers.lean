import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.CoordinateSplitting
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.Stability
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.GaloisRatio
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial ArtinGaloisProofs.CyclotomicTiltValuation
namespace ArtinGaloisProofs.split178b2
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem inV_zero (z : Fl p) : InV z 0 := by simpa using inV_polynomial_eval z 0

theorem inV_one (z : Fl p) : InV z 1 := by simpa using inV_polynomial_eval z 1

theorem inV_natCast (z : Fl p) (j : ℕ) : InV z (j : Fl p) := by simpa using inV_polynomial_eval z (j : (ZMod p)[X])

theorem inV_pi (z : Fl p) : InV z (piT z) := by rw [← ev_X]; exact inV_polynomial_eval z X

theorem inV_add {z x y : Fl p} (hz : IsZeta z) (hx : InV z x) (hy : InV z y) : InV z (x + y) := by
  refine ArtinGaloisProofs.stab178.inV_of_approx hz fun N => ?_
  obtain ⟨P, hP⟩ := trunc hx N
  obtain ⟨Q, hQ⟩ := trunc hy N
  exact ⟨P + Q, by rw [map_add, show x + y - (ev z P + ev z Q) = (x - ev z P) + (y - ev z Q) by ring]; exact dvd_add hP hQ⟩

theorem inV_sub {z x y : Fl p} (hz : IsZeta z) (hx : InV z x) (hy : InV z y) : InV z (x - y) := by
  refine ArtinGaloisProofs.stab178.inV_of_approx hz fun N => ?_
  obtain ⟨P, hP⟩ := trunc hx N
  obtain ⟨Q, hQ⟩ := trunc hy N
  exact ⟨P - Q, by rw [map_sub, show x - y - (ev z P - ev z Q) = (x - ev z P) - (y - ev z Q) by ring]; exact dvd_sub hP hQ⟩

theorem inV_mul {z x y : Fl p} (hz : IsZeta z) (hx : InV z x) (hy : InV z y) : InV z (x * y) := by
  refine ArtinGaloisProofs.stab178.inV_of_approx hz fun N => ?_
  obtain ⟨P, hP⟩ := trunc hx N
  obtain ⟨Q, hQ⟩ := trunc hy N
  exact ⟨P * Q, by
    rw [map_mul, show x * y - ev z P * ev z Q = (x - ev z P) * y + ev z P * (y - ev z Q) by ring]
    exact dvd_add (hP.mul_right _) (hQ.mul_left _)⟩

theorem inV_pow {z x : Fl p} (hz : IsZeta z) (hx : InV z x) (n : ℕ) : InV z (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact inV_one z
  | succ n ih => rw [pow_succ]; exact inV_mul hz ih hx

theorem inV_of_pi_mul {z w : Fl p} (hz : IsZeta z) (hx : InV z (piT z * w)) : InV z w := by
  refine ArtinGaloisProofs.stab178.inV_of_approx hz fun N => ?_
  obtain ⟨P, hP⟩ := trunc hx (N + 1)
  have h1 : piT z ^ 1 ∣ ev z P := by
    rw [pow_one, show ev z P = piT z * w - (piT z * w - ev z P) by ring]
    exact dvd_sub (dvd_mul_right _ _) ((dvd_pow_self _ N.succ_ne_zero).trans hP)
  obtain ⟨Q, hQ⟩ := ArtinGaloisProofs.stab178.X_pow_dvd hz 1 P h1
  refine ⟨Q, ?_⟩
  rw [hQ, pow_one, map_mul, ev_X, ← mul_sub, pow_succ'] at hP
  exact (mul_dvd_mul_iff_left (ArtinGaloisProofs.CyclotomicTiltDivisibility.pi_ne_zero hz)).1 hP

theorem inV_of_pi_pow_mul {z w : Fl p} (hz : IsZeta z) : ∀ n : ℕ, InV z (piT z ^ n * w) → InV z w := by
  intro n
  induction n with
  | zero => intro h; rwa [pow_zero, one_mul] at h
  | succ n ih => intro h; rw [pow_succ', mul_assoc] at h; exact ih (inV_of_pi_mul hz h)

theorem inV'_mul_inV {z x a : Fl p} (hz : IsZeta z) (hx : MemFractionalPowerSpan z x) (ha : InV z a) : MemFractionalPowerSpan z (x * a) := by
  intro N
  obtain ⟨S, v, hv, hN⟩ := hx N
  refine ⟨S, fun je => v je * a, fun je h => ⟨(hv je h).1, inV_mul hz (hv je h).2 ha⟩, ?_⟩
  have e : x * a - ∑ je ∈ S, zr z je.1 ^ je.2 * (v je * a) = (x - ∑ je ∈ S, zr z je.1 ^ je.2 * v je) * a := by
    rw [sub_mul, Finset.sum_mul]; simp only [mul_assoc]
  rw [e]; exact hN.mul_right _

theorem σ_pi {z : Fl p} (hz : IsZeta z) {h : Γ p} (hh : chi h = 1) : σF h (piT z) = piT z := by
  have := ArtinGaloisProofs.CyclotomicDescentTrace.sigmaF_zr_eq_of_chi_eq_one hz 0 h hh
  rw [← iterateFrobeniusEquiv_symm_sub_one_pow, map_pow]
  have e : (iterateFrobeniusEquiv (Fl p) p 1).symm (z - 1) = zr z 1 - 1 := by
    unfold zr; rw [map_sub, map_one]
  rw [e, map_sub, map_one, ArtinGaloisProofs.CyclotomicDescentTrace.sigmaF_zr_eq_of_chi_eq_one hz 1 h hh]

theorem mem_OE_of_inV {z x : Fl p} (hz : IsZeta z) (hx : InV z x) : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  intro h hh
  have hc := ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hh
  obtain ⟨c, hc'⟩ := hx
  refine sub_eq_zero.1 (eq_zero_of_pi hz fun N => ?_)
  have hs : σF h (∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n) =
      ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n := by
    simp only [map_sum, map_mul, map_pow, map_natCast, σ_pi hz hc]
  have h1 : piT z ^ N ∣ σF h (x - ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n) :=
    ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF (hc' N)
  rw [map_sub, hs] at h1
  simpa using dvd_sub h1 (hc' N)

theorem mem_tiltIntegers_of_memFractionalPowerSpan {z x : Fl p} (hz : IsZeta z) (hx : MemFractionalPowerSpan z x) : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  intro h hh
  have hc := ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hh
  refine sub_eq_zero.1 (eq_zero_of_pi hz fun N => ?_)
  obtain ⟨S, v, hv, hN⟩ := hx N
  have hs : σF h (∑ je ∈ S, zr z je.1 ^ je.2 * v je) = ∑ je ∈ S, zr z je.1 ^ je.2 * v je := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun je hje => ?_
    rw [map_mul, map_pow, ArtinGaloisProofs.CyclotomicDescentTrace.sigmaF_zr_eq_of_chi_eq_one hz _ h hc, mem_OE_of_inV hz (hv je hje).2 h hh]
  have h1 : piT z ^ N ∣ σF h (x - ∑ je ∈ S, zr z je.1 ^ je.2 * v je) := ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF hN
  rw [map_sub, hs] at h1
  simpa using dvd_sub h1 hN

theorem varpi_mem_OE₂ {z : Fl p} (hz : IsZeta z) : varpi z ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) :=
  fun h hh => ArtinGaloisProofs.CyclotomicDescentTrace.varpi_fix hz h (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hh)

theorem galoisAction_mem_OE (g : Γ p) {x : Fl p} (hx : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) : σF g x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  intro h hh
  have h1 : g⁻¹ * h * g ∈ kerEps (p := p) := by
    have := (MonoidHom.normal_ker ((cyclotomicCharacter (Qp p) p).comp
      (MulSemiringAction.toRingAut (Γ p) (Qp p)))).conj_mem h hh g⁻¹
    rw [inv_inv] at this; exact this
  rw [← σF_mul, show h * g = g * (g⁻¹ * h * g) by group, σF_mul, hx _ h1]

theorem mem_OE_of_mul_mem {a x : Fl p} (ha : a ≠ 0) (h1 : a ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) (h2 : a * x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) :
    x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  intro h hh
  have e := h2 h hh
  rw [map_mul, h1 h hh] at e
  exact mul_left_cancel₀ ha e

theorem varpi_pow_p (z : Fl p) : varpi z ^ p = piT z ^ (p - 1) := by
  rw [varpi, ← pow_mul, mul_comm, pow_mul, iterateFrobeniusEquiv_symm_sub_one_pow]

theorem varpi_pow_mul (z : Fl p) (s : ℕ) : varpi z ^ (p * s) = piT z ^ ((p - 1) * s) := by
  rw [pow_mul, varpi_pow_p, pow_mul]

theorem ratio_mem_OE {z : Fl p} (hz : IsZeta z) (g : Γ p) : (ratio z g : Fl p) ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  refine mem_OE_of_mul_mem (a := σF g (varpi z)) ?_ (galoisAction_mem_OE g (varpi_mem_OE₂ hz)) ?_
  · intro h0
    exact ArtinGaloisProofs.CyclotomicDescentTrace.varpi_ne hz (by rw [ArtinGaloisProofs.CircleCohomologyDescent.ratio_spec z g, h0, zero_mul])
  · rw [← ArtinGaloisProofs.CircleCohomologyDescent.ratio_spec]; exact varpi_mem_OE₂ hz

theorem unit_zpow_mem {R : Subring (Fl p)} {u : (Fl p)ˣ} (hu : (u : Fl p) ∈ R) (hu' : ((u⁻¹ : (Fl p)ˣ) : Fl p) ∈ R)
    (n : ℤ) : (((u ^ n : (Fl p)ˣ)) : Fl p) ∈ R := by
  cases n with
  | ofNat n => simpa using pow_mem hu n
  | negSucc n => simpa [zpow_negSucc] using pow_mem hu' (n + 1)

theorem ratio_zpow_mem_OE₂ {z : Fl p} (hz : IsZeta z) (g : Γ p) (n : ℤ) :
    (((ratio z g) ^ n : (Fl p)ˣ) : Fl p) ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  refine unit_zpow_mem (ratio_mem_OE hz g) ?_ n
  refine mem_OE_of_mul_mem (Units.ne_zero _) (ratio_mem_OE hz g) ?_
  rw [Units.mul_inv]; exact one_mem _

theorem exists_a {z : Fl p} (hz : IsZeta z) (g : Γ p) : ∃ a, InV z a ∧ σF g (piT z) = piT z * a := by
  obtain ⟨a, ha⟩ : piT z ∣ σF g (piT z) := ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF dvd_rfl
  exact ⟨a, inV_of_pi_mul hz (ha ▸ ArtinGaloisProofs.stab178.inV_galoisAction hz g (inV_pi z)), ha⟩

theorem inV_ratio_pow_prime_zpow {z : Fl p} (hz : IsZeta z) (g : Γ p) (q : ℤ) :
    InV z (((ratio z g ^ p) ^ q : (Fl p)ˣ) : Fl p) := by
  set u : (Fl p)ˣ := ratio z g ^ p with hu
  obtain ⟨a, ha, ea⟩ := exists_a hz g
  obtain ⟨b, hb, eb⟩ := exists_a hz g⁻¹
  have hπ : piT z ^ (p - 1) ≠ 0 := pow_ne_zero _ (ArtinGaloisProofs.CyclotomicTiltDivisibility.pi_ne_zero hz)
  have es : piT z ^ (p - 1) = σF g (piT z) ^ (p - 1) * (u : Fl p) := by
    rw [hu, Units.val_pow_eq_pow_val, ← map_pow, ← varpi_pow_p, map_pow, ← mul_pow, ← ArtinGaloisProofs.CircleCohomologyDescent.ratio_spec]
  have e1 : a ^ (p - 1) * (u : Fl p) = 1 := by
    refine mul_left_cancel₀ hπ ?_
    rw [mul_one, ← mul_assoc, ← mul_pow, ← ea, ← es]
  have e2 : piT z = σF g (piT z) * σF g b := by
    rw [← map_mul, ← eb, ← σF_mul, mul_inv_cancel, σF_one]
  have e3 : (u : Fl p) = σF g b ^ (p - 1) := by
    have hne : σF g (piT z) ^ (p - 1) ≠ 0 := by
      intro h0; exact hπ (by rw [es, h0, zero_mul])
    refine mul_left_cancel₀ hne ?_
    rw [← es, ← mul_pow, ← e2]
  have hp1 : InV z (u : Fl p) := e3 ▸ inV_pow hz (ArtinGaloisProofs.stab178.inV_galoisAction hz g hb) _
  have hm1 : InV z ((u⁻¹ : (Fl p)ˣ) : Fl p) := by
    have : ((u⁻¹ : (Fl p)ˣ) : Fl p) = a ^ (p - 1) := by
      calc ((u⁻¹ : (Fl p)ˣ) : Fl p) = (a ^ (p - 1) * (u : Fl p)) * ((u⁻¹ : (Fl p)ˣ) : Fl p) := by rw [e1, one_mul]
        _ = a ^ (p - 1) := by rw [mul_assoc, Units.mul_inv, mul_one]
    exact this ▸ inV_pow hz ha _
  cases q with
  | ofNat n => simpa using inV_pow hz hp1 n
  | negSucc n => simpa [zpow_negSucc] using inV_pow hz hm1 (n + 1)

end
end ArtinGaloisProofs.split178b2
