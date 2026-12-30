import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.ZetaPowers
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
open ArtinGaloisProofs.CyclotomicTiltDivisibility (ZetaFlatScaledPower zetaFlatScaledPower_add sigmaF_Zc_eq_Zc_chi_mul tiltNorm_zetaFlatScaledPower_sub_one z0)
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem σF_pi {u : ℤ_[p]} (hzu : z = zetaFlat z0 (u : ℚ_[p])) (g : Γ p) :
    σF g (piT z) = ZetaFlatScaledPower u (chi g : ℚ_[p]) - 1 := by
  rw [piT, hzu, ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaFlat_Zc_one, map_sub, map_one, sigmaF_Zc_eq_Zc_chi_mul, mul_one]

theorem inClosureIntPolynomials_galois (hz : IsZeta z) {u : ℤ_[p]} (hu : ‖u‖ = 1) (hzu : z = zetaFlat z0 (u : ℚ_[p])) (g : Γ p)
    {x : Fl p} (hx : InClosureIntPolynomials z x) : InClosureIntPolynomials z (σF g x) := by
  have hπ : InClosureIntPolynomials z (σF g (piT z)) := by
    rw [σF_pi hzu]
    exact InClosureIntPolynomials.sub (inClosureIntPolynomials_zetaPower hz hu hzu (chi g)) (by simpa using InClosureIntPolynomials.int (z := z) 1)
  intro N
  obtain ⟨q, hq⟩ := hx N
  refine VN_of_pow_dvd_sub (y := aeval (σF g (piT z)) q) ?_ (VN_aeval_int_polynomial (hπ N) q)
  have e : σF g x - aeval (σF g (piT z)) q = σF g (x - aeval (piT z) q) := by
    rw [map_sub]; congr 1
    exact Polynomial.aeval_algHom_apply (σF g).toIntAlgHom (piT z) q
  rw [e]; exact ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF hq

theorem dvd_pow_sub {N : ℕ} {g : Γ p} {x : Fl p} (h : piT z ^ N ∣ σF g x - x) (n : ℕ) :
    piT z ^ N ∣ σF (g ^ n) x - x := by
  induction n with
  | zero => simp [σF_one]
  | succ n ih =>
    rw [pow_succ, σF_mul, show σF (g ^ n) (σF g x) - x = σF (g ^ n) (σF g x - x) + (σF (g ^ n) x - x) by
      rw [map_sub]; ring]
    exact dvd_add (ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF h) ih

theorem exactN (x : ℤ_[p]) (k : ℕ) (h1 : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (h2 : ¬ ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) : ‖x‖ = (p : ℝ) ^ (-(k : ℤ)) := by
  refine le_antisymm h1 ?_
  have := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one x (-((k + 1 : ℕ) : ℤ))).not.1 h2
  rw [not_lt] at this
  convert this using 2; push_cast; ring

theorem chi_exact {γ : Γ p} {m : ℕ} (hε : EpsNear m γ) (hε' : ¬ EpsNear (m + 1) γ) :
    ‖chi γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) := by
  have h1 : ((chi γ : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := hε
  refine exactN _ m ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 h1) fun h2 => hε' ?_
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h2

theorem pow_p_exact (x : ℤ_[p]) (k : ℕ) (hk : 2 ≤ k) (h : ‖x - 1‖ = (p : ℝ) ^ (-(k : ℤ))) :
    ‖x ^ p - 1‖ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  set S := ∑ i ∈ Finset.range p, x ^ i with hS
  have e1 : x ^ p - 1 = S * (x - 1) := (geom_sum_mul x p).symm
  have e2 : S - p = ∑ i ∈ Finset.range p, (x ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp [hS]
  obtain ⟨U, hU⟩ : x - 1 ∣ S - p := by
    rw [e2]; exact Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow x 1 i
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h3 : ‖S - p‖ < ‖(p : ℤ_[p])‖ := by
    rw [hU, norm_mul, PadicInt.norm_p, h]
    calc (p : ℝ) ^ (-(k : ℤ)) * ‖U‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one U) (by positivity)
      _ < (p : ℝ)⁻¹ := by
          rw [mul_one, ← zpow_neg_one]
          exact zpow_lt_zpow_right₀ hp1 (by omega)
  have h4 : ‖S‖ = ‖(p : ℤ_[p])‖ := by
    have := PadicInt.norm_eq_of_norm_add_lt_right (z1 := S) (z2 := -(p : ℤ_[p])) (by rw [norm_neg, ← sub_eq_add_neg]; exact h3)
    rw [this, norm_neg]
  rw [e1, norm_mul, h4, h, PadicInt.norm_p, ← zpow_neg_one, ← zpow_add₀ (by positivity)]
  congr 1; push_cast; ring

theorem chi_pow_exact {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (hε : EpsNear m γ) (hε' : ¬ EpsNear (m + 1) γ) (s : ℕ) :
    ‖chi (γ ^ p ^ s) - 1‖ = (p : ℝ) ^ (-((m + s : ℕ) : ℤ)) := by
  induction s with
  | zero => simpa using chi_exact hε hε'
  | succ s ih =>
    rw [pow_succ, pow_mul, chi_pow, ← chi_pow] at *
    rw [chi_pow]
    have := pow_p_exact (chi (γ ^ p ^ s)) (m + s) (by omega) (by rw [ih])
    rw [show m + (s + 1) = m + s + 1 by ring]; exact this

theorem epsNear_of_norm {g : Γ p} {k : ℕ} (h : ‖chi g - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))) : EpsNear k g :=
  (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
