import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.LineLowerBound
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
open ArtinGaloisProofs.CyclotomicTiltDivisibility (ZetaFlatScaledPower zetaFlatScaledPower_add sigmaF_Zc_eq_Zc_chi_mul tiltNorm_zetaFlatScaledPower_sub_one z0)
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem exists_y (g : Γ p) (J e : ℕ) :
    ∃ y : ℤ_[p], chi g * e = ((e * (chi g).appr J % p ^ J : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ J * y := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec J (chi g))
  refine ⟨e * c + ((e * (chi g).appr J / p ^ J : ℕ) : ℤ_[p]), ?_⟩
  have h0 := Nat.mod_add_div (e * (chi g).appr J) (p ^ J)
  have h' : ((e * (chi g).appr J % p ^ J : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ J * ((e * (chi g).appr J / p ^ J : ℕ) : ℤ_[p])
      = (e : ℤ_[p]) * ((chi g).appr J : ℤ_[p]) := by exact_mod_cast h0
  linear_combination (e : ℤ_[p]) * hc - h'

theorem norm_nat_exact {i b : ℕ} (h1 : p ^ b ∣ i) (h2 : ¬ p ^ (b + 1) ∣ i) :
    ‖(i : ℤ_[p])‖ = (p : ℝ) ^ (-(b : ℤ)) := by
  have k (n : ℕ) : ‖(i : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ↔ p ^ n ∣ i := by
    have := PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := (i : ℤ)) (n := n)
    rw [Int.cast_natCast] at this
    rw [this]; exact_mod_cast Iff.rfl
  exact exactN _ b ((k b).2 h1) fun h => h2 ((k (b + 1)).1 h)

theorem exists_y2 {g : Γ p} {k b J i : ℕ} (hg : ‖chi g - 1‖ = (p : ℝ) ^ (-(k : ℤ))) (h1 : p ^ b ∣ i)
    (h2 : ¬ p ^ (b + 1) ∣ i) (hJ : J ≤ k + b) :
    ∃ y : ℤ_[p], chi g * i = i + (p : ℤ_[p]) ^ J * y ∧ ‖y‖ = (p : ℝ) ^ (-((k + b - J : ℕ) : ℤ)) := by
  have hi := norm_nat_exact (p := p) h1 h2
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hw : ‖(chi g - 1) * i‖ = (p : ℝ) ^ (-((k + b : ℕ) : ℤ)) := by
    rw [norm_mul, hg, hi, ← zpow_add₀ hp0]; congr 1; push_cast; ring
  have hmem : (chi g - 1) * i ∈ Ideal.span {(p : ℤ_[p]) ^ J} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, hw]
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hmem
  refine ⟨y, by linear_combination hy, ?_⟩
  have h3 : (p : ℝ) ^ (-(J : ℤ)) * ‖y‖ = (p : ℝ) ^ (-((k + b : ℕ) : ℤ)) := by
    rw [← hw, hy, norm_mul, PadicInt.norm_p_pow]
  calc ‖y‖ = (p : ℝ) ^ (J : ℤ) * ((p : ℝ) ^ (-(J : ℤ)) * ‖y‖) := by
        rw [← mul_assoc, ← zpow_add₀ hp0]; simp
    _ = (p : ℝ) ^ (-((k + b - J : ℕ) : ℤ)) := by
        rw [h3, ← zpow_add₀ hp0]; congr 1; push_cast [Nat.cast_sub hJ]; ring

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
