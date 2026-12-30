import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.Iteration

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] (p : ℕ) [Fact p.Prime] {g : ℕ}

theorem a_phase2 (hp0 : 0 < ‖(p : K)‖) {ps q w : TA K (Fin g)}
    (hNP : ∀ y : TA K (Fin g), y ^ p ≠ ps) (hst : a_St p ps q w) (hwp : ‖w‖ < ‖(p : K)‖) :
    ∃ q' w' : TA K (Fin g), a_St p ps q' w' ∧
      ∀ L : Fin g →₀ ℕ, ‖coeff (p • L) w'.val‖ < ‖w'‖ := by
  have hp := (Fact.out : p.Prime)
  set B := ‖w‖
  have hB0 : 0 < B := a_pos p hp0 hNP hst
  set t := B ^ ((p : ℝ)⁻¹)
  have htB : t ^ p = B := Real.rpow_inv_natCast_pow (norm_nonneg _) hp.ne_zero
  have ht0 : 0 < t := Real.rpow_pos_of_pos hB0 _
  set ep := max (t ^ (2 * p)) (‖(p : K)‖ * t ^ 2) with hepd
  have hep : 0 < ep := lt_max_of_lt_left (pow_pos ht0 _)
  set N := ∑ K' ∈ largeCoeffExponents p w ep, ∑ i : Fin g, K' i
  obtain ⟨q', w', hst', -, hJ⟩ := a_iter p hp0 hNP ht0.le htB hepd hep N q w hst le_rfl
  refine ⟨q', w', hst', fun L => ?_⟩
  have hle : ‖coeff (p • L) w'.val‖ ≤ ep := by
    by_contra hn
    have hS := hJ L ((a_mem_J p w' hep L).mpr (not_le.mp hn))
    have hL0 : L ≠ 0 := by
      rintro rfl
      rw [smul_zero, coeff_zero_eq_constantCoeff_apply, hst'.2.2.1, norm_zero] at hn
      exact hn hep.le
    obtain ⟨i, hi⟩ : ∃ i, L i ≠ 0 := by
      by_contra h
      push Not at h
      exact hL0 (Finsupp.ext fun j => by simp [h j])
    have h1 : (p ^ N • L) i ≤ N :=
      le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
        (Finset.single_le_sum (f := fun K' : Fin g →₀ ℕ => ∑ i : Fin g, K' i)
          (fun _ _ => Nat.zero_le _) hS)
    have h2 : p ^ N ≤ (p ^ N • L) i := by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
    have h3 : N < p ^ N := Nat.lt_pow_self hp.one_lt
    omega
  have hwp' := norm_prime_pow_le_of_not_pth_power p hp0 hNP hst'
  have hlt : ep ^ (p - 1) < ‖(p : K)‖ ^ p := a_eps_lt hp.two_le hp0
    (IsUltrametricDist.norm_natCast_le_one K p) ht0.le htB hwp
  have hepw : ep < ‖w'‖ := (pow_lt_pow_iff_left₀ hep.le (norm_nonneg _)
    (by have := hp.two_le; omega)).mp (hlt.trans_le hwp')
  exact hle.trans_lt hepw

theorem a_normal (hp0 : 0 < ‖(p : K)‖) {ps q w : TA K (Fin g)}
    (hNP : ∀ y : TA K (Fin g), y ^ p ≠ ps) (hst : a_St p ps q w) :
    ∃ q' w' : TA K (Fin g), a_St p ps q' w' ∧
      ∀ L : Fin g →₀ ℕ, ‖coeff (p • L) w'.val‖ < ‖w'‖ := by
  obtain ⟨q₁, w₁, hst₁, h | h⟩ := a_phase1 p hp0 hNP hst
  · exact ⟨q₁, w₁, hst₁, h⟩
  · exact a_phase2 p hp0 hNP hst₁ h

end

end AbsoluteGrothendieck.UltrametricPolydiscs
