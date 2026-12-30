import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.FirstStep

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

theorem a_eps_lt {p : ℕ} {π B t : ℝ} (hp2 : 2 ≤ p) (hπ0 : 0 < π) (hπ1 : π ≤ 1) (ht0 : 0 ≤ t)
    (htB : t ^ p = B) (hB : B < π) : (max (t ^ (2 * p)) (π * t ^ 2)) ^ (p - 1) < π ^ p := by
  have hB0 : 0 ≤ B := htB ▸ pow_nonneg ht0 p
  have hB2 : B ^ (2 * (p - 1)) < π ^ p :=
    (pow_lt_pow_left₀ (n := 2 * (p - 1)) hB hB0 (by omega)).trans_le
      (pow_le_pow_of_le_one hπ0.le hπ1 (show p ≤ 2 * (p - 1) by omega))
  have e : ∀ m : ℕ, (t ^ m) ^ p = B ^ m := fun m => by rw [← htB, ← pow_mul, ← pow_mul, mul_comm]
  rcases le_total (t ^ (2 * p)) (π * t ^ 2) with h | h
  · rw [max_eq_right h, mul_pow]
    have h2 : t ^ (2 * (p - 1)) < π := (pow_lt_pow_iff_left₀ (n := p) (pow_nonneg ht0 _) hπ0.le
      (by omega)).mp (by rw [e]; exact hB2)
    calc π ^ (p - 1) * (t ^ 2) ^ (p - 1) = π ^ (p - 1) * t ^ (2 * (p - 1)) := by rw [← pow_mul]
      _ < π ^ (p - 1) * π := mul_lt_mul_of_pos_left h2 (pow_pos hπ0 _)
      _ = π ^ p := by rw [← pow_succ]; congr 1; omega
  · rw [max_eq_left h, ← pow_mul, show 2 * p * (p - 1) = p * (2 * (p - 1)) by ring, pow_mul,
      htB]
    exact hB2

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] (p : ℕ) [Fact p.Prime] {g : ℕ}

theorem a_step2 (hp0 : 0 < ‖(p : K)‖) {ps q w : TA K (Fin g)}
    (hNP : ∀ y : TA K (Fin g), y ^ p ≠ ps) (hst : a_St p ps q w) {B t ep : ℝ} (hwB : ‖w‖ ≤ B)
    (ht0 : 0 ≤ t) (htB : t ^ p = B) (hepd : ep = max (t ^ (2 * p)) (‖(p : K)‖ * t ^ 2))
    (hep : 0 < ep) :
    ∃ q' w' : TA K (Fin g), a_St p ps q' w' ∧ ‖w'‖ ≤ B ∧
      ∀ L ∈ largeCoeffExponents p w' ep, p • L ∈ largeCoeffExponents p w ep := by
  have hp := (Fact.out : p.Prime)
  have hwp := norm_prime_pow_le_of_not_pth_power p hp0 hNP hst
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hwB
  obtain ⟨q₁, w₁, e, h1, hq0, hq1, hw0, hw1n, hw1e, he⟩ :=
    a_step p w hst.2.2.1 hst.2.2.2.1 hwp hep
  refine ⟨q * q₁, w₁, a_St_step p hst h1 hq0 hq1 hw0 hw1n, hw1n.trans hwB, fun L hL => ?_⟩
  by_contra hn
  have hs : ‖a_b p w ep‖ ≤ t := (pow_le_pow_iff_left₀ (norm_nonneg _) ht0 hp.ne_zero).mp
    ((a_b_pow_le p w ep).trans (hwB.trans htB.ge))
  have hep1 : t ^ (2 * p) ≤ ep := by rw [hepd]; exact le_max_left _ _
  have hep2 : ‖(p : K)‖ * t ^ 2 ≤ ep := by rw [hepd]; exact le_max_right _ _
  have heep : ‖e‖ ≤ ep := by
    refine he.trans (max_le ?_ ?_)
    · exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hs 2) (norm_nonneg _)).trans hep2
    · refine le_trans ?_ hep1
      calc ‖w‖ * ‖a_D p w ep‖ ≤ B * B := mul_le_mul hwB ((a_D_le p w hwp ep).trans hwB)
            (norm_nonneg _) hB0
        _ = t ^ (2 * p) := by rw [← htB, ← pow_add, two_mul]
  have h := (a_mem_J p w₁ hep L).mp hL
  rw [hw1e, a_coeff_add] at h
  exact absurd h (not_lt.mpr ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((a_D_bad p w hep L).2 hn) ((a_coeff_le e _).trans heep))))

theorem a_iter (hp0 : 0 < ‖(p : K)‖) {ps : TA K (Fin g)}
    (hNP : ∀ y : TA K (Fin g), y ^ p ≠ ps) {B t ep : ℝ} (ht0 : 0 ≤ t) (htB : t ^ p = B)
    (hepd : ep = max (t ^ (2 * p)) (‖(p : K)‖ * t ^ 2)) (hep : 0 < ep) (n : ℕ) :
    ∀ q w : TA K (Fin g), a_St p ps q w → ‖w‖ ≤ B → ∃ q' w' : TA K (Fin g), a_St p ps q' w' ∧
      ‖w'‖ ≤ B ∧ ∀ L ∈ largeCoeffExponents p w' ep, p ^ n • L ∈ largeCoeffExponents p w ep := by
  induction n with
  | zero =>
    intro q w hst hwB
    exact ⟨q, w, hst, hwB, fun L hL => by rwa [pow_zero, one_smul]⟩
  | succ n ih =>
    intro q w hst hwB
    obtain ⟨q', w', hst', hwB', hJ⟩ := ih q w hst hwB
    obtain ⟨q'', w'', hst'', hwB'', hJ'⟩ := a_step2 p hp0 hNP hst' hwB' ht0 htB hepd hep
    refine ⟨q'', w'', hst'', hwB'', fun L hL => ?_⟩
    have := hJ _ (hJ' L hL)
    rwa [pow_succ, mul_smul]

end

end AbsoluteGrothendieck.UltrametricPolydiscs
