import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.InverseSeries
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem unit_criterion_of (hN1 : N1) : LeadingCoefficientUnitCriterion := by
  intro l r _ O K _ _ D C a ha hlead
  choose i₀ hi₀ hlt using hlead
  have hc0 : ∀ j, C.co a j (i₀ j) ≠ 0 := fun j h => by
    have h1 := hi₀ j; rw [h, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨T, hT⟩ := exists_coeff_eq_of_bounded C (fun j i => if i = -i₀ j then (C.co a j (i₀ j))⁻¹ else 0)
    (fun j i => by (try dsimp only); split_ifs <;> simp [hi₀ j])
    (fun j => Filter.eventually_atBot.2 ⟨-i₀ j - 1, fun i hi => by rw [if_neg (by omega)]⟩)
  have hTn : ‖T‖ ≤ 1 := (C.nr T 1 zero_le_one).2 fun j i => by rw [hT]; (try dsimp only); split_ifs <;> simp [hi₀ j]
  have hco : ∀ j n, C.co (a * T) j n = C.co a j (n + i₀ j) * (C.co a j (i₀ j))⁻¹ := by
    intro j n
    have hm := C.mu a T j n
    have h1 : HasSum (fun i => C.co a j i * C.co T j (n - i)) (C.co a j (n + i₀ j) * C.co T j (n - (n + i₀ j))) :=
      hasSum_single (n + i₀ j) fun i hi => by rw [hT]; (try dsimp only); rw [if_neg (by omega), mul_zero]
    rw [hm.unique h1, hT]
    try dsimp only
    rw [if_pos (by ring)]
  have ha1n : ‖a * T‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ ha (norm_nonneg _) hTn)
  have h0 : ∀ j, C.co (a * T) j 0 = 1 := fun j => by rw [hco, zero_add]; exact mul_inv_cancel₀ (hc0 j)
  have hneg : ∀ j n, n < 0 → ‖C.co (a * T) j n‖ < 1 := fun j n hn => by
    rw [hco, norm_mul, norm_inv, hi₀ j, inv_one, mul_one]; exact hlt j _ (by omega)
  have hε1 : ∀ j, ∃ ε < (1 : ℝ), ∀ n, n < 0 → ‖C.co (a * T) j n‖ ≤ ε := by
    intro j
    have ht := ((C.rg (C.co (a * T))).1 ⟨a * T, rfl⟩).2 j
    have ht2 : ∀ᶠ n in atBot, ‖C.co (a * T) j n‖ < 1 / 2 := by
      have h3 := ht.norm
      rw [norm_zero] at h3
      exact h3.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := Filter.eventually_atBot.1 ht2
    by_cases hs : (Finset.Ico N 0).Nonempty
    · obtain ⟨m, hm, hmax⟩ := (Finset.Ico N 0).exists_max_image (fun n => ‖C.co (a * T) j n‖) hs
      have hm0 : m < 0 := (Finset.mem_Ico.1 hm).2
      refine ⟨max (1 / 2) ‖C.co (a * T) j m‖, max_lt (by norm_num) (hneg j m hm0), fun n hn => ?_⟩
      by_cases hnN : n ≤ N
      · exact (hN n hnN).le.trans (le_max_left _ _)
      · exact (hmax n (Finset.mem_Ico.2 ⟨by omega, hn⟩)).trans (le_max_right _ _)
    · refine ⟨1 / 2, by norm_num, fun n hn => ?_⟩
      by_cases hnN : n ≤ N
      · exact (hN n hnN).le
      · exact absurd ⟨n, Finset.mem_Ico.2 ⟨by omega, hn⟩⟩ hs
  choose εj hεj1 hεj using hε1
  obtain ⟨j₀, -, hj₀⟩ := (Finset.univ : Finset (Fin (r + 1))).exists_max_image εj Finset.univ_nonempty
  have hε : ∀ j n, n < 0 → ‖C.co (a * T) j n‖ ≤ εj j₀ := fun j n hn => (hεj j n hn).trans (hj₀ j (Finset.mem_univ _))
  have hε0 : 0 ≤ εj j₀ := (norm_nonneg _).trans (hε j₀ (-1) (by norm_num))
  obtain ⟨mm, hmm⟩ := (C.rg (fun j n => if n < 0 then C.co (a * T) j n else 0)).2
    ⟨⟨1, fun j n => by (try dsimp only); split_ifs; exact norm_coeff_le_one_of_norm_le_one C ha1n j n; simp⟩, fun j =>
      (((C.rg (C.co (a * T))).1 ⟨a * T, rfl⟩).2 j).congr' (Filter.eventually_atBot.2 ⟨-1, fun n hn => (if_pos (by omega)).symm⟩)⟩
  obtain ⟨pp, hpp⟩ := exists_coeff_eq_of_bounded C (fun j n => if 0 < n then C.co (a * T) j n else 0)
    (fun j n => by (try dsimp only); split_ifs; exact norm_coeff_le_one_of_norm_le_one C ha1n j n; simp)
    (fun j => Filter.eventually_atBot.2 ⟨0, fun n hn => by rw [if_neg (by omega)]⟩)
  have hsplit : a * T = 1 + mm + pp := by
    apply coverRing_ext_coeff C
    intro j n
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, laurent_coeff_one₃, hmm, hpp]
    try dsimp only
    rcases lt_trichotomy n 0 with h | h | h
    · rw [if_neg h.ne, if_pos h, if_neg (by omega)]; ring
    · subst h; rw [h0]; simp
    · rw [if_neg h.ne', if_neg (by omega), if_pos h]; ring
  have hpp0 : ∀ j n, n ≤ 0 → C.co pp j n = 0 := fun j n hn => by rw [hpp]; (try dsimp only); rw [if_neg (by omega)]
  have hppn : ‖pp‖ ≤ 1 := (C.nr pp 1 zero_le_one).2 fun j n => by
    rw [hpp]; (try dsimp only); split_ifs; exact norm_coeff_le_one_of_norm_le_one C ha1n j n; simp
  have hmmn : ‖mm‖ ≤ εj j₀ := (C.nr mm _ hε0).2 fun j n => by
    rw [hmm]; (try dsimp only); split_ifs with h; exact hε j n h; simpa using hε0
  obtain ⟨G, hGn, hG⟩ := exists_inv_one_add_of_positive_part C pp hpp0 hppn
  have hGm : U1 (1 + G * mm) := by
    show ‖1 + G * mm - 1‖ < 1
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hGn).trans hmmn)) (hεj1 j₀)
  obtain ⟨w, hw1, hw, -⟩ := (hN1 K C.toCe).1 _ hGm
  have hwn : ‖w‖ ≤ 1 := norm_le_one_of_u1 C.toCe (lt_of_le_of_lt hw1 hGm)
  refine ⟨T * G * w, (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ hTn (norm_nonneg _) hGn))
    (norm_nonneg _) hwn), ?_⟩
  calc a * (T * G * w) = (a * T) * G * w := by ring
    _ = (1 + mm + pp) * G * w := by rw [hsplit]
    _ = ((1 + pp) * G + G * mm) * w := by ring
    _ = 1 := by rw [hG]; exact hw

end PadicSections.G.LocalCurveModels
