import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.DivisionStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.PthRoot

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] (p : ℕ) [Fact p.Prime] {g : ℕ}

def a_St (ps q w : TA K (Fin g)) : Prop :=
  constantCoeff q.val = 1 ∧ ‖q - 1‖ < 1 ∧ constantCoeff w.val = 0 ∧ ‖w‖ < 1 ∧
    ps = q ^ p * (1 + w)

theorem a_St_step {ps q w q₁ w₁ : TA K (Fin g)} (hst : a_St p ps q w)
    (h1 : 1 + w = q₁ ^ p * (1 + w₁)) (hq0 : constantCoeff q₁.val = 1) (hq1 : ‖q₁ - 1‖ < 1)
    (hw0 : constantCoeff w₁.val = 0) (hw1 : ‖w₁‖ ≤ ‖w‖) : a_St p ps (q * q₁) w₁ := by
  obtain ⟨hq0', hq1', -, hw1', hps⟩ := hst
  refine ⟨?_, ?_, hw0, hw1.trans_lt hw1', ?_⟩
  · rw [polyradiusTateAlgebra₂.val_mul, map_mul, hq0', hq0, one_mul]
  · have e : q * q₁ - 1 = (q - 1) * (q₁ - 1) + (q - 1) + (q₁ - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hq1)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hq1')
    refine (norm_mul_le _ _).trans_lt ?_
    calc ‖q - 1‖ * ‖q₁ - 1‖ ≤ 1 * ‖q₁ - 1‖ := mul_le_mul_of_nonneg_right hq1'.le (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hq1
  · rw [hps, h1, mul_pow]; ring

theorem norm_prime_pow_le_of_not_pth_power (hp0 : 0 < ‖(p : K)‖) {ps q w : TA K (Fin g)} (hNP : ∀ y : TA K (Fin g), y ^ p ≠ ps)
    (hst : a_St p ps q w) : ‖(p : K)‖ ^ p ≤ ‖w‖ ^ (p - 1) := by
  by_contra h
  obtain ⟨y, hy⟩ := a_root (K := K) (Fact.out : p.Prime) hp0 (not_le.mp h)
  exact hNP (q * (1 + y)) (by rw [mul_pow, hy, hst.2.2.2.2])

theorem a_pos (hp0 : 0 < ‖(p : K)‖) {ps q w : TA K (Fin g)} (hNP : ∀ y : TA K (Fin g), y ^ p ≠ ps)
    (hst : a_St p ps q w) : 0 < ‖w‖ := by
  have hwp := norm_prime_pow_le_of_not_pth_power p hp0 hNP hst
  by_contra h
  have h0 : ‖w‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
  rw [h0, zero_pow (by have := (Fact.out : p.Prime).two_le; omega)] at hwp
  exact absurd hwp (not_le.mpr (pow_pos hp0 _))

theorem a_coeff_add (f h : TA K (Fin g)) (I : Fin g →₀ ℕ) :
    coeff I (f + h).val = coeff I f.val + coeff I h.val := by
  rw [polyradiusTateAlgebra₂.val_add, map_add]

theorem a_phase1 (hp0 : 0 < ‖(p : K)‖) {ps q w : TA K (Fin g)}
    (hNP : ∀ y : TA K (Fin g), y ^ p ≠ ps) (hst : a_St p ps q w) :
    ∃ q' w' : TA K (Fin g), a_St p ps q' w' ∧
      ((∀ L : Fin g →₀ ℕ, ‖coeff (p • L) w'.val‖ < ‖w'‖) ∨ ‖w'‖ < ‖(p : K)‖) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hwp := norm_prime_pow_le_of_not_pth_power p hp0 hNP hst
  have hwpos := a_pos p hp0 hNP hst
  have hw1 : ‖w‖ < 1 := hst.2.2.2.1
  set t0 := ‖w‖ ^ ((p : ℝ)⁻¹) with ht0
  have ht0p : t0 ^ p = ‖w‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hp.ne_zero
  have ht0pos : 0 < t0 := Real.rpow_pos_of_pos hwpos _
  have ht01 : t0 < 1 := (pow_lt_one_iff_of_nonneg ht0pos.le hp.ne_zero).mp (ht0p ▸ hw1)
  set ep := ‖(p : K)‖ * t0 with hepdef
  have hep : 0 < ep := mul_pos hp0 ht0pos
  obtain ⟨q₁, w₁, e, h1, hq0, hq1, hw0, hw1n, hw1e, he⟩ := a_step p w hst.2.2.1 hw1 hwp hep
  refine ⟨q * q₁, w₁, a_St_step p hst h1 hq0 hq1 hw0 hw1n, ?_⟩
  set s := ‖a_b p w ep‖
  have hs : s ≤ t0 := (pow_le_pow_iff_left₀ (norm_nonneg _) ht0pos.le hp.ne_zero).mp
    ((a_b_pow_le p w ep).trans ht0p.ge)
  have hpsep : ‖(p : K)‖ * s ≤ ep := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hps2 : ‖(p : K)‖ * s ^ 2 ≤ ep := by
    refine le_trans ?_ hpsep
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hs.trans ht01.le)
  set D := a_D p w ep
  have hcw : ∀ I, coeff I w₁.val = coeff I D.val + coeff I e.val := fun I => by
    rw [hw1e, a_coeff_add]
  have hsplit : ∀ I, coeff I D.val = coeff I w.val + (coeff I D.val - coeff I w.val) :=
    fun I => by ring
  by_cases hA : ∃ I : Fin g →₀ ℕ, (∀ L : Fin g →₀ ℕ, I ≠ p • L) ∧ ep < ‖coeff I w.val‖
  · left
    obtain ⟨I, hIg, hIb⟩ := hA
    have hfin := a_fin w.val w.restricted hep
    obtain ⟨I0, hI0, hmax⟩ := Finset.exists_max_image
      (hfin.toFinset.filter (fun I => ∀ L : Fin g →₀ ℕ, I ≠ p • L))
      (fun I => ‖coeff I w.val‖) ⟨I, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hIb, hIg⟩⟩
    obtain ⟨hI0b, hI0g⟩ := Finset.mem_filter.mp hI0
    have hM : ep < ‖coeff I0 w.val‖ := hfin.mem_toFinset.mp hI0b
    set M := ‖coeff I0 w.val‖
    have hMall : ∀ K', (∀ L : Fin g →₀ ℕ, K' ≠ p • L) → ‖coeff K' w.val‖ ≤ M := by
      intro K' hK
      by_cases hk : ep < ‖coeff K' w.val‖
      · exact hmax K' (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hk, hK⟩)
      · exact (not_lt.mp hk).trans hM.le
    have hDM : ‖D‖ ≤ M := a_norm_le _ (hep.le.trans hM.le) fun K' => by
      by_cases hK : ∃ L, K' = p • L
      · obtain ⟨L, rfl⟩ := hK
        exact (a_D_bad p w hep L).1.trans (max_le hM.le (hpsep.trans hM.le))
      · push Not at hK
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hMall K' hK) ((a_D_good p w ep hK).trans (hpsep.trans hM.le)))
    have heM : ‖e‖ < M := he.trans_lt (max_lt (hps2.trans_lt hM) (by
      calc ‖w‖ * ‖D‖ ≤ ‖w‖ * M := mul_le_mul_of_nonneg_left hDM (norm_nonneg _)
        _ < 1 * M := mul_lt_mul_of_pos_right hw1 (hep.trans hM)
        _ = M := one_mul M))
    have hD0 : ‖coeff I0 D.val‖ = M := by
      have hd : ‖coeff I0 D.val - coeff I0 w.val‖ < M := (a_D_good p w ep hI0g).trans_lt
        (hpsep.trans_lt hM)
      rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd.ne', max_eq_left hd.le]
    have hW : ‖coeff I0 w₁.val‖ = M := by
      have he0 : ‖coeff I0 e.val‖ < M := (a_coeff_le e I0).trans_lt heM
      rw [hcw, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hD0 ▸ he0.ne'), hD0,
        max_eq_left he0.le]
    intro L
    refine lt_of_lt_of_le ?_ (hW ▸ a_coeff_le w₁ I0)
    rw [hcw]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((a_coeff_le e _).trans_lt heM))
    exact (a_D_bad p w hep L).1.trans_lt (max_lt hM (hpsep.trans_lt hM))
  · right
    push Not at hA
    have hDe : ‖D‖ ≤ ep := a_norm_le _ hep.le fun K' => by
      by_cases hK : ∃ L, K' = p • L
      · obtain ⟨L, rfl⟩ := hK
        exact (a_D_bad p w hep L).1.trans (max_le le_rfl hpsep)
      · push Not at hK
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hA K' hK) ((a_D_good p w ep hK).trans hpsep))
    have hee : ‖e‖ ≤ ep := he.trans (max_le hps2 (by
      calc ‖w‖ * ‖D‖ ≤ 1 * ep := mul_le_mul hw1.le hDe (norm_nonneg _) zero_le_one
        _ = ep := one_mul ep))
    rw [hw1e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hDe.trans_lt ?_) (hee.trans_lt ?_)) <;>
    · calc ep = ‖(p : K)‖ * t0 := rfl
        _ < ‖(p : K)‖ * 1 := mul_lt_mul_of_pos_left ht01 hp0
        _ = ‖(p : K)‖ := mul_one _

end

end AbsoluteGrothendieck.UltrametricPolydiscs
