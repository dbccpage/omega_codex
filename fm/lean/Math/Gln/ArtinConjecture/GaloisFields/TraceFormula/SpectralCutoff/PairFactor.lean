import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.WeightBound
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.PairFactorDenominator
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.ProductIntegral
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

set_option maxHeartbeats 800000 in
theorem weight_bound_on_line (R : ℕ) (hR : 1 ≤ R) (i : ArtinGalois.PW.Fam Tw) (κ Kw Ke Kb CA C4 : ℝ) (hκ : 0 < κ) (hKe : 0 ≤ Ke) (hKb : 0 < Kb)
    (hWt : ∀ (π : (ArtinGalois.PW.base T).Form) (s : ℂ), (ArtinGalois.PW.base T).rank π ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 →
      ‖eps Tw i π s * gam Tw π s‖ ≤ Kw * max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π)
        (((ArtinGalois.PW.base T).cond π * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * s.re)))
    (hA42 : ∀ (c : ℤˣ) (π : (ArtinGalois.PW.base T).Form), (ArtinGalois.PW.base T).rank π ≤ R → ∀ z : ℂ,
      -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re → z.re ≤ 1 →
      ‖AsC (W0 T Tw n gc) c π (z / 2)‖ ≤ Ke * ‖z + 1‖ * ((ArtinGalois.PW.base T).cond π * (1 + ‖z‖)) ^ (CA * max (-z.re) 0 + 1))
    (hbr : ∀ π π' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π ≤ R → (ArtinGalois.PW.base T).rank π' ≤ R → ∀ t : ℝ,
      Kb * ((ArtinGalois.PW.base T).cond π * (ArtinGalois.PW.base T).cond π' * (1 + |t|)) ^ (-C4) ≤ ‖(W0 T Tw n gc).DD π π' (t * I)‖)
    (hstar : ∀ π, (ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm π) = (ArtinGalois.PW.base T).rank π ∧
      (ArtinGalois.PW.base T).cond (ArtinGalois.PW.conjugateDualForm π) = (ArtinGalois.PW.base T).cond π)
    (hc1 : ∀ π, 1 ≤ (ArtinGalois.PW.base T).cond π)
    (π : (ArtinGalois.PW.base T).Form) (hπ : (ArtinGalois.PW.base T).rank π ≤ R) (t : ℝ) :
    ‖om T Tw n gc i π ((th R / 20 : ℝ) + t * I)‖ ≤
      (|Kw| * Ke ^ 2 * Kb⁻¹ * (th R / 20)⁻¹ ^ 2 * 3 ^ (κ * Tw.N * (th R / 20))) *
        (3 * ((ArtinGalois.PW.base T).cond π * (1 + |t|))) ^ (|CA| * (2 * (th R / 20)) + 1 + 3 + 2 * |C4|) *
        (3 * ((ArtinGalois.PW.base T).cond π * (1 + |t|))) ^ (-(κ * Tw.N * (th R / 20))) := by
  set y := th R / 20 with hy
  have hth : 0 < th R := by unfold th; positivity
  have hth1 : th R ≤ 1 / 2 := by
    unfold th
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 4 := by rw [hy]; linarith
  set s : ℂ := (y : ℂ) + t * I with hs
  have hsre : s.re = y := by simp [hs]
  set c := (ArtinGalois.PW.base T).cond π with hc
  have hq : 0 ≤ κ * Tw.N * y := by positivity
  have hW : ‖eps Tw i π s * gam Tw π s‖ ≤ |Kw| * (c * (1 + ‖s‖)) ^ (-(κ * Tw.N * y)) := by
    refine (hWt π s hπ (by rw [hsre]; linarith) (by rw [hsre, hy]; linarith)).trans ?_
    rw [hsre]
    have hb1 : 1 ≤ c * (1 + ‖s‖) := by nlinarith [norm_nonneg s, hc1 π]
    have hbk : 0 < (c * (1 + ‖s‖)) ^ κ := Real.rpow_pos_of_pos (by linarith) _
    have hmx : (c * (1 + ‖s‖)) ^ κ ≤ max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π) ((c * (1 + ‖s‖)) ^ κ) := le_max_right _ _
    have h1 : max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π) ((c * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * y)) ≤
        ((c * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * y)) :=
      Real.rpow_le_rpow_of_nonpos hbk hmx (by have : (0:ℝ) ≤ Tw.N := by positivity
                                              nlinarith)
    have h2 : ((c * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * y)) = (c * (1 + ‖s‖)) ^ (-(κ * Tw.N * y)) := by
      rw [← Real.rpow_mul (by linarith)]; ring_nf
    have h0 : 0 ≤ max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π) ((c * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * y)) :=
      Real.rpow_nonneg (le_trans hbk.le hmx) _
    calc Kw * max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π) ((c * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * y))
        ≤ |Kw| * max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π) ((c * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * y)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |Kw| * (c * (1 + ‖s‖)) ^ (-(κ * Tw.N * y)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hthR : th R = 1 / ((R : ℝ) ^ 2 + 1) := rfl
  have e1 : (-2 * s).re = -(2 * y) := by rw [hs]; simp
  have e2 : (2 * s).re = 2 * y := by rw [hs]; simp
  have key1 : -1 / ((R : ℝ) ^ 2 + 1) ≤ -(2 * y) := by
    rw [show (-1 : ℝ) / ((R : ℝ) ^ 2 + 1) = -th R by rw [hthR]; ring, hy]; linarith
  have key2 : -1 / ((R : ℝ) ^ 2 + 1) ≤ 2 * y := by
    have : 0 < 1 / ((R : ℝ) ^ 2 + 1) := by positivity
    rw [neg_div]; linarith
  have hA1 : ‖AsC (W0 T Tw n gc) 1 (ArtinGalois.PW.conjugateDualForm π) (-s)‖ ≤
      Ke * ‖-2 * s + 1‖ * (c * (1 + ‖-2 * s‖)) ^ (CA * (2 * y) + 1) := by
    have h := hA42 1 (ArtinGalois.PW.conjugateDualForm π) (by rw [(hstar π).1]; exact hπ) (-2 * s)
      (by rw [e1]; exact key1) (by rw [e1]; linarith)
    rw [show -2 * s / 2 = -s by ring, (hstar π).2, e1, show max (-(-(2 * y))) 0 = 2 * y by
      rw [neg_neg]; exact max_eq_left (by linarith)] at h
    exact h
  have hA2 : ‖AsC (W0 T Tw n gc) (-1) π s‖ ≤ Ke * ‖2 * s + 1‖ * (c * (1 + ‖2 * s‖)) ^ ((1 : ℝ)) := by
    have h := hA42 (-1) π hπ (2 * s) (by rw [e2]; exact key2) (by rw [e2]; linarith)
    rw [show 2 * s / 2 = s by ring, e2, show CA * max (-(2 * y)) 0 + 1 = 1 by
      rw [max_eq_right (by linarith)]; ring] at h
    exact h
  have hR0 : Kb * (c * c * (1 + |(0 : ℝ)|)) ^ (-C4) ≤ (W0 T Tw n gc).Res π := by
    have := hbr π π hπ hπ 0
    simpa [TowerWithFamilies.Res] using this
  exact weight_le_conductor_power y t c _ _ _ _ hy0 hy1 (κ * Tw.N * y) |Kw| Ke Kb CA C4 hq (abs_nonneg _) hKe hKb (hc1 π)
    hW hA1 hA2 hR0
end

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

set_option maxHeartbeats 800000 in
theorem pair_factor_bound_on_line (R : ℕ) (hR : 1 ≤ R) (CL KL Kb C4 : ℝ) (hKb : 0 < Kb)
    (hL1 : ∀ π π' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π ≤ R → (ArtinGalois.PW.base T).rank π' ≤ R →
      ∃ g, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖g z‖ ≤ KL * ((ArtinGalois.PW.base T).cond π * (ArtinGalois.PW.base T).cond π' * (2 + ‖z‖)) ^ (CL * 1))
    (hbr : ∀ π π' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π ≤ R → (ArtinGalois.PW.base T).rank π' ≤ R → ∀ t : ℝ,
      Kb * ((ArtinGalois.PW.base T).cond π * (ArtinGalois.PW.base T).cond π' * (1 + |t|)) ^ (-C4) ≤ ‖(W0 T Tw n gc).DD π π' (t * I)‖)
    (hstar : ∀ π, (ArtinGalois.PW.base T).rank ((ArtinGalois.PW.base T).star π) = (ArtinGalois.PW.base T).rank π ∧
      (ArtinGalois.PW.base T).cond ((ArtinGalois.PW.base T).star π) = (ArtinGalois.PW.base T).cond π)
    (hrk : ∀ π, 1 ≤ (ArtinGalois.PW.base T).rank π ∧ 1 ≤ (ArtinGalois.PW.base T).cond π)
    (π π' : (ArtinGalois.PW.base T).Form) (hπ : (ArtinGalois.PW.base T).rank π ≤ R) (hπ' : (ArtinGalois.PW.base T).rank π' ≤ R) (t t' : ℝ) :
    ‖(W0 T Tw n gc).pf 0 (π, (th R / 20 : ℝ) + t * I) (π', (th R / 20 : ℝ) + t' * I)‖ ≤
      ((|KL| * (1 + (2 * (th R / 20))⁻¹)) ^ 2 * Kb⁻¹ ^ 2) *
        ((3 * ((ArtinGalois.PW.base T).cond π * (1 + |t|))) * (3 * ((ArtinGalois.PW.base T).cond π' * (1 + |t'|)))) ^
          (2 * |CL| + 2 * |C4|) := by
  set y := th R / 20 with hy
  have hth : 0 < th R := by unfold th; positivity
  have hthR : th R = 1 / ((R : ℝ) ^ 2 + 1) := rfl
  have hth1 : th R ≤ 1 / 2 := by
    rw [hthR, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  have hy0 : 0 < y := by rw [hy]; positivity
  set s : ℂ := (y : ℂ) + t * I with hs
  set s' : ℂ := (y : ℂ) + t' * I with hs'
  set c := (ArtinGalois.PW.base T).cond π with hc
  set c' := (ArtinGalois.PW.base T).cond π' with hc'
  have hc1 : 1 ≤ c := (hrk π).2
  have hc1' : 1 ≤ c' := (hrk π').2
  set V := (3 * (c * (1 + |t|))) * (3 * (c' * (1 + |t'|))) with hV
  have hsn : ‖s‖ ≤ y + |t| := by
    calc ‖s‖ ≤ ‖(y : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = y + |t| := by simp [Complex.norm_real, abs_of_pos hy0]
  have hsn' : ‖s'‖ ≤ y + |t'| := by
    calc ‖s'‖ ≤ ‖(y : ℂ)‖ + ‖(t' : ℂ) * I‖ := norm_add_le _ _
      _ = y + |t'| := by simp [Complex.norm_real, abs_of_pos hy0]
  have hyq : y ≤ 1 / 4 := by rw [hy]; linarith
  have hVb : ∀ w : ℂ, ‖w‖ ≤ ‖s‖ + ‖s'‖ → c * c' * (2 + ‖w‖) ≤ V := by
    intro w hw
    rw [hV]
    have ht := abs_nonneg t
    have ht' := abs_nonneg t'
    have h2 : 2 + ‖w‖ ≤ 9 * ((1 + |t|) * (1 + |t'|)) := by nlinarith
    have hcc : 0 ≤ c * c' := by positivity
    calc c * c' * (2 + ‖w‖) ≤ c * c' * (9 * ((1 + |t|) * (1 + |t'|))) := mul_le_mul_of_nonneg_left h2 hcc
      _ = _ := by ring
  have hVd : ∀ u : ℝ, |u| ≤ |t| + |t'| → c * c' * (1 + |u|) ≤ V := by
    intro u hu
    rw [hV]
    have ht := abs_nonneg t
    have ht' := abs_nonneg t'
    have h2 : 1 + |u| ≤ 9 * ((1 + |t|) * (1 + |t'|)) := by nlinarith
    have hcc : 0 ≤ c * c' := by positivity
    calc c * c' * (1 + |u|) ≤ c * c' * (9 * ((1 + |t|) * (1 + |t'|))) := mul_le_mul_of_nonneg_left h2 hcc
      _ = _ := by ring
  have hre1 : (0 - s - s').re = -(2 * y) := by rw [hs, hs']; simp; ring
  have hre2 : (0 + s + s').re = 2 * y := by rw [hs, hs']; simp; ring
  have hzR : -2 / ((R : ℝ) ^ 2 + 1) < -(2 * y) := by
    rw [show (-2 : ℝ) / ((R : ℝ) ^ 2 + 1) = -(2 * th R) by rw [hthR]; ring, hy]; linarith
  have hzR' : -2 / ((R : ℝ) ^ 2 + 1) < 2 * y := by
    have : 0 < 2 / ((R : ℝ) ^ 2 + 1) := by positivity
    rw [neg_div]; linarith
  have hδ1 : 2 * y ≤ ‖0 - s - s'‖ := by
    have := Complex.abs_re_le_norm (0 - s - s'); rw [hre1, abs_neg, abs_of_pos (by linarith)] at this; exact this
  have hδ2 : 2 * y ≤ ‖0 + s + s'‖ := by
    have := Complex.abs_re_le_norm (0 + s + s'); rw [hre2, abs_of_pos (by linarith)] at this; exact this
  have hn1 : ‖0 - s - s'‖ ≤ ‖s‖ + ‖s'‖ := by
    rw [zero_sub, ← neg_add']; rw [norm_neg]; exact norm_add_le _ _
  have hn2 : ‖0 + s + s'‖ ≤ ‖s‖ + ‖s'‖ := by rw [zero_add]; exact norm_add_le _ _
  have hstarπ := hstar π
  have hstarπ' := hstar π'
  obtain ⟨g1, hg1, hgb1⟩ := hL1 ((ArtinGalois.PW.base T).star π) π' (by rw [hstarπ.1]; exact hπ) hπ'
  obtain ⟨g2, hg2, hgb2⟩ := hL1 π ((ArtinGalois.PW.base T).star π') hπ (by rw [hstarπ'.1]; exact hπ')
  have N1 := num_le T Tw n gc R _ _ ⟨by rw [hstarπ.1]; exact hπ, hπ'⟩
    ⟨by rw [hstarπ.1]; exact (hrk π).1, (hrk π').1⟩ g1 hg1 KL CL hgb1 (0 - s - s')
    (by rw [hre1]; exact hzR) (by rw [hre1, abs_neg, abs_of_pos (by linarith)]; linarith) (2 * y) (by linarith) hδ1 V
    (by rw [hstarπ.2]; exact hVb _ hn1) ⟨by rw [hstarπ.2]; exact hc1, hc1'⟩
  have N2 := num_le T Tw n gc R _ _ ⟨hπ, by rw [hstarπ'.1]; exact hπ'⟩
    ⟨(hrk π).1, by rw [hstarπ'.1]; exact (hrk π').1⟩ g2 hg2 KL CL hgb2 (0 + s + s')
    (by rw [hre2]; exact hzR') (by rw [hre2, abs_of_pos (by linarith)]; linarith) (2 * y) (by linarith) hδ2 V
    (by rw [hstarπ'.2]; exact hVb _ hn2) ⟨hc1, by rw [hstarπ'.2]; exact hc1'⟩
  have e3 : (0 : ℂ) + s - s' = ((t - t' : ℝ) : ℂ) * I := by rw [hs, hs']; push_cast; ring
  have e4 : (0 : ℂ) + s' - s = ((t' - t : ℝ) : ℂ) * I := by rw [hs, hs']; push_cast; ring
  have D1 := den_le T Tw n gc π π' (t - t') Kb C4 hKb (hbr π π' hπ hπ' (t - t')) V
    (hVd _ (by have := abs_sub t t'; linarith)) ⟨hc1, hc1'⟩
  have D2 := den_le T Tw n gc π' π (t' - t) Kb C4 hKb (hbr π' π hπ' hπ (t' - t)) V
    (by have h := hVd (t' - t) (by have := abs_sub t' t; linarith); rw [mul_comm c' c]; exact h) ⟨hc1', hc1⟩
  unfold TowerWithFamilies.pf
  rw [e3, e4, norm_mul, norm_mul, norm_mul]
  have hf1 : 1 ≤ 3 * (c * (1 + |t|)) := by nlinarith [abs_nonneg t]
  have hf2 : 1 ≤ 3 * (c' * (1 + |t'|)) := by nlinarith [abs_nonneg t']
  have hV1 : 1 ≤ V := by rw [hV]; exact one_le_mul_of_one_le_of_one_le hf1 hf2
  have hV0 : 0 ≤ V := by linarith
  have hM : 0 ≤ |KL| * (1 + (2 * y)⁻¹) := by positivity
  calc ‖(W0 T Tw n gc).DL ((ArtinGalois.PW.base T).star π) π' (0 - s - s')‖ *
        ‖(W0 T Tw n gc).DL π ((ArtinGalois.PW.base T).star π') (0 + s + s')‖ *
        ‖((W0 T Tw n gc).DL π π' (((t - t' : ℝ) : ℂ) * I))⁻¹‖ *
        ‖((W0 T Tw n gc).DL π' π (((t' - t : ℝ) : ℂ) * I))⁻¹‖
      ≤ (|KL| * (1 + (2 * y)⁻¹) * V ^ |CL|) * (|KL| * (1 + (2 * y)⁻¹) * V ^ |CL|) *
          (Kb⁻¹ * V ^ |C4|) * (Kb⁻¹ * V ^ |C4|) := by
        gcongr
    _ = _ := by
        rw [show 2 * |CL| + 2 * |C4| = |CL| + |CL| + |C4| + |C4| by ring,
          Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
        ring
end
end ArtinGaloisProofs.a12_fin5z
