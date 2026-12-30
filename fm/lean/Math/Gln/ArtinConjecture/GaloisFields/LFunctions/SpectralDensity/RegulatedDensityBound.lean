import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.DensityHolomorphy
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} {W : TowerWithFamilies B} {m : ℕ} {π : Fin m → B.Form}

theorem re_dg_and_norm_dg_bounds (x : ℝ) (t : Fin m → ℝ) (a : Fin m) (hx : 0 ≤ x) :
    (dg (x : ℂ) t a).re = x ∧ ‖dg (x : ℂ) t a‖ ≤ x + |t a| ∧ x ≤ ‖dg (x : ℂ) t a‖ := by
  refine ⟨by simp [dg], ?_, ?_⟩
  · unfold dg
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hx]
  · have := Complex.abs_re_le_norm (dg (x : ℂ) t a)
    have hre : (dg (x : ℂ) t a).re = x := by simp [dg]
    rw [hre, abs_of_nonneg hx] at this; exact this

set_option maxHeartbeats 800000 in
theorem strip_bound (e : Fin m → ℂ → ℂ) (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) (g : Fin m → ℂ → ℂ)
    (σ M : ℝ) (hσ0 : 0 < σ) (hσM : σ ≤ M) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (Ke : ℝ) (hKe : ∀ a (u : ℂ), 0 ≤ u.re → u.re ≤ M → ‖e a u‖ ≤ Ke)
    (Km : ℝ) (hKm : ∀ (t : Fin m → ℝ) (w : ℂ), 0 ≤ w.re → w.re ≤ M → ‖ContinuedMean W ϑ i f π (dg w t)‖ ≤ Km)
    (Cg Ng : ℝ) (hNg : 0 ≤ Ng) (hgb : ∀ a (u : ℂ), -1 ≤ u.re → u.re ≤ M → ‖g a u‖ ≤ Cg * (1 + ‖u‖) ^ Ng)
    (CA : ℝ) (hAb : ∀ a (u : ℂ), 0 ≤ u.re → ‖AsC W (-1) (π a) u‖ ≤ CA * Real.exp (‖u‖ ^ (3 / 2 : ℝ)))
    (C1 N1 : ℝ) (hN1 : 0 ≤ N1)
    (hD1 : ∀ a b (z : ℂ), -2 * M ≤ z.re → z.re ≤ -2 * σ → ‖ContinuedRankinSelbergFunction W (B.star (π a)) (π b) z‖ ≤ C1 * (1 + ‖z‖) ^ N1)
    (C2 N2 : ℝ) (hN2 : 0 ≤ N2)
    (hD2 : ∀ a b (z : ℂ), 2 * σ ≤ z.re → z.re ≤ 2 * M → ‖ContinuedRankinSelbergFunction W (π a) (B.star (π b)) z‖ ≤ C2 * (1 + ‖z‖) ^ N2)
    (C3 N3 : ℝ) (hN3 : 0 ≤ N3) (hD3 : ∀ a b (s : ℝ), ‖(ContinuedRankinSelbergFunction W (π a) (π b) (s * I))⁻¹‖ ≤ C3 * (1 + |s|) ^ N3) :
    ∃ C, ∀ x ∈ Icc σ M, ∀ t : Fin m → ℝ,
      ‖Phi W π e ϑ i f (dg x t) * exp (δ * ∑ a, (dg x t a) ^ 2) * rhoP W π g (dg x t)‖ ≤
        C * ∏ a, Real.exp (-(δ / 2) * t a ^ 2) := by
  set Ke' := max Ke 0
  set Km' := max Km 0
  set Cg' := max Cg 0
  set CA' := max CA 0
  set C1' := max C1 0
  set C2' := max C2 0
  set C3' := max C3 0
  have hM0 : 0 ≤ M := by linarith
  set Ep := N1 + N2 + 2 * N3
  set Bp := C1' * C2' * (C3' * C3') * (1 + 2 * M) ^ (N1 + N2)
  obtain ⟨Cx, hCx0, hCx⟩ := poly_exp_mul_gaussian_le δ M (Ng + Ep * (m : ℝ) ^ 2) hδ0 hM0 (by positivity)
  set S : Fin m → ℝ := fun a => Cg' * (1 + M) ^ Ng / σ * (CA' / σ) / ‖((W.Res (π a) : ℝ) : ℂ)‖
  refine ⟨Ke' ^ m * Km' * Real.exp (m * M ^ 2) * (∏ a, S a) * (max 1 Bp) ^ (m * m) * Cx ^ m, fun x hx t => ?_⟩
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hdf := fun a => re_dg_and_norm_dg_bounds (m := m) x t a hx0
  set v := dg (x : ℂ) t
  have hvn : ∀ a, ‖v a‖ ≤ M + |t a| := fun a => by linarith [(hdf a).2.1, hx.2]
  have ha : ‖Phi W π e ϑ i f v‖ ≤ Ke' ^ m * Km' := by
    unfold Phi
    rw [norm_mul, norm_prod]
    have h1 : ∏ a, ‖e a (v a)‖ ≤ Ke' ^ m := by
      calc ∏ a, ‖e a (v a)‖ ≤ ∏ _a : Fin m, Ke' :=
            Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ =>
              le_trans (hKe a _ (by rw [(hdf a).1]; exact hx0) (by rw [(hdf a).1]; exact hx.2)) (le_max_left _ _)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ‖ContinuedMean W ϑ i f π v‖ ≤ Km' := le_trans (hKm t x (by simpa using hx0) (by simpa using hx.2)) (le_max_left _ _)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hb : ‖exp (δ * ∑ a, (v a) ^ 2)‖ ≤ Real.exp (m * M ^ 2) * ∏ a, Real.exp (-δ * t a ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hre : (δ * ∑ a, (v a) ^ 2 : ℂ).re = ∑ a, δ * (x ^ 2 - t a ^ 2) := by
      rw [show (δ : ℂ) * ∑ a, (v a) ^ 2 = ((δ : ℝ) : ℂ) * ∑ a, (v a) ^ 2 from rfl, Complex.re_ofReal_mul, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [v, dg, sq]
    rw [hre]
    have : ∀ a, δ * (x ^ 2 - t a ^ 2) ≤ M ^ 2 + -δ * t a ^ 2 := fun a => by
      have : x ^ 2 ≤ M ^ 2 := by nlinarith [hx.2]
      nlinarith [sq_nonneg (t a)]
    calc ∑ a, δ * (x ^ 2 - t a ^ 2) ≤ ∑ a, (M ^ 2 + -δ * t a ^ 2) := Finset.sum_le_sum fun a _ => this a
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : ∀ a, ‖g a (v a) / v a * (AsC W (-1) (π a) (v a) / v a) / (W.Res (π a) : ℂ)‖ ≤
      S a * ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ))) := by
    intro a
    have hσv : σ ≤ ‖v a‖ := le_trans hx.1 (hdf a).2.2
    have hre := (hdf a).1
    have hg1 : ‖g a (v a)‖ ≤ Cg' * (1 + M) ^ Ng * (1 + |t a|) ^ Ng := by
      refine le_trans (hgb a _ (by rw [hre]; linarith) (by rw [hre]; exact hx.2)) ?_
      rw [mul_assoc, ← Real.mul_rpow (by linarith) (by positivity)]
      refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) ?_ hNg) (by positivity) (le_max_right _ _)
      nlinarith [hvn a, abs_nonneg (t a)]
    have hA1 : ‖AsC W (-1) (π a) (v a)‖ ≤ CA' * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)) := by
      refine le_trans (hAb a _ (by rw [hre]; exact hx0)) (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
        (by positivity) (le_max_right _ _))
      exact Real.rpow_le_rpow (norm_nonneg _) (hvn a) (by norm_num)
    rw [norm_div, norm_mul, norm_div, norm_div]
    have hv0 : 0 < ‖v a‖ := by linarith
    calc ‖g a (v a)‖ / ‖v a‖ * (‖AsC W (-1) (π a) (v a)‖ / ‖v a‖) / ‖(W.Res (π a) : ℂ)‖
        ≤ (Cg' * (1 + M) ^ Ng * (1 + |t a|) ^ Ng) / σ * (CA' * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)) / σ) /
            ‖(W.Res (π a) : ℂ)‖ := by
          gcongr
      _ = _ := by simp only [S]; ring
  have hd : ‖∏ a, ∏ b, if a < b then pfE W (π a, v a) (π b, v b) else 1‖ ≤
      (max 1 Bp) ^ (m * m) * ∏ a, (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2) := by
    refine norm_prod_pairs_le m le_rfl (fun a => 1 + |t a|) (fun a => by linarith [abs_nonneg (t a)]) _ Bp Ep (by positivity)
      fun a b _ => ?_
    simp only [v]
    rw [pairFactor_diagonalPoint_eq, norm_mul, norm_mul, norm_mul]
    set ya := 1 + |t a|
    set yb := 1 + |t b|
    have hya : 1 ≤ ya := by linarith [abs_nonneg (t a)]
    have hyb : 1 ≤ yb := by linarith [abs_nonneg (t b)]
    have hz : ∀ z : ℂ, ‖z‖ ≤ 2 * M + |t a| + |t b| → 1 + ‖z‖ ≤ (1 + 2 * M) * (ya * yb) := fun z hz => by
      nlinarith [abs_nonneg (t a), abs_nonneg (t b), mul_nonneg (abs_nonneg (t a)) (abs_nonneg (t b))]
    have hn1 : ‖-(2 * (x : ℂ)) - ((t a + t b : ℝ) : ℂ) * I‖ ≤ 2 * M + |t a| + |t b| := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hx0, (by simp : ‖(2 : ℂ)‖ = 2)]
      nlinarith [hx.2, abs_add_le (t a) (t b)]
    have hn2 : ‖2 * (x : ℂ) + ((t a + t b : ℝ) : ℂ) * I‖ ≤ 2 * M + |t a| + |t b| := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hx0, (by simp : ‖(2 : ℂ)‖ = 2)]
      nlinarith [hx.2, abs_add_le (t a) (t b)]
    have hr1 : (-(2 * (x : ℂ)) - ((t a + t b : ℝ) : ℂ) * I).re = -(2 * x) := by simp
    have hr2 : (2 * (x : ℂ) + ((t a + t b : ℝ) : ℂ) * I).re = 2 * x := by simp
    have f1 := hD1 a b _ (by rw [hr1]; linarith [hx.2]) (by rw [hr1]; linarith [hx.1])
    have f2 := hD2 a b _ (by rw [hr2]; linarith [hx.1]) (by rw [hr2]; linarith [hx.2])
    have f3 := hD3 a b (t a - t b)
    have f4 := hD3 b a (t b - t a)
    have hs1 : 1 + |t a - t b| ≤ ya * yb := by nlinarith [abs_sub (t a) (t b), abs_nonneg (t a), abs_nonneg (t b)]
    have hs2 : 1 + |t b - t a| ≤ ya * yb := by rw [abs_sub_comm]; exact hs1
    have g1 : ‖ContinuedRankinSelbergFunction W (B.star (π a)) (π b) (-(2 * (x : ℂ)) - ((t a + t b : ℝ) : ℂ) * I)‖ ≤
        C1' * ((1 + 2 * M) ^ N1 * (ya * yb) ^ N1) := by
      refine le_trans f1 (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (hz _ hn1) hN1
    have g2 : ‖ContinuedRankinSelbergFunction W (π a) (B.star (π b)) (2 * (x : ℂ) + ((t a + t b : ℝ) : ℂ) * I)‖ ≤
        C2' * ((1 + 2 * M) ^ N2 * (ya * yb) ^ N2) := by
      refine le_trans f2 (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (hz _ hn2) hN2
    have g3 : ‖(ContinuedRankinSelbergFunction W (π a) (π b) (((t a - t b : ℝ) : ℂ) * I))⁻¹‖ ≤ C3' * (ya * yb) ^ N3 :=
      le_trans f3 (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hs1 hN3) (by positivity) (le_max_right _ _))
    have g4 : ‖(ContinuedRankinSelbergFunction W (π b) (π a) (((t b - t a : ℝ) : ℂ) * I))⁻¹‖ ≤ C3' * (ya * yb) ^ N3 :=
      le_trans f4 (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hs2 hN3) (by positivity) (le_max_right _ _))
    have hY : 0 < ya * yb := by positivity
    calc _ ≤ C1' * ((1 + 2 * M) ^ N1 * (ya * yb) ^ N1) * (C2' * ((1 + 2 * M) ^ N2 * (ya * yb) ^ N2)) *
          (C3' * (ya * yb) ^ N3) * (C3' * (ya * yb) ^ N3) := by
          gcongr
      _ = Bp * (ya * yb) ^ Ep := by
          simp only [Bp, Ep]
          rw [Real.rpow_add (by linarith), Real.rpow_add hY, Real.rpow_add hY,
            show 2 * N3 = N3 + N3 by ring, Real.rpow_add hY]
          ring
  have hS : 0 ≤ ∏ a, S a := Finset.prod_nonneg fun a _ => by simp only [S]; positivity
  have hrho : ‖rhoP W π g v‖ ≤ (∏ a, S a) * (max 1 Bp) ^ (m * m) *
      ∏ a, ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)) * (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2)) := by
    unfold rhoP
    rw [norm_mul, norm_prod]
    have h1 : ∏ a, ‖g a (v a) / v a * (AsC W (-1) (π a) (v a) / v a) / (W.Res (π a) : ℂ)‖ ≤
        (∏ a, S a) * ∏ a, ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hc a
    calc (∏ a, ‖g a (v a) / v a * (AsC W (-1) (π a) (v a) / v a) / (W.Res (π a) : ℂ)‖) *
          ‖∏ a, ∏ b, if a < b then pfE W (π a, v a) (π b, v b) else 1‖
        ≤ ((∏ a, S a) * ∏ a, ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)))) *
            ((max 1 Bp) ^ (m * m) * ∏ a, (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2)) :=
          mul_le_mul h1 hd (norm_nonneg _) (mul_nonneg hS (Finset.prod_nonneg fun a _ => by positivity))
      _ = _ := by
          rw [Finset.prod_mul_distrib (f := fun a => (1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)))
            (g := fun a => (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2))]
          ring
  have hfin : (∏ a, ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)) * (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2))) *
      ∏ a, Real.exp (-δ * t a ^ 2) ≤ Cx ^ m * ∏ a, Real.exp (-(δ / 2) * t a ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ a, ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)) * (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2) *
          Real.exp (-δ * t a ^ 2)) ≤ ∏ a, (Cx * Real.exp (-(δ / 2) * t a ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => le_trans (le_of_eq ?_) (hCx (t a))
          rw [Real.rpow_add (by positivity)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [norm_mul, norm_mul]
  calc ‖Phi W π e ϑ i f v‖ * ‖exp (δ * ∑ a, (v a) ^ 2)‖ * ‖rhoP W π g v‖
      ≤ (Ke' ^ m * Km') * (Real.exp (m * M ^ 2) * ∏ a, Real.exp (-δ * t a ^ 2)) *
          ((∏ a, S a) * (max 1 Bp) ^ (m * m) *
            ∏ a, ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)) * (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2))) :=
        mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (by positivity)) hrho (norm_nonneg _) (by positivity)
    _ = Ke' ^ m * Km' * Real.exp (m * M ^ 2) * (∏ a, S a) * (max 1 Bp) ^ (m * m) *
          ((∏ a, ((1 + |t a|) ^ Ng * Real.exp ((M + |t a|) ^ (3 / 2 : ℝ)) * (1 + |t a|) ^ (Ep * (m : ℝ) ^ 2))) *
            ∏ a, Real.exp (-δ * t a ^ 2)) := by ring
    _ ≤ Ke' ^ m * Km' * Real.exp (m * M ^ 2) * (∏ a, S a) * (max 1 Bp) ^ (m * m) *
          (Cx ^ m * ∏ a, Real.exp (-(δ / 2) * t a ^ 2)) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end ArtinGaloisProofs.a12_s4
