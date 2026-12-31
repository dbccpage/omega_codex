import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.RegulatedDensityBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} {W : TowerWithFamilies B} {m : ℕ} {π : Fin m → B.Form}

set_option maxHeartbeats 800000 in
theorem regulated_line_shift (e : Fin m → ℂ → ℂ) (he : ∀ a, Differentiable ℂ (e a)) (ϑ : ℝ) (hϑ : 0 < ϑ) (i : W.Fam)
    (f : W.K → ℂ) (hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G) (g : Fin m → ℂ → ℂ) (M' : ℝ)
    (hgd : ∀ a, DifferentiableOn ℂ (g a) {u | -2 < u.re ∧ u.re < M'})
    (hAs : ∀ a, IsAs W (-1) (π a) (AsC W (-1) (π a)))
    (hDE1 : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b)))
    (hDE2 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (B.star (π b)) (DEz W (π a) (B.star (π b))))
    (hDE3 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (π b) (DEz W (π a) (π b))) (hnz : ∀ a b (s : ℝ), DEz W (π a) (π b) (s * I) ≠ 0)
    (σ M : ℝ) (hσ0 : 0 < σ) (hσM : σ ≤ M) (hMM' : M < M') (hM1 : 1 ≤ M)
    (Ke : ℝ) (hKe : ∀ a (u : ℂ), 0 ≤ u.re → u.re ≤ M → ‖e a u‖ ≤ Ke)
    (Km : ℝ) (hKm : ∀ (t : Fin m → ℝ) (w : ℂ), 0 ≤ w.re → w.re ≤ M → ‖ContinuedMean W ϑ i f π (dg w t)‖ ≤ Km)
    (Cg Ng : ℝ) (hNg : 0 ≤ Ng) (hgb : ∀ a (u : ℂ), -1 ≤ u.re → u.re ≤ M → ‖g a u‖ ≤ Cg * (1 + ‖u‖) ^ Ng)
    (CA : ℝ) (hAb : ∀ a (u : ℂ), 0 ≤ u.re → ‖AsC W (-1) (π a) u‖ ≤ CA * Real.exp (‖u‖ ^ (3 / 2 : ℝ)))
    (C1 N1 : ℝ) (hN1 : 0 ≤ N1)
    (hD1 : ∀ a b (z : ℂ), -2 * M ≤ z.re → z.re ≤ -2 * σ → ‖ContinuedRankinSelbergFunction W (B.star (π a)) (π b) z‖ ≤ C1 * (1 + ‖z‖) ^ N1)
    (C2 N2 : ℝ) (hN2 : 0 ≤ N2)
    (hD2 : ∀ a b (z : ℂ), 2 * σ ≤ z.re → z.re ≤ 2 * M → ‖ContinuedRankinSelbergFunction W (π a) (B.star (π b)) z‖ ≤ C2 * (1 + ‖z‖) ^ N2)
    (C3 N3 : ℝ) (hN3 : 0 ≤ N3) (hD3 : ∀ a b (s : ℝ), ‖(ContinuedRankinSelbergFunction W (π a) (π b) (s * I))⁻¹‖ ≤ C3 * (1 + |s|) ^ N3)
    (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] (d : (Fin m → ℝ) → ℂ) (hdm : Measurable d)
    (hd1 : ∀ t, ‖d t‖ ≤ 1) (κ : ℂ)
    (hPb : ∀ F : (Fin m → ℝ) → ℂ, Continuous F → HasCompactSupport F → ∫ t, F t * d t ∂ν = κ * ∫ t, F t *
      (∏ a, g a (line M t a) / line M t a * Apm (-1) (sh (W.dat (π a)) (line M t a)) / (W.Res (π a) : ℂ)) *
      ∏ a, ∏ b, if a < b then pfE W (π a, line M t a) (π b, line M t b) else 1)
    (hint : Integrable (fun t => Phi W π e ϑ i f (dg M t)) ν)
    (hintσ : Integrable (fun t => Phi W π e ϑ i f (dg σ t) * rhoP W π g (dg σ t))) :
    ∫ t, Phi W π e ϑ i f (dg M t) * d t ∂ν = κ * ∫ t, Phi W π e ϑ i f (dg σ t) * rhoP W π g (dg σ t) := by
  set δ : ℕ → ℝ := fun k => (((k : ℝ) + 1)⁻¹ : ℝ)
  have hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1 := fun k =>
    ⟨by simp only [δ]; positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  set Hk : ℕ → (Fin m → ℂ) → ℂ := fun k v => Phi W π e ϑ i f v * exp (δ k * ∑ a, (v a) ^ 2) * rhoP W π g v
  have hρM : ∀ t : Fin m → ℝ, (∏ a, g a (line M t a) / line M t a * Apm (-1) (sh (W.dat (π a)) (line M t a)) /
      (W.Res (π a) : ℂ)) * (∏ a, ∏ b, if a < b then pfE W (π a, line M t a) (π b, line M t b) else 1) =
      rhoP W π g (dg M t) := by
    intro t
    unfold rhoP
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    have hu : (line M t a).re = M := by simp [line]
    have hu0 : line M t a ≠ 0 := fun h0 => by rw [h0] at hu; simp at hu; linarith
    have h1 := (hAs a).2 (line M t a) (by rw [hu]; linarith)
    have e1 : Apm (-1) (sh (W.dat (π a)) (line M t a)) = AsC W (-1) (π a) (line M t a) / line M t a := by
      rw [h1]; field_simp
    rw [e1]; rfl
  have hPhic : ∀ x : ℝ, 0 < x → Continuous fun t : Fin m → ℝ => Phi W π e ϑ i f (dg x t) := by
    intro x hx
    unfold Phi
    exact (continuous_finsetProd _ fun a _ => (he a).continuous.comp (by unfold dg; fun_prop)).mul
      (continuous_continuedMean_diagonalPoint W ϑ hϑ i f π hex x (by linarith))
  have hqc : ∀ x : ℝ, Continuous fun t : Fin m → ℝ => ∑ a, (dg (x : ℂ) t a) ^ 2 := fun x => by unfold dg; fun_prop
  have hqre : ∀ (x : ℝ) (t : Fin m → ℝ), (∑ a, (dg (x : ℂ) t a) ^ 2).re ≤ m * x ^ 2 := by
    intro x t
    rw [Complex.re_sum]
    calc ∑ a, ((dg (x : ℂ) t a) ^ 2).re ≤ ∑ _a : Fin m, x ^ 2 :=
          Finset.sum_le_sum fun a _ => by simp [dg, sq]; nlinarith [sq_nonneg (t a)]
      _ = _ := by simp
  have hKe' : ∀ (x : ℝ) (t : Fin m → ℝ), 0 ≤ x → x ≤ M → ‖Phi W π e ϑ i f (dg x t)‖ ≤ max Ke 0 ^ m * max Km 0 := by
    intro x t h0 h1
    unfold Phi
    rw [norm_mul, norm_prod]
    refine mul_le_mul ?_ (le_trans (hKm t x (by simpa using h0) (by simpa using h1)) (le_max_left _ _)) (norm_nonneg _)
      (by positivity)
    calc ∏ a, ‖e a (dg (x : ℂ) t a)‖ ≤ ∏ _a : Fin m, max Ke 0 :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ =>
            le_trans (hKe a _ (by simp [dg]; exact h0) (by simp [dg]; exact h1)) (le_max_left _ _)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set ρM : (Fin m → ℝ) → ℂ := fun t => (∏ a, g a (line M t a) / line M t a * Apm (-1) (sh (W.dat (π a)) (line M t a)) /
      (W.Res (π a) : ℂ)) * (∏ a, ∏ b, if a < b then pfE W (π a, line M t a) (π b, line M t b) else 1) with hρMdef
  have hPb' : ∀ F : (Fin m → ℝ) → ℂ, Continuous F → HasCompactSupport F → ∫ t, F t * d t ∂ν = κ * ∫ t, F t * ρM t := by
    intro F h1 h2
    rw [hPb F h1 h2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [ρM]; ring)
  have hstep : ∀ k : ℕ, ∫ t, Phi W π e ϑ i f (dg M t) * exp (δ k * ∑ a, (dg (M : ℂ) t a) ^ 2) * d t ∂ν =
      κ * ∫ t, Hk k (dg σ t) := by
    intro k
    obtain ⟨C, hC⟩ := strip_bound (W := W) (π := π) e ϑ i f g σ M hσ0 hσM (δ k) (hδ k).1 (hδ k).2 Ke hKe Km hKm Cg Ng
      hNg hgb CA hAb C1 N1 hN1 hD1 C2 N2 hN2 hD2 C3 N3 hN3 hD3
    have hmeas : ∀ x ∈ Icc σ M, AEStronglyMeasurable (fun t : Fin m → ℝ => Hk k (fun a => x + t a * I)) volume :=
      fun x hx => (H_cont e he ϑ hϑ i f hex g M' hgd hAs hDE1 hDE2 hDE3 hnz (δ k) x (by linarith [hx.1])
        (by linarith [hx.2])).aestronglyMeasurable
    have hd : ∀ t : Fin m → ℝ, ∃ U : Set ℂ, IsOpen U ∧ (∀ w : ℂ, σ ≤ w.re → w.re ≤ M → w ∈ U) ∧
        DifferentiableOn ℂ (fun w => Hk k (fun a => w + t a * I)) U := by
      intro t
      refine ⟨{w | σ / 2 < w.re ∧ w.re < M'}, (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const), fun w h1 h2 => ⟨by linarith, by linarith⟩, fun w hw => ?_⟩
      exact (H_diff e he ϑ hϑ i f hex g M' hgd hAs hDE1 hDE2 (δ k) t w (by linarith [hw.1]) hw.2).differentiableWithinAt
    have hsh := shift_common (Hk k) σ M hσM hd (δ k / 2) C (by linarith [(hδ k).1])
      (fun x hx t => hC x hx t) hmeas
    have hHint : Integrable (fun t : Fin m → ℝ => Hk k (dg M t)) :=
      ((gauss_int (δ k / 2) (by linarith [(hδ k).1])).const_mul C).mono' (hmeas M ⟨hσM, le_rfl⟩)
        (Eventually.of_forall fun t => hC M ⟨hσM, le_rfl⟩ t)
    have hF₀c : Continuous fun t : Fin m → ℝ => Phi W π e ϑ i f (dg M t) * exp (δ k * ∑ a, (dg (M : ℂ) t a) ^ 2) :=
      (hPhic M (by linarith)).mul (Complex.continuous_exp.comp (continuous_const.mul (hqc M)))
    have hF₀b : ∀ t : Fin m → ℝ, ‖Phi W π e ϑ i f (dg M t) * exp (δ k * ∑ a, (dg (M : ℂ) t a) ^ 2)‖ ≤
        max Ke 0 ^ m * max Km 0 * Real.exp (m * M ^ 2) := by
      intro t
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul (hKe' M t (by linarith) le_rfl) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
      rw [show ((δ k : ℂ) * ∑ a, (dg (M : ℂ) t a) ^ 2) = ((δ k : ℝ) : ℂ) * ∑ a, (dg (M : ℂ) t a) ^ 2 from rfl,
        Complex.re_ofReal_mul]
      have h1 := hqre M t
      have h2 : 0 ≤ (m : ℝ) * M ^ 2 := by positivity
      rcases le_total 0 (∑ a, (dg (M : ℂ) t a) ^ 2).re with h | h
      · calc δ k * (∑ a, (dg (M : ℂ) t a) ^ 2).re ≤ 1 * (∑ a, (dg (M : ℂ) t a) ^ 2).re :=
              mul_le_mul_of_nonneg_right (hδ k).2 h
          _ ≤ _ := by linarith
      · nlinarith [(hδ k).1]
    have hHF : ∀ t : Fin m → ℝ, Hk k (dg M t) =
        (Phi W π e ϑ i f (dg M t) * exp (δ k * ∑ a, (dg (M : ℂ) t a) ^ 2)) * ρM t := fun t => by
      simp only [Hk, ρM]; rw [hρM t]
    have hext := integral_mul_density_eq_of_bounded_continuous ν d hdm hd1 ρM κ hPb' _ hF₀c _ hF₀b
      (hHint.congr (Eventually.of_forall fun t => hHF t))
    rw [hext]
    congr 1
    rw [show (∫ t, Hk k (dg σ t)) = ∫ t, Hk k (dg M t) from hsh]
    exact integral_congr_ae (Eventually.of_forall fun t => (hHF t).symm)
  have hG : Integrable (fun t => Phi W π e ϑ i f (dg M t) * d t) ν := by
    refine hint.norm.mono' (hint.1.mul hdm.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (hd1 t) (norm_nonneg _)) (by rw [mul_one])
  have hL := lim_gauss ν (fun t => Phi W π e ϑ i f (dg M t) * d t) hG (fun t => ∑ a, (dg (M : ℂ) t a) ^ 2)
    (hqc M).aestronglyMeasurable (m * M ^ 2) (hqre M)
  have hR := lim_gauss volume (fun t => Phi W π e ϑ i f (dg σ t) * rhoP W π g (dg σ t)) hintσ
    (fun t => ∑ a, (dg (σ : ℂ) t a) ^ 2) (hqc σ).aestronglyMeasurable (m * σ ^ 2) (hqre σ)
  have heq : ∀ k : ℕ, ∫ t, Phi W π e ϑ i f (dg M t) * d t * exp (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      ∑ a, (dg (M : ℂ) t a) ^ 2) ∂ν = κ * ∫ t, Phi W π e ϑ i f (dg σ t) * rhoP W π g (dg σ t) *
        exp (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ∑ a, (dg (σ : ℂ) t a) ^ 2) := by
    intro k
    have h := hstep k
    have l1 : ∫ t, Phi W π e ϑ i f (dg M t) * d t * exp (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ∑ a, (dg (M : ℂ) t a) ^ 2) ∂ν =
        ∫ t, Phi W π e ϑ i f (dg M t) * exp (δ k * ∑ a, (dg (M : ℂ) t a) ^ 2) * d t ∂ν :=
      integral_congr_ae (Eventually.of_forall fun t => by simp only [δ]; ring)
    have l2 : ∫ t, Hk k (dg σ t) = ∫ t, Phi W π e ϑ i f (dg σ t) * rhoP W π g (dg σ t) *
        exp (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ∑ a, (dg (σ : ℂ) t a) ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun t => by simp only [Hk, δ]; ring)
    rw [l1, h, l2]
  have hR' := hR.const_mul κ
  exact tendsto_nhds_unique hL (hR'.congr fun k => (heq k).symm)

end ArtinGaloisProofs.a12_s4
