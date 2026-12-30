import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DeterminantOnCells
import Mathlib.Analysis.Complex.LocallyUniformLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.IntegralExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem dualZetaIntegral_integral_comm (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r : ℕ) (hlt : r < n) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Ω → x.G n → ℂ) (f : Ω → ℂ) (hf : Measurable f) (hB' : ∃ B : ℝ, ∀ o, ‖f o‖ ≤ B)
    (hW : GaugeW D W) (hL : LevelW W) (hm : ∀ g, Measurable fun o => W o g) (W' : x.G r → ℂ)
    (hW' : GaugeW D (fun _ : Unit => W')) (hL' : LevelW (fun _ : Unit => W')) :
    ∃ C₀ : ℝ, ∀ s : ℂ, s.re < C₀ →
      (∀ o, DifferentiableAt ℂ (DualZetaIntegral D n r (W o) W') s) ∧
      DualZetaIntegral D n r (fun g => ∫ o, f o * W o g ∂μ) W' s = ∫ o, f o * DualZetaIntegral D n r (W o) W' s ∂μ := by
  obtain ⟨B, hB⟩ := hB'
  obtain ⟨c, C₁, A₁, hA₁, hg⟩ := hW
  obtain ⟨c', C₂, A₂, hA₂, hg'⟩ := hW'
  have h : r ≤ n := hlt.le
  have hq := q_one_lt x
  have hq0 : (0 : ℝ) < x.q := zero_lt_one.trans hq
  have := isFiniteMeasure_maximalCompact D r
  have hA0 : 1 ≤ A₁ * A₂ * (x.q : ℝ) ^ r :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA₁ hA₂) (one_le_pow₀ hq.le)
  set σ₀ : ℝ := Real.logb x.q (A₁ * A₂ * (x.q : ℝ) ^ r) + 1 with hσ
  have hσ0 : 0 ≤ σ₀ := add_nonneg (Real.logb_nonneg hq hA0) zero_le_one
  set Bg : ℝ := A₁ * A₂ * (x.q : ℝ) ^ r * (x.q : ℝ) ^ (-σ₀) with hBg
  have hBg0 : 0 ≤ Bg := by positivity
  have hBg1 : Bg < 1 := by
    have e : (x.q : ℝ) ^ σ₀ = A₁ * A₂ * (x.q : ℝ) ^ r * x.q := by
      rw [hσ, Real.rpow_add hq0, Real.rpow_one, Real.rpow_logb hq0 hq.ne' (by linarith)]
    have hp : 0 < A₁ * A₂ * (x.q : ℝ) ^ r := by linarith
    rw [hBg, Real.rpow_neg hq0.le, e, ← div_eq_mul_inv, div_lt_one (mul_pos hp hq0)]
    exact lt_mul_of_one_lt_right hp hq
  set ρ : ℂ := ((n : ℂ) - r - 1) / 2 with hρ
  refine ⟨-σ₀ - ρ.re, fun s hs => ?_⟩
  have hC₁ : ∀ o a k, ‖W o (E h (tD D a * k))‖ ≤ max C₁ 0 * A₁ ^ (∑ i, (a i).natAbs) ∨ k ∉ RamanujanSelberg.KO x.v r := by
    intro o a k
    by_cases hk : k ∈ RamanujanSelberg.KO x.v r
    · left
      have := (hg o (mu h a) ⟨E h k, embed_mem_maximalCompact h hk⟩).2
      rw [show diagonal (fun i => (D.ϖ ^ mu h a i).val) * (E h k).val = (tD D (mu h a) * E h k).val from rfl,
        ArtinGaloisProofs.GodementJacquetCases.ev_val, ← embed_torus_mul, mu_sum] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact Or.inr hk
  have hsupp : ∀ o a (k : RamanujanSelberg.KO x.v r), CellIntegrandOnCompact D h (W o) W' a k ≠ 0 → ∀ i, a i ≤ ((c * r : ℕ) : ℤ) := by
    intro o a k hne
    refine mu_bound hlt a c ((hg o (mu h a) ⟨E h k.1, embed_mem_maximalCompact h k.2⟩).1 ?_)
    rw [show diagonal (fun i => (D.ϖ ^ mu h a i).val) * (E h k.1).val = (tD D (mu h a) * E h k.1).val from rfl,
      ArtinGaloisProofs.GodementJacquetCases.ev_val, ← embed_torus_mul]
    exact left_ne_zero_of_mul hne
  have hG : ∀ o a (k : RamanujanSelberg.KO x.v r), ‖CellIntegrandOnCompact D h (W o) W' a k‖ ≤
      max C₁ 0 * max C₂ 0 * (A₁ * A₂) ^ (∑ i, (a i).natAbs) := by
    intro o a k
    have h2 := (hg' () a k).2
    rw [show diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val = (tD D a * k.1).val from rfl,
      ArtinGaloisProofs.GodementJacquetCases.ev_val] at h2
    rw [CellIntegrandOnCompact, norm_mul]
    refine (mul_le_mul ((hC₁ o a k.1).resolve_right (not_not.2 k.2))
      (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity)))
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow]; ring
  set U : Set ℂ := {w | w.re < -σ₀ - ρ.re ∧ s.re - 1 < w.re} with hU
  have hUo : IsOpen U := (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hsU : s ∈ U := ⟨hs, by linarith⟩
  set σ₁ : ℝ := -(s.re - 1 + ρ.re) with hσ1
  set Kc : ℝ := max C₁ 0 * max C₂ 0 * (D.dk r).real Set.univ * (x.q : ℝ) ^ (σ₁ * (2 * r * ((c * r : ℕ) : ℝ))) with hKc
  set u : (Fin r → ℤ) → ℝ := fun a => Kc * Bg ^ (∑ i, (a i).natAbs) with hu
  have hus : Summable u := (sum_geo r hBg0 hBg1).mul_left _
  set T : Ω → ℂ → (Fin r → ℤ) → ℂ := fun o w a => qf x a * ((P x a : ℂ) ^ (w + ρ) * CellIntegralOnCompact D h (W o) W' a) with hT
  have hbd : ∀ o, ∀ w ∈ U, ∀ a, ‖T o w a‖ ≤ u a := by
    intro o w hw a
    have hu0 : 0 ≤ u a := by simp only [hu, hKc]; positivity
    by_cases hz : ∀ k, CellIntegrandOnCompact D h (W o) W' a k = 0
    · simpa [hT, CellIntegralOnCompact, hz] using hu0
    · push Not at hz
      obtain ⟨k, hk⟩ := hz
      have hI : ‖CellIntegralOnCompact D h (W o) W' a‖ ≤ max C₁ 0 * max C₂ 0 * (A₁ * A₂) ^ (∑ i, (a i).natAbs) * (D.dk r).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall (hG o a))
      have hP := P_cpow_le (x := x) a (z := w + ρ) (σ₁ := σ₁) hσ0
        (by simp only [Complex.add_re]; linarith [hw.1]) (by simp only [Complex.add_re, hσ1]; linarith [hw.2])
        (c * r) (hsupp o a k hk)
      simp only [hT, norm_mul]
      refine (mul_le_mul (norm_modulusFactor_le_pow a) (mul_le_mul hP hI (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans (le_of_eq ?_)
      simp only [hu, hKc, hBg, mul_pow]
      ring
  have hpsi : ∀ o w, DualZetaIntegral D n r (W o) W' w = ∑' a, T o w a := fun o w => psi_eq D h _ _ w
  refine ⟨fun o => ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (fun w => ∑' a, T o w a) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm hus (fun a => ?_) hUo (fun a w hw => hbd o w hw a)
      have hP0 : (P x a : ℂ) ≠ 0 := by exact_mod_cast (P_pos a).ne'
      exact (((differentiable_id.add_const ρ).const_cpow (Or.inl hP0)).mul_const _ |>.const_mul _).differentiableOn
    exact (hd.differentiableAt (hUo.mem_nhds hsU)).congr_of_eventuallyEq (Eventually.of_forall (hpsi o))
  · have hB0 : ∀ o, ‖f o‖ ≤ max B 0 := fun o => (hB o).trans (le_max_left _ _)
    have hGm : ∀ a, Measurable fun p : Ω × RamanujanSelberg.KO x.v r => f p.1 * CellIntegrandOnCompact D h (W p.1) W' a p.2 := fun a =>
      (hf.comp measurable_fst).mul (measurable_cellIntegrandOnCompact D h W hL hm W' hL' a)
    have hGi : ∀ a, Integrable (Function.uncurry fun o k => f o * CellIntegrandOnCompact D h (W o) W' a k) (μ.prod (D.dk r)) := fun a =>
      Integrable.of_bound (hGm a).aestronglyMeasurable
        (max B 0 * (max C₁ 0 * max C₂ 0 * (A₁ * A₂) ^ (∑ i, (a i).natAbs))) (Eventually.of_forall fun p => by
          simp only [Function.uncurry, norm_mul]
          exact mul_le_mul (hB0 _) (hG _ _ _) (norm_nonneg _) (le_max_right _ _))
    have hI : ∀ a, CellIntegralOnCompact D h (fun g => ∫ o, f o * W o g ∂μ) W' a = ∫ o, f o * CellIntegralOnCompact D h (W o) W' a ∂μ := by
      intro a
      simp only [CellIntegralOnCompact, ← integral_const_mul]
      rw [integral_integral_swap (hGi a)]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      show (∫ o, f o * W o _ ∂μ) * W' _ = _
      rw [← integral_mul_const]
      simp only [CellIntegrandOnCompact, mul_assoc]
    have hfT : ∀ a o, ‖f o * T o s a‖ ≤ max B 0 * u a := fun a o => by
      rw [norm_mul]
      exact mul_le_mul (hB0 o) (hbd o s hsU a) (norm_nonneg _) (le_max_right _ _)
    have hTi : ∀ a, Integrable (fun o => f o * T o s a) μ := by
      intro a
      have := ((hGi a).integral_prod_left.const_mul (qf x a * (P x a : ℂ) ^ (s + ρ)))
      refine this.congr (Eventually.of_forall fun o => ?_)
      simp only [Function.uncurry, integral_const_mul, hT, CellIntegralOnCompact]
      ring
    have hsum : Summable fun a => ∫ o, ‖f o * T o s a‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun a => integral_nonneg fun _ => norm_nonneg _) (fun a => ?_) (hus.mul_left (max B 0))
      refine (integral_mono (hTi a).norm (integrable_const _) (hfT a)).trans (le_of_eq ?_)
      simp
    calc DualZetaIntegral D n r (fun g => ∫ o, f o * W o g ∂μ) W' s
        = ∑' a, qf x a * ((P x a : ℂ) ^ (s + ρ) * CellIntegralOnCompact D h (fun g => ∫ o, f o * W o g ∂μ) W' a) := psi_eq D h _ _ s
      _ = ∑' a, ∫ o, f o * T o s a ∂μ := tsum_congr fun a => by
          rw [hI, ← mul_assoc, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun o => by simp only [hT]; ring)
      _ = ∫ o, ∑' a, f o * T o s a ∂μ := integral_tsum_of_summable_integral_norm hTi hsum
      _ = ∫ o, f o * DualZetaIntegral D n r (W o) W' s ∂μ :=
          integral_congr_ae (Eventually.of_forall fun o => by simp only [hpsi, tsum_mul_left])

theorem exch : ZetaMeanExchange := by
  intro x D n r' hn Ω _ μ hμ W f hf hB hW hL hm W' hW' hL'
  exact dualZetaIntegral_integral_comm x D n (r' + 1) (by omega) Ω μ W f hf hB hW hL hm W' hW' hL'

end ArtinGaloisProofs.IntegralExchange

theorem ArtinGalois.EllipticWhittakerLocal.zetaMeanExchangeClaim_holds : ArtinGalois.EllipticWhittakerLocal.ZetaMeanExchangeClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.ZetaMeanExchangeClaim
  exact ArtinGaloisProofs.IntegralExchange.exch
