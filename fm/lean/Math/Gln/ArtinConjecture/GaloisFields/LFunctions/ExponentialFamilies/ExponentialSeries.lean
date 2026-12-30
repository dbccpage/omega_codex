import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.FrequencyCone
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.TrivialBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {h : ℕ}

theorem IsSummableExponentialFamily.congrR {F G : Pt h → ℂ} {R : Set (LineParameters h)} {Q : LineParameters h → Prop} (hF : IsSummableExponentialFamily F R Q)
    (e : ∀ c ∈ R, ∀ t, G (ln c t) = F (ln c t)) : IsSummableExponentialFamily G R Q := by
  obtain ⟨N, hN, cf, fr, hq, hs⟩ := hF
  exact ⟨N, hN, cf, fr, hq, fun c hc => ⟨(hs c hc).1, fun t => (e c hc t).trans ((hs c hc).2 t)⟩⟩

theorem sum_single_r (a : Fin h) (x : ℝ) (y : Fin h → ℝ) :
    ∑ k, (Pi.single a x : Fin h → ℝ) k * y k = x * y a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

theorem natCast_cpow_eq_exp_log_mul (n : ℕ) (hn : n ≠ 0) (z : ℂ) : (n : ℂ) ^ z = exp ((Real.log n : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn)]
  congr 2
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]

theorem countP {B : Places} (hAx : B.HasBoundedNormMultiplicity) : Countable B.P := by
  obtain ⟨M, hM⟩ := hAx.2
  have e : (Set.univ : Set B.P) = ⋃ m : ℕ, {p : B.P | nm p = m} := by ext p; simp
  exact Set.countable_univ_iff.1 (e ▸ Set.countable_iUnion fun m => (hM m).1.countable)

theorem norm_sh {B : Places} (hn : ∀ p : B.P, 2 ≤ nm p) (l : B.P → ℂ) (z : ℂ) (p : B.P) :
    ‖sh l z p‖ = ‖l p‖ * (nm p : ℝ) ^ (-z.re) := by
  rw [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (by have := hn p; omega), Complex.neg_re]

theorem summable_norm_sh_of_le_re {B : Places} (hn : ∀ p : B.P, 2 ≤ nm p) (l : B.P → ℂ) {x₀ : ℝ} (z : ℂ) (hz : x₀ ≤ z.re)
    (hs : Summable fun p => ‖sh l x₀ p‖) : Summable fun p => ‖sh l z p‖ := by
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  rw [norm_sh hn, norm_sh hn, Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)) (norm_nonneg _)
  exact_mod_cast (by have := hn p; omega : 1 ≤ nm p)

def InZeroFrequencyCone (w : LineParameters h) : Prop := w.1 = 0 ∧ InFrequencyCone 0 w

theorem fam_exp1 (hM : ArtinGalois.MeanValueSeriesProperties.Mono) {B : Places} (hAx : B.HasBoundedNormMultiplicity) (l : B.P → ℂ) (a : Fin h) (x₀ : ℝ)
    (hl : Summable fun p => ‖sh l x₀ p‖) :
    IsSummableExponentialFamily (fun s => exp (∑' p, sh l (s.2.1 a) p)) {c | ∀ k, x₀ ≤ c.2.1 k} InZeroFrequencyCone := by
  obtain ⟨hbar, -, -, hlen, hsh, -, -, hexp⟩ := hM B hAx
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hbar p).2.2.2
  haveI := countP hAx
  have hL : ∀ μ : B.P →₀ ℕ, 0 ≤ Real.log (len μ) := fun μ =>
    Real.log_nonneg (by exact_mod_cast (hlen μ 0).2.1)
  have hl0 : ∀ μ : B.P →₀ ℕ, len μ ≠ 0 := fun μ => by have := (hlen μ 0).2.1; omega
  refine ⟨B.P →₀ ℕ, inferInstance, fun μ => mono l μ / (fact μ : ℂ),
    fun μ => ((0 : ℝ), Pi.single a (Real.log (len μ)), (0 : ℝ)), fun μ => ?_, fun c hc => ⟨?_, fun t => ?_⟩⟩
  · refine ⟨rfl, le_rfl, fun k => ?_, ?_, ?_⟩
    · simp only [Pi.single_apply]; split_ifs <;> simp [hL μ]
    · simp [Finset.sum_pi_single', hL μ]
    · simp [Finset.sum_pi_single', hL μ]
  · have hs := (hexp (sh l (c.2.1 a : ℂ)) (summable_norm_sh_of_le_re hn l _ (by simpa using hc a) hl)).2.summable
    refine hs.congr fun μ => ?_
    rw [hsh, norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (by have := hl0 μ; omega)]
    have ee : ex ((0 : ℝ), Pi.single a (Real.log (len μ)), (0 : ℝ)) c = Real.log (len μ) * -c.2.1 a := by
      simp only [ex, sum_single_r, zero_mul, neg_zero, zero_sub, sub_zero]; ring
    simp only [ee, Complex.neg_re, Complex.ofReal_re]
    rw [Real.rpow_def_of_pos (by have := hl0 μ; positivity)]
    ring
  · have hs := (hexp (sh l ((ln c t).2.1 a)) (summable_norm_sh_of_le_re hn l _ (by simp [ln]; exact hc a) hl)).1
    show cexp (∑' p, sh l ((ln c t).2.1 a) p) = _
    rw [hs.tsum_eq.symm]
    refine tsum_congr fun μ => ?_
    rw [hsh, natCast_cpow_eq_exp_log_mul _ (hl0 μ)]
    simp only [E, sum_single, Complex.ofReal_zero, zero_mul, neg_zero, zero_sub, sub_zero]
    rw [mul_neg]
    ring

section D
variable {B : Base} (W : TowerWithFamilies B) (ψ : Fin h → Option B.Form)

def la (a : Fin h) (p : B.P) : ℂ := W.φ p * st (off W.S (dt B (ψ a))) (bar p)
def DirichletFactorAtPoint (s : Pt h) : ℂ := D W.φ (az W ψ s.2.1)

theorem fam_D (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hAx : B.toPlaces.HasBoundedNormMultiplicity) (x₀ : ℝ)
    (hφ2 : Summable fun p => ‖sh W.φ ((x₀ / 2 : ℝ) : ℂ) p‖ ^ 2)
    (hg2 : ∀ a, Summable fun p => ‖sh (off W.S (dt B (ψ a))) ((x₀ / 2 : ℝ) : ℂ) p‖ ^ 2) :
    IsSummableExponentialFamily (DirichletFactorAtPoint W ψ) {c | ∀ k, x₀ ≤ c.2.1 k} InZeroFrequencyCone := by
  obtain ⟨hbar, -, -, -, -, -, -, -⟩ := hM B.toPlaces hAx
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hbar p).2.2.2
  have hla : ∀ a, Summable fun p => ‖sh (la W ψ a) x₀ p‖ := fun a => by
    refine ((hφ2.add (hg2 a)).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    have e : ‖sh (la W ψ a) x₀ p‖ = ‖sh W.φ ((x₀ / 2 : ℝ) : ℂ) p‖ * ‖sh (off W.S (dt B (ψ a))) ((x₀ / 2 : ℝ) : ℂ) p‖ := by
      simp only [norm_sh hn, la, st, norm_mul, Complex.norm_conj, (hbar p).1, Complex.ofReal_re]
      have h1 : (0 : ℝ) < nm p := by have := hn p; positivity
      rw [show -x₀ = -(x₀ / 2) + -(x₀ / 2) by ring, Real.rpow_add h1]
      ring
    rw [e]
    nlinarith [sq_nonneg (‖sh W.φ ((x₀ / 2 : ℝ) : ℂ) p‖ - ‖sh (off W.S (dt B (ψ a))) ((x₀ / 2 : ℝ) : ℂ) p‖)]
  refine (IsSummableExponentialFamily.prod Finset.univ ⟨rfl, inFrequencyCone_zero⟩ (fun a b ha hb => ⟨by simp [ha.1, hb.1], by simpa using inFrequencyCone_add ha.2 hb.2⟩)
    fun a _ => fam_exp1 hM hAx (la W ψ a) a x₀ (hla a)).congrR fun c hc t => ?_
  have hpt : ∀ p, W.φ p * az W ψ (ln c t).2.1 (bar p) = ∑ a, sh (la W ψ a) ((ln c t).2.1 a) p := fun p => by
    simp only [az, Finset.sum_apply, sh, Finset.mul_sum, la, (hbar p).2.1]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hsa : ∀ a ∈ Finset.univ, Summable fun p => sh (la W ψ a) ((ln c t).2.1 a) p := fun a _ =>
    (summable_norm_sh_of_le_re hn _ _ (by simp [ln]; exact hc a) (hla a)).of_norm
  show exp (∑' p, W.φ p * az W ψ (ln c t).2.1 (bar p)) = _
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum hsa, Complex.exp_sum]
end D
end ArtinGaloisProofs.MonomialIntegralShiftProof
