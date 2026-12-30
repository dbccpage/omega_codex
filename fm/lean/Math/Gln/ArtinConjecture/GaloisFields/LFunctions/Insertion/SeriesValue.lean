import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.TruncationBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegCutIntegral
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.FormalExponentialFacts

variable {B : Base}

theorem rs_sh_part_eq_sh_part (Q : B.P → Prop) (lo hi lo' hi' : ℝ) (a : B.P → ℂ) (u : ℂ)
    (h : ∀ p, (Q p ∧ lo < (nm p : ℝ) ∧ (nm p : ℝ) ≤ hi) ↔ (lo' < (nm p : ℝ) ∧ (nm p : ℝ) ≤ hi')) :
    rs Q (sh (part lo hi a) u) = sh (part lo' hi' a) u := by
  funext p
  by_cases hq : Q p
  · simp only [rs, if_pos hq, sh, part]
    by_cases h1 : lo < (nm p : ℝ) ∧ (nm p : ℝ) ≤ hi
    · rw [if_pos h1, if_pos ((h p).1 ⟨hq, h1⟩)]
    · rw [if_neg h1, if_neg (fun h2 => h1 ((h p).2 h2).2)]
  · simp only [rs, if_neg hq, sh, part]
    rw [if_neg (fun h2 => hq ((h p).2 h2).1), zero_mul]

theorem fin_part (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (lo hi : ℝ) (a : B.P → ℂ) (u : ℂ) :
    (Function.support (sh (part lo hi a) u)).Finite :=
  ((hM B.toPlaces hP).2.1 hi).1.subset fun p hp => by
    by_contra h
    apply hp
    simp only [sh, part]
    rw [if_neg (fun h' => h h'.2), zero_mul]

theorem ev_legSer (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hE : ArtinGalois.LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
    (e₁ e₂ : ℝ) (r₁ r₂ k : ℕ) (a : B.P → ℂ) (H : ℝ) (he₁ : W.T i ^ e₁ ≤ H) (hX : W.X i ^ (1 / 2 : ℝ) ≤ H)
    (z : W.Pt i) (u : ℂ) :
    HasAbsConvergentEval (sh (part 0 H a) u) (ev z (legSer W c i e₁ e₂ r₁ r₂ k))
      (W.NormalizedExponentialFunction i (sh (part 0 (W.T i ^ e₁) a) u) z.2 * ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u) z.2 ^ r₁ *
        (ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) z.2 - bias W c i e₂ (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) z) ^ r₂ *
        pr (sh (part (W.T i ^ e₁) H a) u) (sh (part (W.T i ^ e₁) H a) u) ^ k) := by
  have hnm : ∀ p : B.P, (0 : ℝ) < nm p := fun p => by
    have := ((hM B.toPlaces hP).1 p).2.2.2
    exact_mod_cast (by omega : 0 < nm p)
  have fs := fin_part hM hP
  have hsum : ∀ (lo hi : ℝ) (f : B.P → ℂ), Summable fun p => sh (part lo hi a) u p * f p := fun lo hi f =>
    summable_of_finite_support ((fs lo hi a u).subset (Function.support_mul_subset_left _ _))
  simp only [legSer, map_mul, map_pow, ev_res_comm, ev_lin_eq_lin, ev_quad_eq_quad, TowerWithFamilies.V, evalAt_expSeries]
  have h0 : HasAbsConvergentEval (sh (part 0 H a) u) (res (fun p => (nm p : ℝ) ≤ W.T i ^ e₁) (QuadraticExpSeries fun p => W.x i p z.2))
      (W.NormalizedExponentialFunction i (sh (part 0 (W.T i ^ e₁) a) u) z.2) := by
    refine SeriesEvaluation₂.res ?_
    rw [rs_sh_part_eq_sh_part _ 0 H 0 (W.T i ^ e₁) a u fun p => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans he₁⟩⟩]
    exact hE B.toPlaces hP _ _ (fs _ _ a u)
  have h1 : HasAbsConvergentEval (sh (part 0 H a) u) (res (fun p => W.T i ^ e₁ < nm p ∧ (nm p : ℝ) ≤ W.X i ^ (1 / 2 : ℝ)) (lin fun p => W.x i p z.2))
      (ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u) z.2) := by
    refine SeriesEvaluation₂.res ?_
    rw [rs_sh_part_eq_sh_part _ 0 H (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a u fun p => ⟨fun h => h.1, fun h => ⟨h, hnm p, h.2.trans hX⟩⟩]
    exact ArtinGaloisProofs.FormalExponentialFacts.ev_lin _ (fs _ _ a u)
  have h2 : HasAbsConvergentEval (sh (part 0 H a) u) (res (fun p => W.X i ^ (1 / 2 : ℝ) < nm p) (lin fun p => W.x i p z.2 - β W c i e₂ p z))
      (ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) z.2 - bias W c i e₂ (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) z) := by
    refine SeriesEvaluation₂.res ?_
    rw [rs_sh_part_eq_sh_part _ 0 H (W.X i ^ (1 / 2 : ℝ)) H a u fun p => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hnm p, h.2⟩⟩]
    have := ArtinGaloisProofs.FormalExponentialFacts.ev_lin (fun p => W.x i p z.2 - β W c i e₂ p z) (fs (W.X i ^ (1 / 2 : ℝ)) H a u)
    convert this using 1
    simp only [ArtinGalois.AuxiliaryFactorMean.lf, bias, mul_sub]
    exact ((hsum _ _ _).tsum_sub (hsum _ _ _)).symm
  have h3 : HasAbsConvergentEval (sh (part 0 H a) u) (res (fun p => W.T i ^ e₁ < nm p) quad)
      (pr (sh (part (W.T i ^ e₁) H a) u) (sh (part (W.T i ^ e₁) H a) u)) := by
    refine SeriesEvaluation₂.res ?_
    rw [rs_sh_part_eq_sh_part _ 0 H (W.T i ^ e₁) H a u fun p => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hnm p, h.2⟩⟩]
    exact ArtinGaloisProofs.FormalExponentialFacts.ev_quad (fs _ _ a u)
  exact ((h0.mul (h1.pow r₁).1).1.mul (h2.pow r₂).1).1.mul (h3.pow k).1 |>.1

end ArtinGaloisProofs.LegCutIntegral
