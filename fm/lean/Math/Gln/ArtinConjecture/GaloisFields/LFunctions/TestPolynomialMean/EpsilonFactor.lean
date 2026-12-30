import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.Uniqueness
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.Moments.DirichletPolynomialTerms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem one_mem_lengthFiltration_automorphic (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : Fam Tw) :
    (1 : (W0 T Tw n gc).K → ℂ) ∈ (W0 T Tw n gc).LenK i 1 := by
  refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
  funext g; simp [mono]

theorem off_le {B : Places} (S : Finset B.V) (a : B.P → ℂ) (p : B.P) : ‖off S a p‖ ≤ ‖a p‖ := by
  unfold off; split_ifs <;> simp

theorem eps_part (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hb : BaseField k) (A : Ana) (Tw : Tower2 k) (n : ℕ)
    (hN : Tw.N = 2 * n + 1) (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (hπ : ∀ a, (base T).rank (π a) < Tw.N)
    {κ B : ℝ} (hκ : 0 ≤ κ) (hκB : κ ≤ B) :
    IsSeparatelyHolomorphicOnStrip κ B (fun u : Fin m → ℂ => (∏ a, eps Tw i (π a) (u a))⁻¹) ∧
      ∃ CE : ℝ, ∀ u ∈ strip m κ B, ‖(∏ a, eps Tw i (π a) (u a))⁻¹‖ ≤ CE := by
  have hB0 : 0 ≤ B := hκ.trans hκB
  have H := fun a => (A.functionalEquation₃ k k' L K hS T gc hb Tw n (π a) hN (hπ a)).2 B
  choose Ke hKe0 hKe using H
  have hX : 0 < Tw.X i.1 := pow_pos (ArtinGaloisProofs.e_moments.T_pos Tw.toTower i.1) _
  have hlow : ∀ a (w : ℂ), 0 ≤ w.re → w.re ≤ B → (Ke a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * w.re)) ≤ ‖eps Tw i (π a) w‖ :=
    fun a w h1 h2 => ((hKe a i).2 w (abs_le.2 ⟨by linarith, h2⟩)).1
  have hpos : ∀ a (w : ℂ), 0 ≤ w.re → w.re ≤ B → 0 < ‖eps Tw i (π a) w‖ := fun a w h1 h2 =>
    lt_of_lt_of_le (mul_pos (inv_pos.2 (hKe0 a)) (Real.rpow_pos_of_pos hX _)) (hlow a w h1 h2)
  have hd : Differentiable ℂ (fun u : Fin m → ℂ => ∏ a, eps Tw i (π a) (u a)) :=
    dprod _ _ fun a => ((hKe a i).1).comp (differentiable_apply a)
  refine ⟨(IsSeparatelyHolomorphicOnStrip.of_diff (subset_refl _) hd.differentiableOn).inv fun u hu => ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro a _
    exact norm_pos_iff.1 (hpos a (u a) (hκ.trans (hu a).1) (hu a).2)
  · refine ⟨∏ a, (Ke a * Real.exp ((base T).rank (π a) * B * |Real.log (Tw.X i.1)|)), fun u hu => ?_⟩
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    have h1 : 0 ≤ (u a).re := hκ.trans (hu a).1
    have h2 := (hu a).2
    have hl := hlow a (u a) h1 h2
    have hp := hpos a (u a) h1 h2
    have e1 : ((Ke a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * (u a).re)))⁻¹ =
        Ke a * Tw.X i.1 ^ ((base T).rank (π a) * (u a).re) := by
      rw [mul_inv, inv_inv, Real.rpow_neg hX.le, inv_inv]
    calc ‖eps Tw i (π a) (u a)‖⁻¹ ≤ ((Ke a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * (u a).re)))⁻¹ :=
          inv_anti₀ (mul_pos (inv_pos.2 (hKe0 a)) (Real.rpow_pos_of_pos hX _)) hl
      _ = Ke a * Tw.X i.1 ^ ((base T).rank (π a) * (u a).re) := e1
      _ ≤ Ke a * Real.exp ((base T).rank (π a) * B * |Real.log (Tw.X i.1)|) := by
          refine mul_le_mul_of_nonneg_left ?_ (hKe0 a).le
          rw [Real.rpow_def_of_pos hX]
          refine Real.exp_le_exp.2 ?_
          have hr : (0 : ℝ) ≤ (base T).rank (π a) := Nat.cast_nonneg _
          calc Real.log (Tw.X i.1) * ((base T).rank (π a) * (u a).re)
              ≤ |Real.log (Tw.X i.1)| * ((base T).rank (π a) * (u a).re) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hr h1)
            _ ≤ |Real.log (Tw.X i.1)| * ((base T).rank (π a) * B) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hr) (abs_nonneg _)
            _ = _ := by ring

end ArtinGaloisProofs.MeanTestStrip
