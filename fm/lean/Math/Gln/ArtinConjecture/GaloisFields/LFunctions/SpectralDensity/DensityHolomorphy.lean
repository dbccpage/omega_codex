import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.PairFactorStrip
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form)

def Phi (e : Fin m → ℂ → ℂ) (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) (v : Fin m → ℂ) : ℂ :=
  (∏ a, e a (v a)) * ContinuedMean W ϑ i f π v
def rhoP (g : Fin m → ℂ → ℂ) (v : Fin m → ℂ) : ℂ :=
  (∏ a, g a (v a) / v a * (AsC W (-1) (π a) (v a) / v a) / (W.Res (π a) : ℂ)) *
    ∏ a, ∏ b, if a < b then pfE W (π a, v a) (π b, v b) else 1

variable {W π}

theorem pairFactor_diagonalPoint_eq (a b : Fin m) (w : ℂ) (t : Fin m → ℝ) :
    pfE W (π a, dg w t a) (π b, dg w t b) =
      ContinuedRankinSelbergFunction W (B.star (π a)) (π b) (-(2 * w) - (t a + t b : ℝ) * I) * ContinuedRankinSelbergFunction W (π a) (B.star (π b)) (2 * w + (t a + t b : ℝ) * I) *
      (ContinuedRankinSelbergFunction W (π a) (π b) ((t a - t b : ℝ) * I))⁻¹ * (ContinuedRankinSelbergFunction W (π b) (π a) ((t b - t a : ℝ) * I))⁻¹ := by
  unfold pfE dg
  simp only
  congr 4 <;> push_cast <;> ring

theorem differentiableAt_DE_of_ne_zero (ρ ρ' : B.Form) (hDE : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ')) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (ContinuedRankinSelbergFunction W ρ ρ') z := by
  have e : ContinuedRankinSelbergFunction W ρ ρ' = fun z => DEz W ρ ρ' z / ee ρ ρ' z := funext fun z => DE_eq_DEz_div_ee W ρ ρ' z
  rw [e]
  refine hDE.1.differentiableAt.div ?_ ?_
  · unfold ee; split
    · exact differentiableAt_id
    · exact differentiableAt_const _
  · unfold ee; split
    · exact hz
    · exact one_ne_zero

theorem H_diff (e : Fin m → ℂ → ℂ) (he : ∀ a, Differentiable ℂ (e a)) (ϑ : ℝ) (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ)
    (hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G) (g : Fin m → ℂ → ℂ) (M' : ℝ)
    (hgd : ∀ a, DifferentiableOn ℂ (g a) {u | -2 < u.re ∧ u.re < M'})
    (hAs : ∀ a, IsAs W (-1) (π a) (AsC W (-1) (π a)))
    (hDE1 : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b)))
    (hDE2 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (B.star (π b)) (DEz W (π a) (B.star (π b))))
    (δ : ℝ) (t : Fin m → ℝ) (w : ℂ) (hw0 : 0 < w.re) (hwM : w.re < M') :
    DifferentiableAt ℂ (fun w => Phi W π e ϑ i f (dg w t) * exp (δ * ∑ a, (dg w t a) ^ 2) * rhoP W π g (dg w t)) w := by
  have hdg : ∀ a, DifferentiableAt ℂ (fun w : ℂ => dg w t a) w := fun a => by unfold dg; fun_prop
  have hre : ∀ a, (dg w t a).re = w.re := fun a => by simp [dg]
  refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_
  · unfold Phi
    refine DifferentiableAt.mul (diffAt_prod _ _ w fun a _ => ((he a) _).comp w (hdg a)) ?_
    exact differentiableAt_continuedMean_diagonalPoint W ϑ hϑ i f π hex t (by linarith)
  · exact (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun a _ => (hdg a).pow 2) δ).cexp
  · unfold rhoP
    refine DifferentiableAt.mul (diffAt_prod _ _ w fun a _ => ?_) ?_
    · have hne : dg w t a ≠ 0 := fun h0 => by have := hre a; rw [h0] at this; simp at this; linarith
      have hg : DifferentiableAt ℂ (fun w => g a (dg w t a)) w := by
        refine ((hgd a).differentiableAt (IsOpen.mem_nhds ?_ ?_)).comp w (hdg a)
        · exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
        · exact ⟨by rw [hre]; linarith, by rw [hre]; exact hwM⟩
      have hA : DifferentiableAt ℂ (fun w => AsC W (-1) (π a) (dg w t a)) w := by
        refine ((hAs a).1 _ ?_).differentiableAt.comp w (hdg a)
        show -1 / ((B.rank (π a) : ℝ) ^ 2 + 1) < (dg w t a).re
        rw [hre]; have : 0 < 1 / ((B.rank (π a) : ℝ) ^ 2 + 1) := by positivity
        rw [neg_div]; linarith
      exact ((hg.div (hdg a) hne).mul (hA.div (hdg a) hne)).div_const _
    · refine diffAt_prod _ _ w fun a _ => diffAt_prod _ _ w fun b _ => ?_
      split
      · simp_rw [pairFactor_diagonalPoint_eq]
        have h1 : -(2 * w) - ((t a + t b : ℝ) : ℂ) * I ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; simp at this; linarith
        have h2 : 2 * w + ((t a + t b : ℝ) : ℂ) * I ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; simp at this; linarith
        refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) (differentiableAt_const _))
          (differentiableAt_const _)
        · exact (differentiableAt_DE_of_ne_zero _ _ (hDE1 a b) h1).comp (f := fun w : ℂ => -(2 * w) - ((t a + t b : ℝ) : ℂ) * I) w
            (by fun_prop)
        · exact (differentiableAt_DE_of_ne_zero _ _ (hDE2 a b) h2).comp (f := fun w : ℂ => 2 * w + ((t a + t b : ℝ) : ℂ) * I) w
            (by fun_prop)
      · exact differentiableAt_const _

theorem H_cont (e : Fin m → ℂ → ℂ) (he : ∀ a, Differentiable ℂ (e a)) (ϑ : ℝ) (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ)
    (hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G) (g : Fin m → ℂ → ℂ) (M' : ℝ)
    (hgd : ∀ a, DifferentiableOn ℂ (g a) {u | -2 < u.re ∧ u.re < M'})
    (hAs : ∀ a, IsAs W (-1) (π a) (AsC W (-1) (π a)))
    (hDE1 : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b)))
    (hDE2 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (B.star (π b)) (DEz W (π a) (B.star (π b))))
    (hDE3 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (π b) (DEz W (π a) (π b))) (hnz : ∀ a b (s : ℝ), DEz W (π a) (π b) (s * I) ≠ 0)
    (δ : ℝ) (x : ℝ) (hx0 : 0 < x) (hxM : x < M') :
    Continuous fun t : Fin m → ℝ => Phi W π e ϑ i f (dg x t) * exp (δ * ∑ a, (dg x t a) ^ 2) * rhoP W π g (dg x t) := by
  have hdg : ∀ a, Continuous fun t : Fin m → ℝ => dg (x : ℂ) t a := fun a => by unfold dg; fun_prop
  have hre : ∀ (t : Fin m → ℝ) a, (dg (x : ℂ) t a).re = x := fun t a => by simp [dg]
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · unfold Phi
    exact (continuous_finsetProd _ fun a _ => (he a).continuous.comp (hdg a)).mul
      (continuous_continuedMean_diagonalPoint W ϑ hϑ i f π hex x (by linarith))
  · exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ => (hdg a).pow 2))
  · unfold rhoP
    refine Continuous.mul (continuous_finsetProd _ fun a _ => ?_) ?_
    · have hne : ∀ t : Fin m → ℝ, dg (x : ℂ) t a ≠ 0 := fun t h0 => by
        have := hre t a; rw [h0] at this; simp at this; linarith
      have hg : Continuous fun t : Fin m → ℝ => g a (dg (x : ℂ) t a) := by
        refine continuous_iff_continuousAt.2 fun t => ?_
        refine ContinuousAt.comp (g := g a) (f := fun t : Fin m → ℝ => dg (x : ℂ) t a) ?_ (hdg a).continuousAt
        refine ((hgd a).differentiableAt (IsOpen.mem_nhds ?_ ?_)).continuousAt
        · exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
        · exact ⟨by rw [hre]; linarith, by rw [hre]; exact hxM⟩
      have hA : Continuous fun t : Fin m → ℝ => AsC W (-1) (π a) (dg (x : ℂ) t a) := by
        refine continuous_iff_continuousAt.2 fun t => ?_
        refine ContinuousAt.comp (g := AsC W (-1) (π a)) (f := fun t : Fin m → ℝ => dg (x : ℂ) t a) ?_ (hdg a).continuousAt
        refine ((hAs a).1 _ ?_).continuousAt
        show -1 / ((B.rank (π a) : ℝ) ^ 2 + 1) < (dg (x : ℂ) t a).re
        rw [hre]; have : 0 < 1 / ((B.rank (π a) : ℝ) ^ 2 + 1) := by positivity
        rw [neg_div]; linarith
      exact ((hg.div (hdg a) hne).mul (hA.div (hdg a) hne)).div_const _
    · refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
      split
      · simp_rw [pairFactor_diagonalPoint_eq]
        have h1 : ∀ t : Fin m → ℝ, -(2 * (x : ℂ)) - ((t a + t b : ℝ) : ℂ) * I ≠ 0 := fun t h0 => by
          have := congrArg Complex.re h0; simp at this; linarith
        have h2 : ∀ t : Fin m → ℝ, 2 * (x : ℂ) + ((t a + t b : ℝ) : ℂ) * I ≠ 0 := fun t h0 => by
          have := congrArg Complex.re h0; simp at this; linarith
        have c1 : Continuous fun t : Fin m → ℝ => ContinuedRankinSelbergFunction W (B.star (π a)) (π b) (-(2 * (x : ℂ)) - ((t a + t b : ℝ) : ℂ) * I) := by
          refine continuous_iff_continuousAt.2 fun t => ?_
          exact ContinuousAt.comp (g := ContinuedRankinSelbergFunction W (B.star (π a)) (π b))
            (f := fun t : Fin m → ℝ => -(2 * (x : ℂ)) - ((t a + t b : ℝ) : ℂ) * I)
            (differentiableAt_DE_of_ne_zero _ _ (hDE1 a b) (h1 t)).continuousAt (by fun_prop)
        have c2 : Continuous fun t : Fin m → ℝ => ContinuedRankinSelbergFunction W (π a) (B.star (π b)) (2 * (x : ℂ) + ((t a + t b : ℝ) : ℂ) * I) := by
          refine continuous_iff_continuousAt.2 fun t => ?_
          exact ContinuousAt.comp (g := ContinuedRankinSelbergFunction W (π a) (B.star (π b)))
            (f := fun t : Fin m → ℝ => 2 * (x : ℂ) + ((t a + t b : ℝ) : ℂ) * I)
            (differentiableAt_DE_of_ne_zero _ _ (hDE2 a b) (h2 t)).continuousAt (by fun_prop)
        have c3 : Continuous fun t : Fin m → ℝ => (ContinuedRankinSelbergFunction W (π a) (π b) (((t a - t b : ℝ) : ℂ) * I))⁻¹ :=
          (continuous_inv_pairFactor_imaginaryAxis W (π a) (π b) (hDE3 a b) (hnz a b)).comp (by fun_prop)
        have c4 : Continuous fun t : Fin m → ℝ => (ContinuedRankinSelbergFunction W (π b) (π a) (((t b - t a : ℝ) : ℂ) * I))⁻¹ :=
          (continuous_inv_pairFactor_imaginaryAxis W (π b) (π a) (hDE3 b a) (hnz b a)).comp (by fun_prop)
        exact ((c1.mul c2).mul c3).mul c4
      · exact continuous_const

end ArtinGaloisProofs.a12_s4
