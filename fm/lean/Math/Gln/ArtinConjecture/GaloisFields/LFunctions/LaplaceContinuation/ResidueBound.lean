import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.ConductorBound
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a12_s3
open ArtinGalois.PW ArtinGalois.AsaiFamilyMasses ArtinGalois.AW

theorem dite_bound {P : Prop} {d : Decidable P} {f : P → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ p : P, ‖f p‖ ≤ B) :
    ‖@dite _ P d f (fun _ => 0)‖ ≤ B := by
  by_cases hp : P
  · rw [dif_pos hp]; exact h hp
  · rw [dif_neg hp, norm_zero]; exact hB

theorem res_eq {G g : ℂ → ℂ} {c : ℝ} (hc : c < 0) (hGa : AnalyticOnNhd ℂ G {z | c < z.re}) (hgd : Differentiable ℂ g)
    (hE : ∀ z : ℂ, 0 < z.re → G z = g z / (z + 1)) : G 0 = g 0 := by
  set U : Set ℂ := {w | max c (-1 / 2) < w.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG' : AnalyticOnNhd ℂ G U := hGa.mono fun w (hw : max c (-1 / 2) < w.re) =>
    (show c < w.re from lt_of_le_of_lt (le_max_left _ _) hw)
  have hne : ∀ w ∈ U, w + 1 ≠ 0 := by
    intro w (hw : max c (-1 / 2) < w.re) h0
    have := congrArg Complex.re h0
    simp at this
    have := le_max_right c (-1 / 2)
    linarith
  have hg' : AnalyticOnNhd ℂ (fun w => g w / (w + 1)) U :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      ((hgd w).div (differentiableAt_id.add_const 1) (hne w hw)).differentiableWithinAt) hUo
  have hm1 : (1 : ℂ) ∈ U := by
    show max c (-1 / 2) < (1 : ℂ).re
    simp only [Complex.one_re]; exact max_lt (by linarith) (by norm_num)
  have hm0 : (0 : ℂ) ∈ U := by
    show max c (-1 / 2) < (0 : ℂ).re
    simp only [Complex.zero_re]; exact max_lt hc (by norm_num)
  have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq := hG'.eqOn_of_preconnected_of_eventuallyEq hg' (convex_halfSpace_re_gt (r := max c (-1 / 2))).isPreconnected hm1
    (Filter.eventuallyEq_of_mem (hV.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)) fun w (hw : 0 < w.re) => hE w hw)
  have h0 := heq hm0
  simpa using h0

theorem residuePolynomialBound_holds : ArtinGalois.AutomorphicHeckeAnalysis.ResiduePolynomialBound := by
  intro hA k _ _ k' L K _ _ hS T gc hb R Tw n
  obtain ⟨C, hC⟩ := hA.l1 k k' L K hS T gc hb R
  obtain ⟨K₁, hK₁⟩ := hC Tw n 1 le_rfl
  refine ⟨2 * C, |K₁| * 2 ^ C, fun π hπ => ?_⟩
  obtain ⟨g, ⟨hgd, hgeq⟩, hgb⟩ := hK₁ π π hπ hπ
  have hc1 : 1 ≤ (base T).cond π := condGe_holds k k' L K hS T π
  have hx0 : 0 < (base T).cond π := by linarith
  have hbound : ‖g 0‖ ≤ |K₁| * 2 ^ C * (base T).cond π ^ (2 * C) := by
    have h := hgb 0 (by simp) (by simp)
    have e : ((base T).cond π * (base T).cond π * (2 + ‖(0 : ℂ)‖)) ^ (C * 1) = 2 ^ C * (base T).cond π ^ (2 * C) := by
      rw [norm_zero, add_zero, mul_one, mul_comm, Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow hx0.le hx0.le, ← Real.rpow_add hx0]
      ring_nf
    rw [e] at h
    calc ‖g 0‖ ≤ K₁ * (2 ^ C * (base T).cond π ^ (2 * C)) := h
      _ ≤ |K₁| * (2 ^ C * (base T).cond π ^ (2 * C)) := by gcongr; exact le_abs_self _
      _ = _ := by ring
  show ‖DDc (base T) (PlacesOfRealSubfield Tw) π π 0‖ ≤ _
  unfold DDc
  dsimp only
  refine dite_bound (by positivity) fun h => ?_
  obtain ⟨hGa, hGe⟩ := h.choose_spec
  have hc : @Eq (base T).Form π π := rfl
  rw [res_eq (div_neg_of_neg_of_pos (by norm_num) (by positivity)) hGa hgd fun z hz => by
    rw [hGe z hz, hgeq z hz, if_pos hc, if_pos hc, div_mul_eq_mul_div]; rfl]
  exact hbound

end ArtinGaloisProofs.a12_s3
