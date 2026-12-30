import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ShiftedPoints
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section diff
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m r n : ℕ}

lemma differentiableOn_tint_shift (e₁ : ℝ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (hv : d.Valid) (a : Fin m) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (M₀ : ℝ)
    (hax : W.Ax c) (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hReg : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire) (hY : 0 < W.T i ^ e₁)
    (hι : 0 < W.ι i) (hιy : 4 * W.ι i ≤ c.y)
    (ha₀ : (Function.support a₀).Finite) (hlg : ∀ l, (Function.support (lg l)).Finite)
    (hmed : ∀ k, (Function.support (med k)).Finite)
    (hOn : ∀ b, OnC W c i M (ξ b))
    (hIn : ∀ ξ, OnC W c i M ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (3 / 2 * W.ι i) ξ)
    (hα : ∀ b, (d.g b = none → α b = 0) ∧ ∀ l, d.g b = some l → (α b).re = 3 * c.y)
    (hKFiniteCoefficientDecay : ∀ κ κ₁ : Kind B, DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
      {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧ |a.2.re| + |b.2.re| < v.1.re})
    (hSameD : ∀ ξ, OnC W c i M ξ → DifferentiableOn ℂ (fun w => wt W c i (ξ.1, ξ.2 + w)) (OpenShiftStrip W c i) ∧
      ∀ ξ₁, OnC W c i M ξ₁ → DifferentiableOn ℂ (fun w => pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)) (OpenShiftStrip W c i))
    (hBall : ∀ ξ' : Fin m → KindPoint B, (∀ k, ∃ x, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (ξ' k) ∧ x ≤ (α k).re + c.ϑ / 2) →
      ∀ p, ‖(a₀ + ∑ k, sh (chG W (ξ' k)) (α k)) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hΓ : ∀ α cf o, W.Γs i α cf o = 1) :
    DifferentiableOn ℂ (fun w => diagramIntegrand W c i e₁ a₀ med lg d
      (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) ξ w) α) (OpenShiftStrip W c i) := by
  set A := Finset.univ.filter (· ∈ d.piece a) with hAdef
  have hmemA : ∀ b, b ∈ A ↔ b ∈ d.piece a := fun b => by simp [hAdef]
  obtain ⟨hMono, -, -, -, hMeanStatement, -, -⟩ := hT.1
  have hpl := hax.pl
  have hbar : ∀ p : B.P, bar (bar p) = p := fun p => ((hMono B.toPlaces hpl).1 p).1
  have hR := fun κ κ₁ => hReg hT B W hpl (W.T i ^ e₁) κ κ₁ hY
  have hy0 : 0 ≤ c.y := by linarith
  have hlin : ∀ b, DifferentiableOn ℂ (fun w : ℂ => (ξ b).2 + if b ∈ A then w else 0) (OpenShiftStrip W c i) := by
    intro b; split_ifs
    · exact (differentiableOn_id.const_add _)
    · exact differentiableOn_const _
  have hprD : ∀ (a' : B.P → ℂ), (Function.support a').Finite → ∀ (b : Fin m) (β : ℂ),
      DifferentiableOn ℂ (fun w => pr a' (sh (chG W (shiftPointsOn A ξ w b)) β)) (OpenShiftStrip W c i) := by
    intro a' ha' b β
    have hg : Differentiable ℂ (fun v : ℂ × ℂ => pr a' (sh (chG W ((ξ b).1, v.2)) v.1)) :=
      ((hR (ξ b).1 (ξ b).1).2 a' ha').2.2
    have hin : DifferentiableOn ℂ (fun w : ℂ => (β, (ξ b).2 + if b ∈ A then w else 0)) (OpenShiftStrip W c i) :=
      (differentiableOn_const β).prodMk (hlin b)
    have e : (fun w => pr a' (sh (chG W (shiftPointsOn A ξ w b)) β)) =
        (fun v : ℂ × ℂ => pr a' (sh (chG W ((ξ b).1, v.2)) v.1)) ∘
          (fun w : ℂ => (β, (ξ b).2 + if b ∈ A then w else 0)) := rfl
    rw [e]; exact hg.comp_differentiableOn hin
  have hregD : ∀ (γ : ℂ) (b₁ b₂ : Fin m),
      DifferentiableOn ℂ (fun w => regularPairFactor W (W.T i ^ e₁) γ (shiftPointsOn A ξ w b₁) (shiftPointsOn A ξ w b₂)) (OpenShiftStrip W c i) := by
    intro γ b₁ b₂
    have hg : Differentiable ℂ (fun v : ℂ × ℂ × ℂ => regularPairFactor W (W.T i ^ e₁) v.1 ((ξ b₁).1, v.2.1) ((ξ b₂).1, v.2.2)) :=
      (hR (ξ b₁).1 (ξ b₂).1).1
    have hin : DifferentiableOn ℂ (fun w : ℂ => (γ, (ξ b₁).2 + (if b₁ ∈ A then w else 0),
        (ξ b₂).2 + if b₂ ∈ A then w else 0)) (OpenShiftStrip W c i) :=
      (differentiableOn_const γ).prodMk ((hlin b₁).prodMk (hlin b₂))
    have e : (fun w => regularPairFactor W (W.T i ^ e₁) γ (shiftPointsOn A ξ w b₁) (shiftPointsOn A ξ w b₂)) =
        (fun v : ℂ × ℂ × ℂ => regularPairFactor W (W.T i ^ e₁) v.1 ((ξ b₁).1, v.2.1) ((ξ b₂).1, v.2.2)) ∘
          (fun w : ℂ => (γ, (ξ b₁).2 + (if b₁ ∈ A then w else 0), (ξ b₂).2 + if b₂ ∈ A then w else 0)) := rfl
    rw [e]; exact hg.comp_differentiableOn hin
  have hsrcD : ∀ (b : Fin m) (β : ℂ), DifferentiableOn ℂ (fun w => src W a₀ β (shiftPointsOn A ξ w b)) (OpenShiftStrip W c i) ∧
      DifferentiableOn ℂ (fun w => srcReg W (W.T i ^ e₁) a₀ β (shiftPointsOn A ξ w b)) (OpenShiftStrip W c i) := by
    intro b β
    have hin : DifferentiableOn ℂ (fun w : ℂ => (β, (ξ b).2 + if b ∈ A then w else 0)) (OpenShiftStrip W c i) :=
      (differentiableOn_const β).prodMk (hlin b)
    have h3 := (hR (ξ b).1 (ξ b).1).2 a₀ ha₀
    constructor
    · have e : (fun w => src W a₀ β (shiftPointsOn A ξ w b)) = (fun v : ℂ × ℂ => src W a₀ v.1 ((ξ b).1, v.2)) ∘
          (fun w : ℂ => (β, (ξ b).2 + if b ∈ A then w else 0)) := rfl
      rw [e]; exact h3.2.1.comp_differentiableOn hin
    · have e : (fun w => srcReg W (W.T i ^ e₁) a₀ β (shiftPointsOn A ξ w b)) =
          (fun v : ℂ × ℂ => srcReg W (W.T i ^ e₁) a₀ v.1 ((ξ b).1, v.2)) ∘
          (fun w : ℂ => (β, (ξ b).2 + if b ∈ A then w else 0)) := rfl
      rw [e]; exact h3.1.comp_differentiableOn hin
  have hsum : ∀ (b₁ b₂ : Fin m) (w : ℂ), ¬(b₁ ∈ A ∧ b₂ ∈ A) →
      |(if b₁ ∈ A then w else 0).re| + |(if b₂ ∈ A then w else 0).re| ≤ |w.re| := by
    intro b₁ b₂ w h
    by_cases h1 : b₁ ∈ A
    · have h2 : b₂ ∉ A := fun h2 => h ⟨h1, h2⟩
      simp [h1, h2]
    · have := abs_ite_re A b₂ w; simp only [h1, if_false, zero_re, abs_zero, zero_add]; exact this
  have hθ : c.ϑ = 20 * c.y := by unfold Consts.y; ring
  have hmix : ∀ b₁ b₂ : Fin m, ¬(b₁ ∈ A ∧ b₂ ∈ A) → d.g b₁ ≠ d.g b₂ →
      DifferentiableOn ℂ (fun w => pfG W (α b₁ + α b₂) (shiftPointsOn A ξ w b₁) (shiftPointsOn A ξ w b₂)) (OpenShiftStrip W c i) := by
    intro b₁ b₂ hnot hg
    have hin : DifferentiableOn ℂ (fun w : ℂ => (α b₁ + α b₂, (ξ b₁).2 + (if b₁ ∈ A then w else 0),
        (ξ b₂).2 + if b₂ ∈ A then w else 0)) (OpenShiftStrip W c i) :=
      (differentiableOn_const _).prodMk ((hlin b₁).prodMk (hlin b₂))
    have e : (fun w => pfG W (α b₁ + α b₂) (shiftPointsOn A ξ w b₁) (shiftPointsOn A ξ w b₂)) =
        (fun v : ℂ × ℂ × ℂ => pfG W v.1 ((ξ b₁).1, v.2.1) ((ξ b₂).1, v.2.2)) ∘
          (fun w : ℂ => (α b₁ + α b₂, (ξ b₁).2 + (if b₁ ∈ A then w else 0), (ξ b₂).2 + if b₂ ∈ A then w else 0)) := rfl
    rw [e]
    refine (hKFiniteCoefficientDecay _ _).comp hin ?_
    intro w hw p hp q hq
    have I1 := In_shift (hIn (ξ b₁) (hOn b₁)) (if b₁ ∈ A then w else 0) p hp
    have I2 := In_shift (hIn (ξ b₂) (hOn b₂)) (if b₂ ∈ A then w else 0) q hq
    refine ⟨I1.1, I2.1, ?_⟩
    have hs := hsum b₁ b₂ w hnot
    have hw' := abs_re_St W c i hw hι hιy
    have hγ := re_gamma c hα hy0 hg
    simp only at hγ ⊢
    linarith [I1.2, I2.2]
  have hGD : ∀ b₁ b₂ : Fin m, (b₁, b₂) ∈ d.Edges₂ → DifferentiableOn ℂ (fun w => pfG W
      (if d.g b₁ = d.g b₂ then 0 else α b₁ + α b₂) (shiftPointsOn A ξ w b₁) (shiftPointsOn A ξ w b₂)) (OpenShiftStrip W c i) := by
    intro b₁ b₂ hE
    by_cases h1 : b₁ ∈ A <;> by_cases h2 : b₂ ∈ A
    · have hg : d.g b₁ = d.g b₂ :=
        (g_of_mem_piece d ((hmemA b₁).1 h1)).trans (g_of_mem_piece d ((hmemA b₂).1 h2)).symm
      simpa [shiftPointsOn, h1, h2, hg] using (hSameD (ξ b₁) (hOn b₁)).2 (ξ b₂) (hOn b₂)
    · have hg : d.g b₁ ≠ d.g b₂ :=
        (g_ne_of_edge d hv ((hmemA b₁).1 h1) (fun h => h2 ((hmemA b₂).2 h)) (Or.inl hE)).symm
      rw [show (if d.g b₁ = d.g b₂ then (0 : ℂ) else α b₁ + α b₂) = α b₁ + α b₂ from if_neg hg]
      exact hmix b₁ b₂ (fun h => h2 h.2) hg
    · have hg : d.g b₂ ≠ d.g b₁ :=
        (g_ne_of_edge d hv ((hmemA b₂).1 h2) (fun h => h1 ((hmemA b₁).2 h)) (Or.inr hE)).symm
      rw [show (if d.g b₁ = d.g b₂ then (0 : ℂ) else α b₁ + α b₂) = α b₁ + α b₂ from if_neg (Ne.symm hg)]
      exact hmix b₁ b₂ (fun h => h1 h.1) (Ne.symm hg)
    · simp only [shiftPointsOn, h1, h2, if_false, add_zero]; exact differentiableOn_const _
  simp only [tint_eq_prod_factors]
  refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul
    (DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine DifferentiableOn.fun_finsetProd fun b₁ _ => DifferentiableOn.fun_finsetProd fun b₂ _ => ?_
    simp only [pairF]
    by_cases hlt : b₁ < b₂
    · simp only [hlt, if_true]
      by_cases hE : (b₁, b₂) ∈ d.Edges₂
      · simp only [hE, if_true]; exact (hGD b₁ b₂ hE).sub (hregD _ b₁ b₂)
      · simp only [hE, if_false]; exact hregD _ b₁ b₂
    · simp only [hlt, if_false]; exact differentiableOn_const _
  · refine DifferentiableOn.fun_finsetProd fun b _ => ?_
    simp only [srcF]
    by_cases hS : b ∈ d.MarkedVertices
    · simp only [hS, if_true]; exact (hsrcD b (α b)).1.sub (hsrcD b (α b)).2
    · simp only [hS, if_false]; exact (hsrcD b (α b)).2
  · exact DifferentiableOn.fun_finsetProd fun l _ => by
      simp only [longLegFactor]; exact hprD _ (hlg l) _ _
  · exact DifferentiableOn.fun_finsetProd fun k _ => by
      simp only [mediumLegFactor]; exact hprD _ (hmed k) _ _
  · refine DifferentiableOn.fun_finsetProd fun b _ => ?_
    by_cases hb : b ∈ A
    · simpa [shiftPointsOn, hb] using (hSameD (ξ b) (hOn b)).1
    · simp only [shiftPointsOn, hb, if_false, add_zero]; exact differentiableOn_const _
  · have hM := ((hMeanStatement B c W hpl hax.a3).2 i 1 le_rfl 1 (const_one_mem_lenK W i)).2.2.2.2
    refine hM (OpenShiftStrip W c i) (fun w => a₀ + ∑ b, sh (chG W (shiftPointsOn A ξ w b)) (α b)) M₀ (isOpen_St W c i) ?_ ?_
    · intro p
      simp only [Pi.add_apply, Finset.sum_apply]
      refine (DifferentiableOn.fun_sum fun b _ => ?_).const_add _
      have e : (fun w => sh (chG W (shiftPointsOn A ξ w b)) (α b) p) =
          fun w => pr (Pi.single (bar p) 1) (sh (chG W (shiftPointsOn A ξ w b)) (α b)) :=
        funext fun w => apply_eq_pairing_single_bar hbar _ p
      rw [e]; exact hprD _ (single_support_finite _) b (α b)
    · intro w hw p
      refine hBall (shiftPointsOn A ξ w) (fun k => ⟨3 / 2 * W.ι i + |w.re|, ?_, ?_⟩) p
      · exact In_mono (In_shift (hIn (ξ k) (hOn k)) _) (by linarith [abs_ite_re A k w])
      · have := abs_re_St W c i hw hι hιy
        have := re_alpha_nonneg c hα hy0 k
        linarith
  · have : (fun w => ∫ o, ∏ b, W.Γs i (α b) (kindPointMembers (shiftPointsOn A ξ w b)) o ∂W.μΩ i) = fun _ => ∫ _o, (1 : ℂ) ∂W.μΩ i := by
      funext w; congr 1; funext o; simp [hΓ]
    rw [this]; exact differentiableOn_const _
end diff

end ArtinGaloisProofs.IdlePieceShift
