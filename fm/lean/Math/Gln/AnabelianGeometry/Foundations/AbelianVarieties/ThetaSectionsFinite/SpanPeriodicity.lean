import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionsFinite.EffectiveDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace SectionSpanPeriodicity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem jacobi [IsAlgClosed Ω] (hC : C.IsCurveModel) (X : C.Dv) (hX : X ∈ B.DegreeZeroDivisors Ω C.F) :
    ∃ w : Fin C.g → C.CurvePlace₂, ∃ y ∈ B.Prin Ω C.F, X + y = ∑ j, (C.pnt C.inf - C.pnt (w j)) := by
  have hF := hC.1
  have hgen := hC.2.1
  have hd1 : ∀ W : C.CurvePlace₂, B.degHom Ω C.F (C.pnt W) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun W => PadicSections.V.CPDeg1_main Ω C.F hF W)
  have hX0 : B.degHom Ω C.F X = 0 := hX
  have hdD : (C.g • C.pnt C.inf - X).deg = (C.g : ℤ) := by
    change B.degHom Ω C.F _ = _
    rw [map_sub, map_nsmul, hd1, hX0]; simp
  have hr := (hgen.1 (C.g • C.pnt C.inf - X)).2
  rw [hdD] at hr
  have hne : B.LSp (C.g • C.pnt C.inf - X) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hr; simp at hr
  obtain ⟨h, hh, h0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨Dh, hDh⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 h h0
  have hE := DivisorDegreeRank.add_nonneg_of_mem_riemannRochSpace_of_isDivOf hF hh hDh
  have hdh : Dh.deg = 0 := LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ inferInstance hC h0 hDh
  have hEd : (Dh + (C.g • C.pnt C.inf - X)).deg = (C.g : ℤ) := by
    change B.degHom Ω C.F _ = _
    rw [map_add]
    change Dh.deg + (C.g • C.pnt C.inf - X).deg = _
    rw [hdh, hdD]; ring
  obtain ⟨w, hw⟩ := EffectiveDecomposition.eff_decomp hF C.g _ hE hEd
  refine ⟨w, -Dh, neg_mem ⟨h, h0, hDh⟩, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hw]; abel

theorem span_rep
    (hcfl : ∀ (V : C.CurvePlace₂) (t : C.F), B.IsUnif V t → ∀ (j : ℤ) (b : Ω) (f f' : C.F),
      C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f')
    {T : ThetaVarietyData K Ω} (τ : C.CurvePlace₂ → C.F) (hτ : ∀ V, B.IsUnif V (τ V)) (e : C.CurvePlace₂ → T.M) (E : C.CurvePlace₂ → Ω)
    (Zf : T.M → C.Dv) (sgf : T.M → C.CurvePlace₂ → Ω) (L : IntermediateField K Ω) (S : Set (T.M → Ω))
    (hS : ∀ f ∈ S, ∀ Y, ∃ G ∈ B.LSp (Zf Y), ∀ V,
      f (Y + e V) = E V * sgf Y V * C.cf V (τ V) (Zf Y V) G) :
    ∀ f ∈ Submodule.span L S, ∀ Y, ∃ G ∈ B.LSp (Zf Y), ∀ V,
      f (Y + e V) = E V * sgf Y V * C.cf V (τ V) (Zf Y V) G := by
  have hcf0 : ∀ V j, C.cf V (τ V) j 0 = 0 := fun V j => by
    have h := hcfl V (τ V) (hτ V) j 1 0 0
    simp only [one_smul, add_zero, one_mul] at h
    simpa using h
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro Y; exact ⟨0, zero_mem _, fun V => by simp [hcf0]⟩
  | add x y _ _ hx hy =>
    intro Y
    obtain ⟨G1, hG1, h1⟩ := hx Y
    obtain ⟨G2, hG2, h2⟩ := hy Y
    refine ⟨G1 + G2, add_mem hG1 hG2, fun V => ?_⟩
    have h3 := hcfl V (τ V) (hτ V) (Zf Y V) 1 G1 G2
    rw [one_smul, one_mul] at h3
    rw [Pi.add_apply, h1 V, h2 V, h3]; ring
  | smul c x _ hx =>
    intro Y
    obtain ⟨G1, hG1, h1⟩ := hx Y
    refine ⟨(c : Ω) • G1, Submodule.smul_mem _ _ hG1, fun V => ?_⟩
    have h3 := hcfl V (τ V) (hτ V) (Zf Y V) (c : Ω) G1 0
    rw [add_zero, hcf0, add_zero] at h3
    rw [Pi.smul_apply, h1 V, h3, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring

theorem span_per {T : ThetaVarietyData K Ω} (L : IntermediateField K Ω) (S : Set (T.M → Ω)) (x1 x2 : T.M)
    (d1 d2 : Ω) (M : IntermediateField K Ω) (hLM : L ≤ M)
    (hS : ∀ f ∈ S, f x1 / d1 = f x2 / d2 ∧ f x2 / d2 ∈ M) :
    ∀ f ∈ Submodule.span L S, f x1 / d1 = f x2 / d2 ∧ f x2 / d2 ∈ M := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, add_div]
    exact ⟨by rw [hx.1, hy.1], add_mem hx.2 hy.2⟩
  | smul c x _ hx =>
    simp only [Pi.smul_apply, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_div_assoc]
    exact ⟨by rw [hx.1], mul_mem (hLM c.2) hx.2⟩

end SectionSpanPeriodicity

end PadicSections.G.ThetaVarieties
