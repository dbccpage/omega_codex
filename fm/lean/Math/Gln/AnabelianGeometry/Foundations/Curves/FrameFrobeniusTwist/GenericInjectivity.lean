import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.Statements

noncomputable section

open Classical

namespace PadicSections.G.ValuationLtOneComap

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

theorem valuation_lt_one_iff_mem_and_inv_notMem₁₄ {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x = 0 ∨ x⁻¹ ∉ A) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < A.valuation x := by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hx
    rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ hpos]
    simp only [hx, false_or]
    exact lt_iff_le_not_ge

theorem valuation_comap_lt_one_iff₁₁ {F F₁ : Type} [Field F] [Field F₁] (A : ValuationSubring F₁) (j : F →+* F₁) (x : F) :
    (A.comap j).valuation x < 1 ↔ A.valuation (j x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₁₄, valuation_lt_one_iff_mem_and_inv_notMem₁₄, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero_iff j j.injective]

theorem gp_und_of_gp (hMp0 : FunctionFieldMapProperties) (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel) (j : C.F →ₐ[Ω] C₁.F)
    (hj : CommutesWithGaloisLifts k C C₁ j) (P : C₁.CurvePlace₂) (hP : C₁.IsGenericPointOver (k0 k k Ω) P) : C.IsGenericPointOver (k0 k k Ω) (und j P) := by
  obtain ⟨-, hund, -, hFL, -⟩ := hMp0 p k k Ω hp hU C C₁ hC hC₁ j hj
  intro f hf hfc ⟨hfP, a, ha, hv⟩
  refine hP (j f) (hFL _ le_rfl f hf) ?_ ⟨?_, a, ha, ?_⟩
  · rintro ⟨b, hb, hbf⟩
    apply hfc
    refine ⟨b, hb, ?_⟩
    apply (j : C.F →+* C₁.F).injective
    have hc := j.commutes b
    simp only [AlgHom.coe_toRingHom] at hbf ⊢
    rw [hc]; exact hbf
  · have h3 : f ∈ (und j P).1 := hfP
    rw [hund P] at h3; exact h3
  · have h2 := hv
    rw [hund P, valuation_comap_lt_one_iff₁₁] at h2
    simpa [map_sub, j.commutes] using h2

theorem twist_genericInjectivity_of_hypotheses (hTwP : TwP) (hMp0 : FunctionFieldMapProperties) : PadicSections.G.TwistFrameStatements.I1T := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ i j hj T π hI
  obtain ⟨-, hbij, -⟩ := hTwP p k Ω hp hU C C₁ hC hC₁ i j hj
  intro n hn
  obtain ⟨h1, h2⟩ := hI n hn
  refine ⟨fun P V hP hPV => hbij.1 (h1 (und j P) (und j V)
    (gp_und_of_gp hMp0 p k Ω hp hU C C₁ hC hC₁ j hj.1 P hP) hPV), ?_⟩
  intro t ht
  apply h2 t
  intro W
  obtain ⟨V, rfl⟩ := hbij.2 W
  obtain ⟨V', hV'⟩ := ht V
  exact ⟨und j V', hV'⟩

end PadicSections.G.ValuationLtOneComap
