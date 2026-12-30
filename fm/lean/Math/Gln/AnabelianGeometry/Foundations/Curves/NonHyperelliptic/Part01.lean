import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonHyperelliptic.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem DegreeTwoDivisors.eff1 {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : B.IsFunField Ω F) {E : B.HDiv Ω F} (h0 : 0 ≤ E) (h1 : E.deg = 1) :
    ∃ V, E = Finsupp.single V 1 := by
  have hs : (E.sum fun _ n => n) = 1 := by rw [← DivisorDegreeRank.divisor_deg_eq_sum_coeff hF]; exact h1
  have hE : E ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨V, hV⟩ := Finsupp.support_nonempty_iff.mpr hE
  refine ⟨V, ?_⟩
  have hV1 : 1 ≤ E V := by
    have := h0 V; have := Finsupp.mem_support_iff.mp hV
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *; omega
  set G := E - Finsupp.single V 1 with hGdef
  have hG0 : ∀ W, 0 ≤ G W := by
    intro W
    have := h0 W
    simp only [hGdef, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Finsupp.coe_zero,
      Pi.zero_apply] at *
    split_ifs with hW
    · subst hW; omega
    · omega
  have hGd : (G.sum fun _ n => n) = 0 := by
    rw [← DivisorDegreeRank.divisor_deg_eq_sum_coeff hF, hGdef, DivisorDegreeRank.divisor_deg_sub₁₀, h1, DivisorDegreeRank.divisor_deg_single_eq_coeff hF]
    norm_num
  have hG : G = 0 := by
    ext W
    by_contra hW
    have hWs : W ∈ G.support := Finsupp.mem_support_iff.mpr hW
    have : G W ≤ G.sum fun _ n => n :=
      Finset.single_le_sum (f := fun W => G W) (fun W _ => hG0 W) hWs
    have := hG0 W
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hW
    omega
  exact sub_eq_zero.mp hG


theorem DegreeTwoDivisors.pt {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) {D : C.Dv} (hD : D.deg = 2) {f₀ f₁ : C.F} (h₀ : f₀ ∈ B.LSp D)
    (h₁ : f₁ ∈ B.LSp D) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hind : ∀ c : Ω, f₁ - algebraMap Ω C.F c * f₀ ≠ 0) (V : C.CurvePlace₂) :
    ∃ (V' : C.CurvePlace₂) (h : C.F) (Dh : C.Dv), h ≠ 0 ∧ B.IsDivOf Ω C.F h Dh ∧
      Dh + D = Finsupp.single V 1 + Finsupp.single V' 1 := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have hvt0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have key : ∃ h : C.F, h ∈ B.LSp D ∧ h ≠ 0 ∧
      V.1.valuation h ≤ V.1.valuation t ^ (-(D V)) * V.1.valuation t := by
    set g := f₁ / f₀ with hg
    by_cases hgV : g ∈ V.1
    · set c := C.vl V g
      have hc := C.valuation_sub_placeValue_lt_one_of_mem hF inferInstance V hgV
      refine ⟨f₁ - algebraMap Ω C.F c * f₀, ?_, hind c, ?_⟩
      · exact Submodule.sub_mem _ h₁ (by
          rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c h₀)
      · have he : f₁ - algebraMap Ω C.F c * f₀ = f₀ * (g - algebraMap Ω C.F c) := by
          rw [hg, mul_sub, mul_div_cancel₀ _ hf₀, mul_comm]
        rw [he, map_mul]
        exact mul_le_mul' ((RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.mp h₀) V t ht) (ht.2 _ hc)
    · have hgv : 1 < V.1.valuation g := by
        rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hgV
      have hg0 : g ≠ 0 := by rintro h0; rw [h0, map_zero] at hgv; exact absurd hgv (by simp)
      refine ⟨f₀, h₀, hf₀, ?_⟩
      have he : f₀ = f₁ * g⁻¹ := by rw [hg, inv_div, mul_div_cancel₀ _ hf₁]
      have hlt : V.1.valuation g⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgv
      rw [he, map_mul]
      exact mul_le_mul' ((RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.mp h₁) V t ht) (ht.2 _ hlt)
  obtain ⟨h, hhL, hh0, hhv⟩ := key
  obtain ⟨Dh, hDh⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 h hh0
  have heff := DivisorDegreeRank.add_nonneg_of_mem_riemannRochSpace_of_isDivOf hF hhL hDh
  have hV : -(D V) + 1 ≤ Dh V := by
    have := hDh V t ht
    rw [this, ← zpow_add_one₀ hvt0] at hhv
    exact (RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht).mp hhv
  have hE0 : 0 ≤ Dh + D - Finsupp.single V 1 := by
    intro W
    have := heff W
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply] at *
    split_ifs with hW
    · subst hW; omega
    · omega
  have hE1 : (Dh + D - Finsupp.single V 1).deg = 1 := by
    rw [DivisorDegreeRank.divisor_deg_sub₁₀, DivisorDegreeRank.divisor_deg_add₁₁, deg_principal_divisor_eq_zero hF hh0 hDh, hD,
      DivisorDegreeRank.divisor_deg_single_eq_coeff hF]
    norm_num
  obtain ⟨V', hV'⟩ := DegreeTwoDivisors.eff1 hF hE0 hE1
  exact ⟨V', h, Dh, hh0, hDh, by rw [← hV', add_sub_cancel]⟩


theorem DegreeTwoDivisors.sum_single_add_single₂ {Ω F G : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup G]
    (π : B.HPlace Ω F → G) (V V' : B.HPlace Ω F) :
    ((Finsupp.single V (1 : ℤ) + Finsupp.single V' 1).sum fun W n => n • π W) = π V + π V' := by
  rw [Finsupp.sum_add_index' (h := fun W (n : ℤ) => n • π W) (fun _ => zero_smul ℤ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp [Finsupp.sum_single_index]

theorem nonHyperellipticDegreeTwoPart_of_morphism (hMk : AlgebraicBaseChangeAuxiliaryB) : NonHyperellipticDegreeTwoPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hM hI hN hR hMd hJac D hD
  by_contra hlt
  push Not at hlt
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have : FiniteDimensional Ω (B.LSp D) := (hC.2.1.1 D).1
  have hlt' : 1 < Module.finrank Ω (B.LSp D) := hlt
  have : Nontrivial (B.LSp D) := Module.nontrivial_of_finrank_pos (R := Ω) (M := B.LSp D) (by omega)
  obtain ⟨x, hx0⟩ := exists_ne (0 : B.LSp D)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hlt' hx0
  have hpair := LinearIndependent.pair_iff.mp hxy
  have hf₀ : (x : C.F) ≠ 0 := fun e => hx0 (Subtype.ext e)
  have hind : ∀ c : Ω, (y : C.F) - algebraMap Ω C.F c * (x : C.F) ≠ 0 := by
    intro c e
    have := hpair (-c) 1 (by
      apply Subtype.ext
      show (((-c) • x + (1 : Ω) • y : B.LSp D) : C.F) = ((0 : B.LSp D) : C.F)
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, one_smul, Submodule.coe_zero,
        ← e, Algebra.smul_def, map_neg]
      ring)
    exact one_ne_zero this.2
  have hf₁ : (y : C.F) ≠ 0 := by
    intro e; apply hind 0; rw [e, map_zero, zero_mul, sub_zero]
  obtain ⟨T₀, hJ, hT₀⟩ := hJac p K k Ω hp hU C hMd
  obtain ⟨Φ, d, η, i, hJd⟩ := hJ
  obtain ⟨u, -, hu⟩ := (hMk p K k Ω hp hU C hC T₀ Φ d η i hJd h T hT).2 π hM
  have hΛ := hJd.2.2.2.2.1
  obtain ⟨Dh₀, hDh₀⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 _ hf₀
  have hdeg0 := deg_principal_divisor_eq_zero hF hf₀ hDh₀
  apply hN 1 one_ne_zero ((Dh₀ + D).sum fun W n => n • π W)
  intro V
  obtain ⟨V', g, Dg, hg0, hDg, hE⟩ :=
    DegreeTwoDivisors.pt C hF hD x.2 y.2 hf₀ hf₁ hind V
  refine ⟨V', ?_⟩
  have hP : Dg - Dh₀ ∈ B.Prin Ω C.F := (B.Prin Ω C.F).sub_mem ⟨g, hg0, hDg⟩ ⟨_, hf₀, hDh₀⟩
  have h0 : (Dg + D) - (Dh₀ + D) ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F _ = 0
    change ((Dg + D) - (Dh₀ + D)).deg = 0
    rw [add_sub_add_right_eq_sub, DivisorDegreeRank.divisor_deg_sub₁₀, deg_principal_divisor_eq_zero hF hg0 hDg, hdeg0, sub_zero]
  set X := i.symm ⟨_, h0⟩
  have hiX : (i X : C.Dv) = (Dg + D) - (Dh₀ + D) := by simp [X]
  have hXΛ : X ∈ T₀.Λ := (hΛ X).mpr (by rw [hiX, add_sub_add_right_eq_sub]; exact hP)
  have hcl : ZarhinThetaJacobians.cl T₀ X = 0 := (QuotientAddGroup.eq_zero_iff X).mpr hXΛ
  have := hu X
  rw [hcl, map_zero, hiX, Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), hE,
    DegreeTwoDivisors.sum_single_add_single₂] at this
  rw [one_smul]
  exact (sub_eq_zero.mp this.symm)

end PadicSections.G.Mv
