import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.UniqueSolution
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem mem_sub_point_iff_frame_laurentCoeff_eq_zero (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {Z : C.Dv} {f : C.F} (hf : f ∈ B.LSp Z)
    (V : C.CurvePlace₂) : f ∈ B.LSp (Z - C.pnt V) ↔ C.cf V (Φ.t V) (Z V) f = 0 := by
  rw [← forall_coeff_eq_zero_iff_mem_riemannRochSpace hc Φ hf]
  constructor
  · intro h
    exact h ⟨(V, Z V), by rw [sub_point_apply_self]; omega, le_refl _⟩
  · intro h0 x
    have h1 := x.2
    by_cases hW : x.1.1 = V
    · have h2 : x.1.2 = Z V := by
        have h3 := h1.1
        rw [hW, sub_point_apply_self] at h3
        have h4 := h1.2
        rw [hW] at h4
        omega
      rw [hW, h2]
      exact h0
    · exfalso
      have h3 := h1.1
      rw [sub_point_apply_of_ne Z hW] at h3
      exact absurd h1.2 (not_le.2 h3)

theorem exists_riemannRochSpace_add_point_eq_of_special [IsAlgClosed Ω] (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {D : C.Dv}
    (hdeg : D.deg = (C.g : ℤ) - 1) (hℓ : C.ℓ D ≠ 0) :
    ∃ V : C.CurvePlace₂, B.LSp (D + C.pnt V) = B.LSp D := by
  have hdg := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  obtain ⟨Kc, -, hRR⟩ := PadicSections.G.RiemannRochInterpolation.canon hC.1 hC.2.1
  set Y := Kc - D with hY
  have hfin : ∀ A : C.Dv, FiniteDimensional Ω (B.LSp A) := fun A => (hC.2.1.1 A).1
  have hRD := hRR D
  rw [hdeg, ← hY] at hRD
  have hYD : Module.finrank Ω (B.LSp Y) = C.ℓ D := by
    show Module.finrank Ω (B.LSp Y) = Module.finrank Ω (B.LSp D)
    omega
  have hYne : B.LSp Y ≠ ⊥ := by
    intro hb
    apply hℓ
    rw [← hYD, hb, finrank_bot]
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hYne
  obtain ⟨Dω, hDω⟩ := PadicSections.G.fontaineMazurCompatibleSystem₂_div hC.1 hω0
  obtain ⟨V, hV⟩ := PadicSections.G.fontaineMazurCompatibleSystem₂_avoid hC.1 (Dω.support ∪ Y.support)
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hV
  have hnot : ω ∉ B.LSp (Y - C.pnt V) := by
    intro hm
    have hin := curveDivisor_inL_of_mem_riemannRochSpace hm V (Φ.t V) (Φ.ht V)
    rw [sub_point_apply_self, hV.2] at hin
    have hlt : V.1.valuation ω < 1 := by
      refine lt_of_le_of_lt hin ?_
      simpa using (Φ.ht V).1
    have := (PadicSections.G.fontaineMazurCompatibleSystem₂_lt_iff hC.1 hDω V).1 hlt
    rw [hV.1] at this
    omega
  have hle : B.LSp (Y - C.pnt V) ≤ B.LSp Y := riemannRochSpace_LSp_mono (divisor_sub_point_le Y V)
  have hlt : B.LSp (Y - C.pnt V) < B.LSp Y := lt_of_le_of_ne hle fun h => hnot (h ▸ hω)
  have hrk := Submodule.finrank_lt_finrank_of_lt hlt
  have hRV := hRR (D + C.pnt V)
  have hK : Kc - (D + C.pnt V) = Y - C.pnt V := by rw [hY]; abel
  rw [hK, PadicSections.G.RiemannRochInterpolation.deg_add, hdeg] at hRV
  have hpd : B.HDiv.deg (C.pnt V) = 1 := deg_single_one_of_place_deg_one₂ hdg V
  rw [hpd] at hRV
  have hsub : B.LSp D ≤ B.LSp (D + C.pnt V) := riemannRochSpace_LSp_mono (by
    intro W; simp [pnt, Finsupp.single_apply]; split_ifs <;> omega)
  refine ⟨V, (Submodule.eq_of_le_of_finrank_le hsub ?_).symm⟩
  have : (Module.finrank Ω (B.LSp (D + C.pnt V)) : ℤ) ≤ C.ℓ D := by
    change _ ≤ ((Module.finrank Ω (B.LSp D) : ℕ) : ℤ)
    change Module.finrank Ω (B.LSp Y) = Module.finrank Ω (B.LSp D) at hYD
    omega
  change _ ≤ ((Module.finrank Ω (B.LSp D) : ℕ) : ℤ) at this
  exact_mod_cast this

end Cv

end PadicSections.G.ThetaVarieties
