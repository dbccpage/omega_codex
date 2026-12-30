import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.ValueOfSum

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem nInf_apply_of_ne {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (N : ℤ)
    {V : C.CurvePlace₂} (hV : V ≠ C.inf) : C.nInf N V = 0 := by
  simp [Cv.nInf, Ne.symm hV]

theorem nInf_apply_inf {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (N : ℤ) :
    C.nInf N C.inf = N := by
  simp [Cv.nInf]

theorem exists_function_pole_only_at_infinity : ExistsFunctionPoleOnlyAtInfinity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hg1 : 1 ≤ C.g := hC.2.2.1
  have hsp := hC.2.2.2.2.2.2.2.2.2.2 (2 * C.g)
  by_contra hno
  push Not at hno
  have hsub : ∀ t ∈ (B.LSp (C.nInf ((2 * C.g : ℕ) : ℤ)) : Set C.F) ∩ C.F₀,
      t ∈ B.LSp (C.nInf (2 * (C.g : ℤ) - 1)) := by
    rintro t ⟨htL, ht0⟩
    have hreg : ∀ V : C.CurvePlace₂, V ≠ C.inf → t ∈ V.1 := fun V hV =>
      mem_place_of_mem_riemannRochSpace hF V htL (nInf_apply_of_ne C _ hV)
    have hinf : t ∈ C.inf.1 := by
      by_contra h
      obtain ⟨V, hV, htV⟩ := hno t ht0 h
      exact htV (hreg V hV)
    rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅]
    intro V π hπ
    by_cases hV : V = C.inf
    · rw [hV] at hπ ⊢
      rw [nInf_apply_inf]
      exact ((C.inf.1.valuation_le_one_iff t).2 hinf).trans (one_le_valuation_uniformizer_zpow_neg C.inf hπ (by omega))
    · rw [nInf_apply_of_ne C _ hV, neg_zero, zpow_zero]
      exact (V.1.valuation_le_one_iff t).2 (hreg V hV)
  have hle : B.LSp (C.nInf ((2 * C.g : ℕ) : ℤ)) ≤ B.LSp (C.nInf (2 * (C.g : ℤ) - 1)) := by
    rw [hsp]; exact Submodule.span_le.2 hsub
  have hfd := (hC.2.1.1 (C.nInf (2 * (C.g : ℤ) - 1))).1
  have hm := Submodule.finrank_mono hle
  have e1 := ell_multiple_infinity C hC ((2 * C.g : ℕ) : ℤ) (by push_cast; omega)
  have e2 := ell_multiple_infinity C hC (2 * (C.g : ℤ) - 1) le_rfl
  unfold Cv.ℓ at e1 e2
  push_cast at e1
  have ec : ((2 * C.g : ℕ) : ℤ) = 2 * (C.g : ℤ) := by push_cast; ring
  rw [ec] at hm
  omega

end PadicSections.G.ThetaVarieties
