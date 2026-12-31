import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerValuation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G
namespace RiemannRochExistencePlaces

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem riemannRochSpace_mono₁₃ (C : Cv K Ω) {E E' : C.Dv} (h : E ≤ E') : B.LSp E ≤ B.LSp E' := by
  intro f hf
  rw [PadicSections.V.CPMove_mem] at hf ⊢
  intro V t ht
  refine le_trans (hf V t ht) ?_
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).2 (by have := h V; omega)

theorem deg_nInf [IsAlgClosed Ω] (C : Cv K Ω) (hM : C.IsCurveModel) (N : ℤ) : B.HDiv.deg (C.nInf N) = N := by
  have h1 := (PadicSections.V.CBaseT_base Ω C.F hM.1).2.2.2.2.2.1 C.inf
  unfold Cv.nInf
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, PadicSections.V.CPMove_deg_single, h1]
  simp

theorem deg_pointDivisor_of_isAlgClosed [IsAlgClosed Ω] (C : Cv K Ω) (hM : C.IsCurveModel) (W : C.CurvePlace₂) : B.HDiv.deg (C.pnt W) = 1 := by
  have h1 := (PadicSections.V.CBaseT_base Ω C.F hM.1).2.2.2.2.2.1 W
  unfold Cv.pnt
  rw [PadicSections.V.CPMove_deg_single, h1]
  simp

theorem exists_lt (C : Cv K Ω) (hM : C.IsCurveModel) {E E' : C.Dv} (h : E ≤ E') (hl : C.ℓ E < C.ℓ E') :
    ∃ x ∈ B.LSp E', x ∉ B.LSp E := by
  by_contra hc
  push_neg at hc
  haveI := (hM.2.1.1 E).1
  have : C.ℓ E' ≤ C.ℓ E := Submodule.finrank_mono hc
  omega

theorem exists_fin {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hM : C.IsCurveModel) (N : ℕ)
    (hN : 2 * C.g + 1 ≤ N) (W : C.CurvePlace₂) (hW : W ≠ C.inf) (τ : C.F) (hτ : B.IsUnif W τ) :
    ∃ x ∈ B.LSp (C.nInf N), W.1.valuation τ ^ 2 < W.1.valuation x ∧ W.1.valuation x ≤ W.1.valuation τ := by
  haveI := hU.2.2.1
  set A := C.nInf N - C.pnt W with hA
  set B' := C.nInf N - C.pnt W - C.pnt W with hB'
  have hBA : B' ≤ A := fun V => by
    simp only [hA, hB', Finsupp.sub_apply, Cv.pnt, Finsupp.single_apply]; split_ifs <;> omega
  have hAN : A ≤ C.nInf N := fun V => by
    simp only [hA, Finsupp.sub_apply, Cv.pnt, Finsupp.single_apply]; split_ifs <;> omega
  have hdA : B.HDiv.deg A = N - 1 := by
    rw [hA, PadicSections.V.CPMove_deg_sub, deg_nInf C hM, deg_pointDivisor_of_isAlgClosed C hM]
  have hdB : B.HDiv.deg B' = N - 2 := by
    rw [hB', PadicSections.V.CPMove_deg_sub, PadicSections.V.CPMove_deg_sub, deg_nInf C hM, deg_pointDivisor_of_isAlgClosed C hM]; ring
  have hlA := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hM A (by rw [hdA]; omega)
  have hlB := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hM B' (by rw [hdB]; omega)
  obtain ⟨x, hxA, hxB⟩ := exists_lt C hM hBA (by rw [hdA] at hlA; rw [hdB] at hlB; omega)
  refine ⟨x, riemannRochSpace_mono₁₃ C hAN hxA, ?_, ?_⟩
  · rw [PadicSections.V.CPMove_mem] at hxB
    simp only [B.InL, not_forall, not_le] at hxB
    obtain ⟨V, t, ht, hlt⟩ := hxB
    rw [PadicSections.V.CPMove_mem] at hxA
    by_cases hVW : V = W
    · subst hVW
      have e : -(B' V) = 2 := by
        simp [hB', Cv.nInf, Cv.pnt, Finsupp.single_apply, hW]
      rw [e, DerivationRegularUniformizer.unif_val_eq V ht hτ] at hlt
      simpa using hlt
    · exfalso
      have e : B' V = A V := by
        simp [hA, hB', Cv.pnt, Finsupp.single_apply, Ne.symm hVW]
      rw [e] at hlt
      exact absurd (hxA V t ht) (not_le.2 hlt)
  · rw [PadicSections.V.CPMove_mem] at hxA
    have h := hxA W τ hτ
    have e : -(A W) = 1 := by simp [hA, Cv.nInf, Cv.pnt, Finsupp.single_apply, hW]
    rw [e, zpow_one] at h
    exact h

theorem exists_inf {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hM : C.IsCurveModel) (N : ℕ)
    (hN : 2 * C.g ≤ N) (τ : C.F) (hτ : B.IsUnif C.inf τ) :
    ∃ x ∈ B.LSp (C.nInf N), C.inf.1.valuation τ ^ (-(N : ℤ) + 1) < C.inf.1.valuation x ∧
      C.inf.1.valuation x ≤ C.inf.1.valuation τ ^ (-(N : ℤ)) := by
  haveI := hU.2.2.1
  have hBA : C.nInf ((N : ℤ) - 1) ≤ C.nInf N := fun V => by
    simp only [Cv.nInf, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> omega
  have hlA := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hM (C.nInf N) (by rw [deg_nInf C hM]; omega)
  have hlB := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hM (C.nInf ((N : ℤ) - 1)) (by rw [deg_nInf C hM]; omega)
  rw [deg_nInf C hM] at hlA hlB
  obtain ⟨x, hxA, hxB⟩ := exists_lt C hM hBA (by omega)
  refine ⟨x, hxA, ?_, ?_⟩
  · rw [PadicSections.V.CPMove_mem] at hxB
    simp only [B.InL, not_forall, not_le] at hxB
    obtain ⟨V, t, ht, hlt⟩ := hxB
    rw [PadicSections.V.CPMove_mem] at hxA
    by_cases hV : V = C.inf
    · subst hV
      have e : -(C.nInf ((N : ℤ) - 1) C.inf) = -(N : ℤ) + 1 := by simp [Cv.nInf]; ring
      rw [e, DerivationRegularUniformizer.unif_val_eq C.inf ht hτ] at hlt
      exact hlt
    · exfalso
      have e : C.nInf ((N : ℤ) - 1) V = C.nInf (N : ℤ) V := by
        simp [Cv.nInf, Finsupp.single_apply, Ne.symm hV]
      rw [e] at hlt
      exact absurd (hxA V t ht) (not_le.2 hlt)
  · rw [PadicSections.V.CPMove_mem] at hxA
    have h := hxA C.inf τ hτ
    have e : -(C.nInf (N : ℤ) C.inf) = -(N : ℤ) := by simp [Cv.nInf]
    rw [e] at h
    exact h

end RiemannRochExistencePlaces
end PadicSections.G
