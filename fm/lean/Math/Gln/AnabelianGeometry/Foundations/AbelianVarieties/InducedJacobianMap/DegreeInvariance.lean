import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.Rationality
import Gln.AnabelianGeometry.Foundations.Curves.Frames.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section C

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem place_push_inv_push (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) :
    B.HPlace.push (ka γ⁻¹) (B.HPlace.push (ka γ) V) = V := by
  apply Subtype.ext
  ext x
  simp [B.HPlace.push, ka, ValuationSubring.mem_comap, AlgEquiv.aut_inv]

theorem place_push_push_inv (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) :
    B.HPlace.push (ka γ) (B.HPlace.push (ka γ⁻¹) V) = V := by
  apply Subtype.ext
  ext x
  simp [B.HPlace.push, ka, ValuationSubring.mem_comap, AlgEquiv.aut_inv]

theorem valuation_push_le_iff (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (a b : C.F) :
    (B.HPlace.push (ka γ) V).1.valuation (γ a) ≤ (B.HPlace.push (ka γ) V).1.valuation (γ b) ↔
      V.1.valuation a ≤ V.1.valuation b := by
  rw [B.HPlace.push_le_iff]
  change V.1.valuation (γ.symm (γ a)) ≤ V.1.valuation (γ.symm (γ b)) ↔ _
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

theorem isUnif_push_aut (γ : C.F ≃ₐ[Ω] C.F) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) :
    B.IsUnif (B.HPlace.push (ka γ) V) (γ t) := by
  have h : B.IsUnif (B.HPlace.push (ka γ⁻¹) (B.HPlace.push (ka γ) V)) t := by
    rw [place_push_inv_push]; exact ht
  have := B.IsUnif.of_push (ka γ⁻¹) (B.HPlace.push (ka γ) V) h
  change B.IsUnif _ ((γ⁻¹).symm t) at this
  simpa [AlgEquiv.aut_inv] using this

theorem inL_push_aut (γ : C.F ≃ₐ[Ω] C.F) (D : C.Dv) (f : C.F) (h : B.InL D f) :
    B.InL (B.HDiv.push (ka γ) D) (γ f) := by
  intro W t ht
  set V := B.HPlace.push (ka γ⁻¹) W with hV
  have hW : W = B.HPlace.push (ka γ) V := (place_push_push_inv γ W).symm
  have ht' : B.IsUnif V (γ⁻¹ t) := by
    have := isUnif_push_aut γ⁻¹ (V := W) ht
    rw [← hV] at this; exact this
  have e1 : γ (γ⁻¹ t) = t := by simp [AlgEquiv.aut_inv]
  have hD : B.HDiv.push (ka γ) D W = D V := by rw [hW]; exact B.HDiv.push_apply _ D V
  rw [hD]
  have h1 := h V (γ⁻¹ t) ht'
  rw [← map_zpow₀] at h1
  rw [← e1, ← map_zpow₀, ← map_zpow₀ γ]
  rw [hW]
  exact (valuation_push_le_iff γ V f _).2 h1

theorem inL_iff_inL_push_aut (γ : C.F ≃ₐ[Ω] C.F) (D : C.Dv) (f : C.F) :
    B.InL D f ↔ B.InL (B.HDiv.push (ka γ) D) (γ f) := by
  refine ⟨inL_push_aut γ D f, fun h => ?_⟩
  have := inL_push_aut γ⁻¹ _ _ h
  have e1 : γ⁻¹ (γ f) = f := by simp [AlgEquiv.aut_inv]
  have e2 : B.HDiv.push (ka γ⁻¹) (B.HDiv.push (ka γ) D) = D := by
    simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
    rw [← Finsupp.mapDomain_comp]
    have : (B.HPlace.push (ka γ⁻¹) ∘ B.HPlace.push (ka γ)) = id := funext (place_push_inv_push γ)
    rw [this, Finsupp.mapDomain_id]
  rw [e1, e2] at this
  exact this

theorem mem_riemannRochSpace_iff_push (γ : C.F ≃ₐ[Ω] C.F) (D : C.Dv) (f : C.F) :
    f ∈ B.LSp D ↔ γ f ∈ B.LSp (B.HDiv.push (ka γ) D) := by
  rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅, RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅]
  exact inL_iff_inL_push_aut γ D f

theorem map_riemannRochSpace_eq_push (γ : C.F ≃ₐ[Ω] C.F) (D : C.Dv) :
    (B.LSp D).map γ.toLinearEquiv.toLinearMap = B.LSp (B.HDiv.push (ka γ) D) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_riemannRochSpace_iff_push γ D y).1 hy
  · intro hx
    refine ⟨γ.symm x, ?_, by simp⟩
    change γ.symm x ∈ B.LSp D
    rw [mem_riemannRochSpace_iff_push γ D, AlgEquiv.apply_symm_apply]
    exact hx

theorem ell_push_aut (γ : C.F ≃ₐ[Ω] C.F) (D : C.Dv) :
    C.ℓ (B.HDiv.push (ka γ) D) = C.ℓ D := by
  unfold Cv.ℓ
  rw [← map_riemannRochSpace_eq_push γ D]
  exact LinearEquiv.finrank_map_eq γ.toLinearEquiv (B.LSp D)

theorem deg_push_aut (γ : C.F ≃ₐ[Ω] C.F) (D : C.Dv) :
    (B.HDiv.push (ka γ) D).deg = D.deg :=
  B.HDiv.deg_push B.placeDegreeAutInvariant_holds _ D

end C

end PadicSections.G.Mv
