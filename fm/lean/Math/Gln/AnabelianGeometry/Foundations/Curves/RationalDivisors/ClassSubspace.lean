import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.MinimalTwist

noncomputable section

open Classical Pointwise

namespace PadicSections.G.ThetaVarieties

theorem UX_eq_riemannRochSpace {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (C : Cv K Ω)
    (hC : C.IsCurveModel) (X : C.Dv) (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (y : C.Dv) (f₀ : C.F) (hf0 : f₀ ≠ 0)
    (hDf : B.IsDivOf Ω C.F f₀ y) (hE : 0 ≤ X + C.nInf (C.rX X) + y) :
    C.RiemannRochProductSpace X = B.LSp (C.nInf (3 * (C.g : ℤ)) - (X + C.nInf (C.rX X) + y)) := by
  have hl1 := (ell_add_nInf_rX_eq_one C hC X hX).1
  have hf : f₀ ∈ B.LSp (X + C.nInf (C.rX X)) := by
    rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅, ← mul_one f₀, RiemannRochSpaceMembership₂.inL_mul_iff_inL_add_of_isDivOf hDf]
    intro V t ht
    rw [map_one]
    have h0 : (0 : ℤ) ≤ (X + C.nInf (C.rX X) + y) V := hE V
    have := (RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht (m := 0) (n := -((X + C.nInf (C.rX X) + y) V))).2 (by omega)
    rwa [zpow_zero] at this
  have hspan : B.LSp (X + C.nInf (C.rX X)) = Submodule.span Ω {f₀} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨f₀, hf⟩ : B.LSp (X + C.nInf (C.rX X)))
        (fun h => hf0 (congrArg Subtype.val h))).1 hl1 ⟨w, hw⟩
      have : c • f₀ = w := congrArg Subtype.val hc
      rw [← this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f₀)
    · rw [Submodule.span_le]; simpa using hf
  show B.LSp (X + C.nInf (C.rX X)) * B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) = _
  rw [hspan, ← Submodule.span_eq (B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X)),
    Submodule.span_mul_span]
  have key : ∀ h : C.F, B.InL (C.nInf (3 * (C.g : ℤ)) - (X + C.nInf (C.rX X) + y)) (f₀ * h) ↔
      B.InL (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) h := by
    intro h
    rw [RiemannRochSpaceMembership₂.inL_mul_iff_inL_add_of_isDivOf hDf]
    have e : C.nInf (3 * (C.g : ℤ)) - (X + C.nInf (C.rX X) + y) + y =
        C.nInf (3 * (C.g : ℤ) - C.rX X) - X := by
      simp only [Cv.nInf, sub_smul]; abel
    rw [e]
  have hset : ({f₀} : Set C.F) * (B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) : Set C.F) =
      (B.LSp (C.nInf (3 * (C.g : ℤ)) - (X + C.nInf (C.rX X) + y)) : Set C.F) := by
    ext x
    simp only [Set.singleton_mul, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.2 ((key h).2 (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hh))
    · intro hx
      refine ⟨f₀⁻¹ * x, RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.2 ((key _).1 ?_), ?_⟩
      · rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]; exact RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hx
      · rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
  rw [hset, Submodule.span_eq]

end PadicSections.G.ThetaVarieties
