import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivision
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.LogarithmicDifferential
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.RationalCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.IndependentFamily
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree

noncomputable section

open Classical

namespace PadicSections.G.RationalDifferentialBasis

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.PDivisionStatements

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem iter_lin {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (m : ℕ) (f : C.F) :
    (⇑Δ.dr)^[m] f = (((Δ.dr : C.F →ₗ[Ω] C.F)) ^ m) f := by
  rw [Module.End.pow_apply]
  rfl

theorem iterate_derivation_mem_rationalFunctionField {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω)
    (hd : ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L) (m : ℕ) : ∀ f ∈ C.FunctionSubfieldOver L, (⇑Δ.dr)^[m] f ∈ C.FunctionSubfieldOver L := by
  induction m with
  | zero => intro f hf; exact hf
  | succ m ih =>
    intro f hf
    rw [Function.iterate_succ_apply']
    exact hd _ (ih f hf)

theorem exists_rational_basis_canonical_space {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω) (hK : C.IsSpannedOverSubfield L (B.LSp Δ.K₀))
    (hfd : FiniteDimensional Ω (B.LSp Δ.K₀)) (hℓ : C.ℓ Δ.K₀ = C.g) :
    ∃ h : Fin C.g → C.F, (∀ j, h j ∈ C.FunctionSubfieldOver L) ∧ LinearIndependent Ω h ∧
      Submodule.span Ω (Set.range h) = B.LSp Δ.K₀ := by
  set S := (B.LSp Δ.K₀ : Set C.F) ∩ C.FunctionSubfieldOver L with hS
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent Ω S
  have hspanK : Submodule.span Ω b = B.LSp Δ.K₀ := by rw [hspan, ← hK]
  let W := B.LSp Δ.K₀
  have hbW : ∀ x : b, (x : C.F) ∈ W := fun x => (hbS x.2).1
  let v : b → W := fun x => ⟨x, hbW x⟩
  have hliW : LinearIndependent Ω v := by
    apply LinearIndependent.of_comp W.subtype
    exact hli
  have : Finite b := hliW.finite
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = C.g := by
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspanK] at this
    unfold Cv.ℓ at hℓ
    rw [← this, hℓ]
  let e : b ≃ Fin C.g := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => (e.symm j : C.F), fun j => (hbS (e.symm j).2).2, ?_, ?_⟩
  · exact hli.comp _ e.symm.injective
  · have hr : Set.range (fun j => (e.symm j : C.F)) = b := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact (e.symm j).2
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    rw [hr, hspanK]

end PadicSections.G.RationalDifferentialBasis
