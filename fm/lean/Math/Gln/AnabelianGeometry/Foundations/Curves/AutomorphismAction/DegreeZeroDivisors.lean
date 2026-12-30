import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.RationalPoints

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem ovr_map_automorphism {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C)
    {L : IntermediateField K Ω} (hL : k0 K k Ω ≤ L) {U : Submodule Ω C.F} (hU : C.IsSpannedOverSubfield L U) :
    C.IsSpannedOverSubfield L (U.map γ.toLinearEquiv.toLinearMap) := by
  have hs : (γ.toLinearEquiv.toLinearMap) '' ((U : Set C.F) ∩ C.FunctionSubfieldOver L) =
      ((U.map γ.toLinearEquiv.toLinearMap : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver L := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxU, hxL⟩, rfl⟩
      exact ⟨⟨x, hxU, rfl⟩, aut_mem_functions_of_rational hγ hL x hxL⟩
    · rintro ⟨⟨x, hxU, rfl⟩, hy⟩
      exact ⟨x, ⟨hxU, (mem_FL_iff_apply_mem_FL hγ hL x).2 hy⟩, rfl⟩
  unfold Cv.IsSpannedOverSubfield at hU ⊢
  conv_lhs => rw [hU]
  rw [Submodule.map_span, hs]

theorem divisor_push_single₂ {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (n : ℤ) :
    B.HDiv.push (ka γ) (Finsupp.single V n) = Finsupp.single (B.HPlace.push (ka γ) V) n := by
  simp [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

theorem push_mem_prin {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) {y : C.Dv} (hy : y ∈ B.Prin Ω C.F) :
    B.HDiv.push (ka γ) y ∈ B.Prin Ω C.F := by
  obtain ⟨f, hf, hD⟩ := hy
  refine ⟨γ f, (map_ne_zero γ).2 hf, fun W t ht => ?_⟩
  obtain ⟨V0, rfl⟩ : ∃ V0, B.HPlace.push (ka γ) V0 = W := ⟨_, B.HPlace.push_inv (ka γ) W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀]
  have := hD V0 _ (B.IsUnif.of_push (ka γ) V0 ht)
  simpa [ka] using this

theorem divisor_push_mem_div0 {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) {X : C.Dv} (hX : X ∈ B.DegreeZeroDivisors Ω C.F) :
    B.HDiv.push (ka γ) X ∈ B.DegreeZeroDivisors Ω C.F := by
  have h : (B.degHom Ω C.F) X = 0 := hX
  show (B.degHom Ω C.F) (B.HDiv.push (ka γ) X) = 0
  change (B.HDiv.push (ka γ) X).deg = 0
  rw [deg_push_aut]
  exact h

end PadicSections.G.Mv
