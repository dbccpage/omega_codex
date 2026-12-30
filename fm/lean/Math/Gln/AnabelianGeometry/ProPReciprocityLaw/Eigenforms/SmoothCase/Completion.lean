import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open Filter Topology IntermediateField

theorem continuous_krullTopology_of_eventually_fixed {E k Ω : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Field k] [Field Ω] [Algebra k Ω] (π : E →* Gal(Ω/k)) (h : ∀ x, ∀ᶠ e in 𝓝 1, π e x = x) : Continuous π := by
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨L, _, hL⟩ := hU
  let b := Module.finBasis k L
  exact (eventually_all.2 fun i => h (b i)).mono fun e he => hL <| LinearMap.congr_fun <|
    b.ext (f₁ := (π e).toLinearMap ∘ₗ L.val.toLinearMap) (f₂ := L.val.toLinearMap) he

theorem exists_completion {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (f : K →+* PadicAlgCl p) :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ (∀ x, f x ∈ L) ∧
      _root_.fixingSubgroup Gal(PadicAlgCl p/ℚ_[p]) (Set.range f) = L.fixingSubgroup :=
  ⟨_, AnabelianReciprocityLaw.Weights.CurvePlace.finiteDimensional_adjoin_range f, fun x => subset_adjoin _ _ ⟨x, rfl⟩,
    le_antisymm ((le_iff_le _ _).1 (adjoin_le_iff.2 fun x hx σ => σ.2 ⟨x, hx⟩))
      fun _ hσ x => hσ ⟨x, subset_adjoin _ _ x.2⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
