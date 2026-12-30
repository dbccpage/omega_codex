import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.BoundaryExtension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing

theorem exists_bdry_uniformizer {p : ℕ} (O : Type) [CommRing O] [IsScal p O] :
    ∃ π : O, maximalIdeal O = Ideal.span {π} ∧ IsDomain (𝕆 O) ∧ IsDiscreteValuationRing (𝕆 O) := by
  have := IsScal.isDomain (p := p) (O := O)
  have := IsScal.isDVR (p := p) (O := O)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hm := hπ.maximalIdeal_eq
  refine ⟨π, hm, inferInstance, ?_⟩
  have hmax : maximalIdeal (𝕆 O) = Ideal.span {algebraMap O (𝕆 O) π} := by
    rw [𝕆.maximalIdeal_eq, hm, Ideal.map_span, Set.image_singleton]
  have hf : ¬ IsField (𝕆 O) := fun h => by
    have h0 : algebraMap O (𝕆 O) π = 0 := by
      have := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
      rwa [hmax, Ideal.span_singleton_eq_bot] at this
    have h1 := congrArg (𝕆.coeff (R := O) 0) h0
    rw [← 𝕆.of_C, 𝕆.coeff_of, (𝕆.isLinear_coeff (R := O) 0).map_zero] at h1
    simp at h1
    exact hπ.ne_zero h1
  have hp : (maximalIdeal (𝕆 O)).IsPrincipal := ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (𝕆 O) hf).out 1 5 rfl rfl).2 hp

end ArtinAllFieldsProofs.ArcExistence
