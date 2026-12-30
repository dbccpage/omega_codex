import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]

theorem norm_algebraMap_integers_le_one (b : NormalClosureIntegers K) : ‖algebraMap (NormalClosureIntegers K) ℂ_[p] b‖ ≤ 1 := b.2.2

theorem isPoint_algebraMap_integers : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  have hmax : IsLocalRing.maximalIdeal (NormalClosureIntegers K) = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have lt1 : ‖algebraMap (NormalClosureIntegers K) ℂ_[p] π‖ < 1 := by
    by_contra h
    have e : ‖algebraMap (NormalClosureIntegers K) ℂ_[p] π‖ = 1 := le_antisymm (norm_algebraMap_integers_le_one π) (not_lt.1 h)
    have π0 : (π : PadicAlgCl p) ≠ 0 := fun z => hπ.ne_zero (Subtype.ext z)
    apply hπ.not_isUnit
    refine isUnit_iff_exists_inv.2 ⟨⟨(π : PadicAlgCl p)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ π0)⟩
    refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · exact (IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)).inv_mem (π.2.1)
    · show ‖algebraMap (PadicAlgCl p) ℂ_[p] (π : PadicAlgCl p)⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]
      have : ‖algebraMap (PadicAlgCl p) ℂ_[p] (π : PadicAlgCl p)‖ = 1 := e
      rw [this, inv_one]
  refine ⟨1, ‖algebraMap (NormalClosureIntegers K) ℂ_[p] π‖, norm_nonneg _, lt1, fun k a ha => ?_⟩
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul, norm_mul, map_pow, norm_pow, one_mul]
  exact mul_le_of_le_one_right (by positivity) (norm_algebraMap_integers_le_one b)

end ArtinAllFieldsProofs.AnalyticPairing
