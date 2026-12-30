import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SeparatingStatements
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem algebraMap_mul_mem_span_range {F K L : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra F L] (y : F)
    {w : L} (hw : w ∈ Submodule.span K (Set.range (algebraMap F L))) :
    algebraMap F L y * w ∈ Submodule.span K (Set.range (algebraMap F L)) := by
  have h : Submodule.span K (Set.range (algebraMap F L)) ≤
      (Submodule.span K (Set.range (algebraMap F L))).comap (LinearMap.mulLeft K (algebraMap F L y)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨y * x, map_mul _ _ _⟩
  exact h hw

theorem poleCombinationSpan_of_hypotheses (hS : ExistsSeparatingTranscendental) (hD : IntegralMultiplierIntoSpan) (hP : PoleClearingMultiplier) : PoleCombinationSpan := by
  intro κ F K L _ _ _ _ _ _ _ _ hκ hK hF hL hE hc g hg
  obtain ⟨s, hs, hfd, hsep⟩ := hS κ F hκ hF
  obtain ⟨e, he0, he⟩ := hD κ F K L hκ hK hF hL hE hc s hs hfd hsep
  obtain ⟨q, hq0, hq⟩ := hP κ F K L hκ hK hF hL hc s hs g hg
  have h1 := algebraMap_mul_mem_span_range (K := K) (e * q)⁻¹ (he _ hq)
  have he' : algebraMap F L e ≠ 0 := (map_ne_zero _).2 he0
  have hq' : algebraMap F L q ≠ 0 := (map_ne_zero _).2 hq0
  have h2 : algebraMap F L (e * q)⁻¹ * (algebraMap F L e * (algebraMap F L q * g)) = g := by
    rw [map_inv₀, map_mul]
    field_simp
  rwa [h2] at h1
end PadicSections.G.LocalCurveModels
