import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Statements

noncomputable section

namespace PadicSections.G.ConjugateValuationBound

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.ValuationBoundedElements PadicSections.G.MinpolyDegreeBoundStatements

theorem std_fix (p d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    (σ : k →ₐ[MvRatFuncZMod p d] k) (E : ℕ) (γ : k) (hγ : γ ∈ standardBoundingSet p d k E) : σ γ = γ := by
  classical
  simp only [standardBoundingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hγ
  rcases hγ with rfl | ⟨j, rfl⟩
  · exact map_one σ
  · rw [map_pow]
    congr 1
    exact σ.commutes _

theorem boundedUnderConjugation_holds : BoundedUnderConjugation := by
  intro p _ d k _ _ σ E y hy w
  obtain ⟨γ, hγ, hle⟩ := hy (w.comap (σ : k →+* k))
  refine ⟨γ, hγ, ?_⟩
  rw [ValuationSubring.valuation_le_iff] at hle ⊢
  obtain ⟨a, ha⟩ := hle
  refine ⟨⟨σ a, a.2⟩, ?_⟩
  rw [← std_fix p d k σ E γ hγ]
  change σ (a : k) * σ γ = σ y
  rw [← map_mul, ha]

end PadicSections.G.ConjugateValuationBound
