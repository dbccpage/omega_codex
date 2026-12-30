import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem zKOfGenEx_holds : ExistsGenus := fun k F _ _ _ _ hF => (PadicSections.V.CBaseT_base k F hF).1

theorem universalDomainFiniteExtension_holds : UniversalDomainFiniteExtension := by
  intro p K K₂ k Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ hUm _
  obtain ⟨h1, h2, h3, h4⟩ := hUm
  have := h1
  have := h2
  refine ⟨charP_of_injective_algebraMap (algebraMap K K₂).injective p, ?_, h3, h4⟩
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K k := IsAlgClosure.isAlgebraic
  exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) K₂⟩

theorem zKOfFg_holds : FiniteExtensionFG := by
  intro K K₂ _ _ _ hfd hs
  obtain ⟨s, hs⟩ := hs
  let b := Module.finBasis K K₂
  refine ⟨s.image (algebraMap K K₂) ∪ Finset.univ.image b, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hK : ∀ c : K, algebraMap K K₂ c ∈
      Subfield.closure (((s.image (algebraMap K K₂) ∪ Finset.univ.image b : Finset K₂)) : Set K₂) := by
    intro c
    have hc : c ∈ Subfield.closure (s : Set K) := hs ▸ Subfield.mem_top c
    have hle : Subfield.closure (s : Set K) ≤ (Subfield.closure
        (((s.image (algebraMap K K₂) ∪ Finset.univ.image b : Finset K₂)) : Set K₂)).comap
        (algebraMap K K₂) := by
      rw [Subfield.closure_le]
      intro c hc
      exact Subfield.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)))
    exact hle hc
  have hb : ∀ i, b i ∈
      Subfield.closure (((s.image (algebraMap K K₂) ∪ Finset.univ.image b : Finset K₂)) : Set K₂) :=
    fun i => Subfield.subset_closure (by simp)
  rw [← b.sum_repr x]
  exact Subfield.sum_mem _ fun i _ => by rw [Algebra.smul_def]; exact Subfield.mul_mem _ (hK _) (hb i)

theorem zKOfRes_holds : AutRestrictsToConstants := by
  intro p K₂ k Ω _ _ _ _ _ _ _ hUm σ
  have := hUm.2.1
  exact ⟨σ.restrictNormal k, fun c => AlgEquiv.restrictNormal_commutes σ k c⟩

end PadicSections.G.ZarhinThetaJacobians
