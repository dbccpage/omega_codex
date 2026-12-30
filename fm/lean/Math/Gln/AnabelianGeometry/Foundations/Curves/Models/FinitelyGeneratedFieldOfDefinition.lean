import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem FinitelyGeneratedDefinitionField.fg {K k : Type} [Field K] [Field k] [Algebra K k]
    (hs : ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) (K₁ : IntermediateField K k)
    [FiniteDimensional K K₁] : ∃ s : Finset K₁, Subfield.closure (s : Set K₁) = ⊤ := by
  obtain ⟨s, hs⟩ := hs
  let b := Module.finBasis K K₁
  refine ⟨s.image (algebraMap K K₁) ∪ Finset.univ.image b, ?_⟩
  set S := Subfield.closure ((s.image (algebraMap K K₁) ∪ Finset.univ.image b : Finset K₁) : Set K₁)
  have hK : ∀ c : K, algebraMap K K₁ c ∈ S := by
    have hle : Subfield.closure (s : Set K) ≤ S.comap (algebraMap K K₁) := by
      rw [Subfield.closure_le]
      intro c hc
      exact Subfield.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)))
    intro c
    exact hle (hs ▸ Subfield.mem_top c)
  have hb : ∀ i, b i ∈ S := fun i => Subfield.subset_closure (by simp)
  rw [eq_top_iff]
  intro x _
  rw [← b.sum_repr x]
  refine Subfield.sum_mem _ (fun i _ => ?_)
  rw [Algebra.smul_def]
  exact Subfield.mul_mem _ (hK _) (hb i)

open PadicSections.G.ThetaVarieties in
theorem FinitelyGeneratedDefinitionField.fmK (hFmE : FmE) {p : ℕ} (hp : p.Prime) {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hs : ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) (hU : IsUniversalDomain p K k Ω) (hU' : IsUniversalDomain p k k Ω)
    (K₁ : IntermediateField K k) [FiniteDimensional K K₁] {Fk : Type} [Field Fk] [Algebra k Fk]
    (M : CurveModelData k Ω Fk) (F₀ : Subfield Fk) (hok : M.ok) (hKf : ZarhinThetaJacobians.Kf (k := k) K₁ F₀) :
    ∃ (L : Subfield k) (F₁ : Subfield M.C.F), SL p L ∧ IsSeparableOverFinitelyGenerated L ∧ IsFormOver₂ M.C L F₁ := by
  have : IsScalarTower K₁ k Ω := inferInstance
  have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have : CharP K p := hU.1
  have hU₁ : IsUniversalDomain p K₁ k Ω :=
    ⟨charP_of_injective_algebraMap (algebraMap K K₁).injective p,
      { isAlgClosed := hU.2.1.isAlgClosed, isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) (L := K₁) (A := k) },
      hU.2.2.1, hU.2.2.2⟩
  exact hFmE p K₁ k Ω hp (FinitelyGeneratedDefinitionField.fg hs K₁) hU₁ hU' Fk M F₀ hok hKf

end PadicSections.G.Mv
