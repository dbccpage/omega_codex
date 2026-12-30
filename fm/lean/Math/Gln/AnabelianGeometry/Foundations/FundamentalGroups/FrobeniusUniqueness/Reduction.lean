import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.Coefficients

noncomputable section

namespace PadicSections
namespace G
namespace UniquenessFromCoefficients

open B TowerReductionStatements ReductionCoefficientVectors FrattiniFrame

theorem reducesToFrameCoefficients_mono {p l g n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {F : Subgroup E} {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
    [Algebra L A] {S : Fin n → HPlace (HE.Cl K) L} {al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F} {t : L}
    {m e j B : ℕ} [Fintype (F ⧸ frattiniSeries₂ F l m)]
    {y : (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m)) →₀ ℕ) → HE.Cl K} {S₁ S₂ : Set (ValuationSubring K)}
    (h : ReducesToFrameCoefficients p F l g S al t m e j B y S₁) (hs : S₁ ⊆ S₂) : ReducesToFrameCoefficients p F l g S al t m e j B y S₂ :=
  fun u hu hb => h u hu (fun h' => hb (hs h'))

theorem solutionsDifferByFrobenius_of (h1 : SolutionCoefficientsRelated) (h2 : CoefficientVectorExistence) (h4 : TowerIsoOverFrobeniusPower) (hM : AuxiliaryStatementEight) (hF : FixedSeparatingElement) : CurveSolutionUniqueness.SolutionsDifferByFrobenius := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπc hπs c S₀ hS₀ hinn PL hPL hden hfr
    L A _ _ _ _ S al mA L' A' _ _ _ _ S' al' mA' hs hs' hnm
  obtain ⟨t, ht, hft⟩ := hF p n g hp hn ka K hK L A S hs.1 mA hs.2.2.1
  obtain ⟨t', ht', hft'⟩ := hF p n g hp hn ka K hK L' A' S' hs'.1 mA' hs'.2.2.1
  have hmc := hM p l n g hp hl hpl hn ka K hK E π hπc hπs c S₀ hS₀ hinn PL hPL hden hfr L A S al mA hs
  have hmc' := hM p l n g hp hl hpl hn ka K hK E π hπc hπs c S₀ hS₀ hinn PL hPL hden hfr L' A' S' al' mA' hs'
  obtain ⟨T₀, hT₀, hrel⟩ := h1 p l n g hp hl hpl hn ka K hK E π c L A S al mA L' A' S' al' mA' hs hs'
    t t' ht hft ht' hft'
  refine h4 p l n g hp hl hpl hn ka K hK E π hπc hπs c S₀ hS₀ hinn PL hPL hden hfr L A S al mA L' A' S' al' mA'
    hs hs' hnm t t' ht hft ht' hft' (fun m e j B _ => ?_) ⟨T₀, hT₀, hrel⟩
  obtain ⟨y, S₁, hf1, hy⟩ := h2 p l n g hp hl hpl hn ka K hK E π.ker c L A S al hmc t ht m e j B
  obtain ⟨y', S₂, hf2, hy'⟩ := h2 p l n g hp hl hpl hn ka K hK E π.ker c L' A' S' al' hmc' t' ht' m e j B
  exact ⟨y, y', S₁ ∪ S₂, hf1.union hf2, reducesToFrameCoefficients_mono hy Set.subset_union_left,
    reducesToFrameCoefficients_mono hy' Set.subset_union_right⟩

end UniquenessFromCoefficients
end G
end PadicSections
