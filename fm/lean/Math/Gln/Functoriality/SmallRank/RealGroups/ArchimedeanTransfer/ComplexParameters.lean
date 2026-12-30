import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.CyclicCompletions
open NumberField
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem infChar_eq_pPart_param (π : Cusp K (Fin n)) (φ : K →+* ℂ) : π.inf φ = pz (π.parameterAtEmbedding φ) := by
  unfold Cusp.inf Cusp.parameterAtEmbedding
  split_ifs <;> simp [pz, antiholomorphicExponents, Multiset.map_map, sub_eq_add_neg, neg_div]
theorem embeddingParam_eq_of_sameInf (I : T.LocInf) {π π' : Cusp K (Fin n)} (h : RankinSelbergTheory.SameInf π π') (φ : K →+* ℂ) :
    π.parameterAtEmbedding φ = π'.parameterAtEmbedding φ := by
  have hR : ∀ w, π.parR w = π'.parR w := fun w => by
    obtain ⟨M, h1, h2⟩ := h.1 w
    exact (LocalHarmonicAnalysis.Lr.parR_comp I h2 _).1 ((LocalHarmonicAnalysis.Lr.parR_comp I h1 _).2 rfl)
  have hC : ∀ w, π.parC w = π'.parC w := fun w => by
    obtain ⟨M, h1, h2⟩ := h.2 w
    exact (LocalHarmonicAnalysis.Lr.parC_iff_eq_of_irrGK_maps I h2 _).1 ((LocalHarmonicAnalysis.Lr.parC_iff_eq_of_irrGK_maps I h1 _).2 rfl)
  unfold Cusp.parameterAtEmbedding
  split_ifs <;> simp [hR, hC]
end BaseChangeAndInduction.Ar
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions
theorem sameInf_of_infChar_eq_and_infChar_eq_pPart (H2 : RankinSelbergTheory.H2) : ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (π π' : Cusp k (Fin n)), 0 < n →
    π.Unitary → π'.Unitary → ((∀ φ, π.parameterAtEmbedding φ = π'.parameterAtEmbedding φ) ↔ RankinSelbergTheory.SameInf π π') ∧
    ((∀ φ, π.inf φ = π'.inf φ) → RankinSelbergTheory.SameInf π π') ∧ ∀ φ, π.inf φ = pz (π.parameterAtEmbedding φ) := by
  intro k _ _ n π π' _ u u'
  have ii : (∀ φ, π.inf φ = π'.inf φ) → RankinSelbergTheory.SameInf π π' := H2 k n π π' u u'
  exact ⟨⟨fun h => ii fun φ => by rw [Ar.infChar_eq_pPart_param, Ar.infChar_eq_pPart_param, h], fun h φ => Ar.embeddingParam_eq_of_sameInf LocalHarmonicAnalysis.locAll.2.1 h φ⟩,
    ii, Ar.infChar_eq_pPart_param π⟩
end BaseChangeAndInduction
