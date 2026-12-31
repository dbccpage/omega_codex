import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.GammaFactorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.PrescribedHeckeCharacters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalFactorPoleOrder BaseChangeAndInduction.Ar
theorem infE (I : AutomorphicTensorProduct.In) (M : TotallyRealFunctoriality.MbX) (sb : SchwartzTwoVariableClosure) (fz : DoubleTateEulerProduct) (lt : TateLocalFunctionalEquations) (lc : CharacterLocalFactors) : InfinitesimalCharacterDetermination := by
  intro L _ _ C l t S ξ A hC hM hR hN φ w
  have Il := LocalHarmonicAnalysis.locAll.2.1
  have uA : AutomorphicTensorProduct.Unit A := hM.1
  have rp : IsEmpty (RP L) := ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))⟩
  have hX : ∀ w, ∀ x ∈ complexPlaceParameters A w, |x.2.re| < 1 := fun w x hx => (abs_re_isobaricComplexParam_lt_half Il RankinSelbergTheory.H.MS_holds uA w x hx).trans (by norm_num)
  have hY : ∀ w, ∀ x ∈ CharacterPairParameters l t w, |x.2.re| < 1 := fun w x hx => by
    simp only [CharacterPairParameters, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  have cd : ∀ w, Multiset.card (complexPlaceParameters A w) = Multiset.card (CharacterPairParameters l t w) := fun w => by
    have e : Multiset.card (complexPlaceParameters A w) = rank A := by
      simp only [complexPlaceParameters, rank, Multiset.card_bind]
      exact congrArg _ (Multiset.map_congr rfl fun π _ => CMBaseChange.ArchimedeanSeparation.card_complexParameter Il π.f w)
    rw [e, hM.2.1]; simp [CharacterPairParameters]
  have hs := infinitesimalCharacter_eq_of_order_le (complexPlaceParameters A) (CharacterPairParameters l t) hX hY cd fun a _ => by
    obtain ⟨ν, τ, hν, hO, hco⟩ := exNu ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds S ξ hR a
    exact ⟨τ, ord_cmp I M sb fz lt lc C l t hC S A hM ν hν (hN ν hν hO) a τ ⟨fun w => isEmptyElim w, hco⟩⟩
  have hw : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e0 : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding w.1
  have e1 : InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding) = w.1 := (InfinitePlace.mk_conjugate_eq _).trans e0
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    rw [isobaricInfChar_eq_ite, if_pos (by rw [e0])]
    have ew : (⟨InfinitePlace.mk w.1.embedding, IsTotallyComplex.isComplex _⟩ : CP L) = w := Subtype.ext e0
    rw [ew]
    exact (hs w).1
  · subst e
    have ne : ComplexEmbedding.conjugate w.1.embedding ≠ (InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding)).embedding := fun h => by
      rw [e1] at h
      exact hw (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 h))
    rw [isobaricInfChar_eq_ite, if_neg ne]
    have ew : (⟨InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding), IsTotallyComplex.isComplex _⟩ : CP L) = w := Subtype.ext e1
    rw [ew]
    exact (hs w).2
end CyclicBaseChange.E
