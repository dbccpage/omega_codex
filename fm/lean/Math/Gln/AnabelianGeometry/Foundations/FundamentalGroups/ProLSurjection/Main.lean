import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.OntoFreeProL
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.FreeProLCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.GeneratorRank
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.TopologicalGenerators

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

theorem deckSurjectionBijective_of_kummer_of_free (hP4 : kummerCharactersOfPuncturedLine) (hFr : TraceFormulaFiniteLevelParts.GaloisGroupFreeProL) : deckSurjectionBijective := by
  intro l n hl hn k₁ k₂ _ _ _ _ hl1 hl2 hCI a a' ha ha' F _ _ _ ⟨al⟩ f hf hs
  have : Fact l.Prime := ⟨hl⟩
  have hB : twBase k₁ (RatFunc k₁) (AlgebraicClosure (RatFunc k₁)) l :=
    ⟨inferInstance, RatFuncLinearPrimes.isFunField, inferInstance, inferInstance, hl, hl1⟩
  obtain ⟨-, hCpt, hTD, hPro⟩ :=
    galois_towerGroup_isProL k₁ (RatFunc k₁) (AlgebraicClosure (RatFunc k₁)) l (ptS a) hB
  have hB' : twBase k₂ (RatFunc k₂) (AlgebraicClosure (RatFunc k₂)) l :=
    ⟨inferInstance, RatFuncLinearPrimes.isFunField, inferInstance, inferInstance, hl, hl2⟩
  obtain ⟨-, hCpt', hTD', -⟩ :=
    galois_towerGroup_isProL k₂ (RatFunc k₂) (AlgebraicClosure (RatFunc k₂)) l (ptS a') hB'
  have hD := card_characters_deck_puncturedLine hP4 k₁ l hl1 n hn a ha
  obtain ⟨y, hy⟩ := cgTopGen_holds l (MarkedLineGaloisGroup l a) (n - 1) hl hPro hD
  obtain ⟨-, d, b, hb⟩ := hFr k₂ (RatFunc k₂) (AlgebraicClosure (RatFunc k₂)) l (ptS a')
    inferInstance hCI RatFuncLinearPrimes.isFunField inferInstance inferInstance hl2
    (towerHypothesis_cuspPlaces_of_ptNorm hn a' ha') ⟨_, pointToPlace_mem_cusps a' ⟨0, by omega⟩⟩
  have hd : d = n - 1 := by
    have h1 := card_characters_of_freeProL hl hb
    have h2 := card_characters_deck_puncturedLine hP4 k₂ l hl2 n hn a' ha'
    unfold CgD at h1 h2
    exact Nat.pow_right_injective hl.two_le (h1.symm.trans h2)
  subst hd
  let f' : MarkedLineGaloisGroup l a →* MarkedLineGaloisGroup l a' := al.symm.toMulEquiv.toMonoidHom.comp f
  have hf' : Continuous f' := al.symm.continuous.comp hf
  have hs' : Function.Surjective f' := al.symm.surjective.comp hs
  have hbij := bijective_of_surjective_onto_freeProL hl hb hPro y hy f' hf' hs'
  have hfe : (f : MarkedLineGaloisGroup l a → F) = al ∘ f' := by
    funext x
    show f x = al (al.symm (f x))
    exact (al.apply_symm_apply (f x)).symm
  rw [hfe]
  exact al.bijective.comp hbij

theorem of_P4 (hP4 : kummerCharactersOfPuncturedLine) : deckSurjectionBijective :=
  deckSurjectionBijective_of_kummer_of_free hP4 TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds

end HR
end G
end PadicSections
