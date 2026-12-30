import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.CharacterFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.TameReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem artin_unramifiedHeckeCharOfGaloisChar_of (hR : ArtinReciprocityCharacters) : UnramifiedHeckeCharOfGaloisChar := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M ch hH ka' _ hK'
    r hcard hfin j pi' hpi'
  have hHo : IsOpen ((preimageSubgroupGalois N C : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
    refine Subgroup.isOpen_mono (fun x hx => ?_) hNo
    show QuotientGroup.mk' N x ∈ C
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact C.one_mem
  obtain ⟨hmul, hemb, hrange⟩ := galoisGroupFixedFieldEmbedding_holds K (preimageSubgroupGalois N C) hHo j
  obtain ⟨-, -, hin, -, -, htop⟩ := valuationPullbackCompatibility_holds p K (preimageSubgroupGalois N C) j
  let Jh : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* HE.GK K :=
    ⟨⟨OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j, by ext x; simp [jm_apply₃]⟩, hmul⟩
  have hmem : ∀ g, QuotientGroup.mk' N (Jh g) ∈ C := by
    intro g
    have : Jh g ∈ Set.range (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j) := ⟨g, rfl⟩
    rw [hrange] at this
    exact this
  let ψC : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* C :=
    { toFun := fun g => ⟨QuotientGroup.mk' N (Jh g), hmem g⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp }
  let et := η.comp ψC
  have hval : ∀ g, (et g : PadicAlgCl l) = extendCharByOneGalois N C η (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g) := by
    intro g
    simp only [extendCharByOneGalois]
    rw [dif_pos (show ((OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g : HE.GK K) : HE.GK K ⧸ N) ∈ C from hmem g)]
    rfl
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) p :=
    charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).injective p
  have : CharP ka' p := inferInstance
  have hpos : 0 < Nat.card C := Nat.card_pos
  have hone : ∀ g, Jh g ∈ N → ψC g = 1 := by
    intro g hg
    exact Subtype.ext ((QuotientGroup.eq_one_iff _).2 hg)
  have het : et ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (Nat.card C) := by
    refine ⟨?_, ?_, ?_⟩
    · refine Subgroup.isOpen_mono (H₁ := N.comap Jh) (fun g hg => ?_)
        (hNo.preimage hemb.continuous)
      rw [MonoidHom.mem_ker]
      show η (ψC g) = 1
      rw [hone g hg, map_one]
    · intro w hw _ i hi
      have hi' := (hin i w).1 hi
      have hjv : OpenSubgroupUniqueness.transportClosureValuationSubring j w ≠ ⊤ := fun h => hw ((htop w).2 h)
      show η (ψC i) = 1
      rw [hone i (hNi _ hjv _ hi'), map_one]
    · intro g
      show η (ψC g) ^ Nat.card C = 1
      rw [← map_pow, pow_card_eq_one', map_one]
  obtain ⟨chη, hchη, hG⟩ := hR l p hp hlp ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK' pi' hpi' ∅ (Nat.card C) hpos
    (Or.inr rfl) et het
  refine ⟨chη, hchη.1, fun y => ?_, hchη.2⟩
  rw [← hval, hG.2.2 y (by simp) (frX y) (isFrobeniusOverPlace_chosenFrobenius hp hK' y)]

end FunctionFieldLFunctionRoots
end G
end PadicSections
