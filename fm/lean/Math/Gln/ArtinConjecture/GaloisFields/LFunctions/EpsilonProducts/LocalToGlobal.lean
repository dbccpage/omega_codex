import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.LocalProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonLocalToGlobal
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces

variable {k : Fld} [NumberField k] [IsCMField k]

def chosenPlaceBelow (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Pl k := if Chosen w then w else conjOf w

theorem chosen_chosenPlaceBelow (w : RamanujanSelberg.Pl k) : Chosen (chosenPlaceBelow w) := by
  unfold chosenPlaceBelow
  split_ifs with h
  · exact h
  · exact (ArtinGaloisProofs.g1true.chosen_or w).resolve_left h

def down (w : RamanujanSelberg.Pl k) : (places k).V := ⟨chosenPlaceBelow w, chosen_chosenPlaceBelow w⟩

def ab (v : (places k).V) : Finset (RamanujanSelberg.Pl k) := {v.1, conjOf v.1}

theorem mem_ab_down (w : RamanujanSelberg.Pl k) : w ∈ ab (down w) := by
  show w ∈ ({chosenPlaceBelow w, conjOf (chosenPlaceBelow w)} : Finset (RamanujanSelberg.Pl k))
  unfold chosenPlaceBelow
  split_ifs with h
  · simp
  · simp [ArtinGaloisProofs.g1true.conjOf_conjOf]

theorem down_of_mem {v : (places k).V} {w : RamanujanSelberg.Pl k} (h : w ∈ ab v) : down w = v := by
  have hv : Chosen v.1 := v.2
  unfold ab at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  apply Subtype.ext
  show chosenPlaceBelow w = v.1
  rcases h with rfl | rfl
  · unfold chosenPlaceBelow
    rw [if_pos hv]
  · unfold chosenPlaceBelow
    split_ifs with h
    · exact ArtinGaloisProofs.g1true.conjOf_of_chosen hv h
    · exact ArtinGaloisProofs.g1true.conjOf_conjOf v.1

section body
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem core (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ)
    (hL : EpsLocB T gc g n Tw M r) (hC : EpsChgB T gc g n Tw M r) : GlobalEpsilonCommonFactor T gc g n Tw M r := by
  intro hU hO c
  obtain ⟨κ, hκ0, hκc, hi⟩ := hC c
  refine ⟨κ, hκ0, hκc, fun i => ?_⟩
  obtain ⟨⟨Z', hZ'⟩, hprod⟩ := hi i
  have hN : ∀ v t, familyEpsilonPart T gc g n r Tw M i v c t =
      ∏ w ∈ ab v, ∏ a, localEpsilonDesignatedMember Tw g i (c.2.1 a) w (line M t a) := fun v t => hL hU hO i c v t
  refine ⟨Z'.image down, ?_, ?_⟩
  · intro v hv t
    rw [hN]
    refine Finset.prod_eq_one fun w hw => hZ' w (fun hwZ => hv (Finset.mem_image.2 ⟨w, hwZ, down_of_mem hw⟩)) t
  · intro t
    rw [Finset.prod_congr rfl (fun v _ => hN v t), ← Finset.prod_biUnion, ← hprod t]
    · symm
      apply finprod_eq_prod_of_mulSupport_subset
      intro w hw
      have hwZ : w ∈ Z' := by
        by_contra hn
        exact hw (hZ' w hn t)
      exact Finset.mem_biUnion.2 ⟨down w, Finset.mem_image.2 ⟨w, hwZ, rfl⟩, mem_ab_down w⟩
    · intro v _ v' _ hne
      exact Finset.disjoint_left.2 fun w hw hw' => hne ((down_of_mem hw).symm.trans (down_of_mem hw'))
end body
end ArtinGaloisProofs.EpsilonLocalToGlobal
