import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.resEx
open LocalCorrespondence

theorem exists_map (x y : LF) (e : Ext x y) :
    ∃ ψ : y.W →* x.W, (∀ w', e.Im w' (ψ w')) ∧ (∀ w' w, e.Im w' w → w = ψ w') ∧
      ∀ (n : ℕ) (ρ : x.W →* Mat n), IsOpen {w | ρ w = 1} → IsOpen {w' | ρ (ψ w') = 1} := by
  obtain ⟨M, M', l, -, -, -, hI⟩ := LocalCorrespondence.exAll' x y e
  have hsub := (WeilDeligneTheory.weil.sub _ _ l).1
  have hle : M'.pt.W ≤ M.pt.W := fun g hg => (hsub.le hg).1
  let ι : M'.pt.W →* M.pt.W := Subgroup.inclusion hle
  let ψ : y.W →* x.W := M.θ.symm.toMonoidHom.comp (ι.comp M'.θ.toMonoidHom)
  have hψ : ∀ w', ((M.θ (ψ w') : M.pt.W) : CharactersWithLocalConditions.G) = (M'.θ w' : CharactersWithLocalConditions.G) := by
    intro w'
    simp [ψ, ι]
  refine ⟨ψ, fun w' => (hI _ _).2 (hψ w'), fun w' w hw => ?_, fun n ρ hρ => ?_⟩
  · apply M.θ.injective
    apply Subtype.ext
    rw [hψ w']
    exact (hI _ _).1 hw
  · change IsOpen {w' | (ρ.comp ψ) w' = 1}
    rw [M'.sm n (ρ.comp ψ)]
    obtain ⟨N, hN, hA⟩ := (M.sm n ρ).1 hρ
    refine ⟨N, hN, fun g hgI hgN => ?_⟩
    have hII : ((ι g : M.pt.W) : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P := by
      have h1 := hgI
      simp only [WeilDeligneTheory.LocalInertiaGroup, Subgroup.mem_inf] at h1 ⊢
      refine ⟨?_, ?_⟩
      · rw [l.2]; exact h1.1
      · exact IntermediateField.fixingSubgroup_antitone l.1 h1.2
    have := hA (ι g) hII hgN
    simpa [ψ] using this

end ArtinGaloisProofs.resEx

theorem ArtinGalois.UnramifiedRestrictionExistence.resEx_holds : ArtinGalois.UnramifiedRestrictionExistence.ResEx := by
  unfold ArtinGalois.UnramifiedRestrictionExistence.ResEx
  intro x y j n V hN
  obtain ⟨ψ, -, huniq, hsm⟩ := ArtinGaloisProofs.resEx.exists_map x y j
  refine ⟨⟨V.ρ.comp ψ, 0, hsm n V.ρ V.smooth, IsNilpotent.zero, fun w => by simp, fun w => V.ss (ψ w)⟩, ?_⟩
  refine ⟨1, ?_, fun w' w hw => ?_⟩
  · simp [hN]
  · rw [huniq w' w hw]
    simp
