import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem definiteUnitaryFormCount_of_dimBound_of_indexBound (hD : ConstituentDimBound) (hC : IndexLeLevelDimension) : DefiniteUnitaryFormCount := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀
  intros
  let := UnitaryBaseChange.DefiniteFrameBoxes.dS (k : Type) n
  let := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra (k : Type) n
  have hctx : LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ := by
    unfold LevelCountHypotheses
    repeat' (first | assumption | apply And.intro)
  have h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB := Finset.notMem_empty _
  have hsp : UnitaryLift.cP w₁ ≠ w₁ := by apply_assumption; assumption
  obtain ⟨c, hc⟩ := hD k n unr so l M i (by assumption) (by assumption) (by assumption)
  refine ⟨c, fun m m' θ hm hmm' hθ hθ' => ?_⟩
  obtain ⟨r, Ny, σ, hind, hy, hle⟩ := hC k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hctx h₁ m m' θ hm hmm' hθ hθ'
  have hb : ∀ y, Module.finrank ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ (Ny y))) ≤
      c * ArtinGalois.UnitaryFormCount.mlt m θ (σ y w₁) :=
    fun y => (hc w₁ h₁ m θ (Ny y) (σ y) hsp (hy y).1 (hy y).2.1).2
  let T := {y : Fin r // ArtinGalois.UnitaryFormCount.mlt m θ (σ y w₁) ≠ 0}
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨Fintype.card T, fun i => Ny (e.symm i).1, fun i => σ (e.symm i).1, ?_, ?_, ?_⟩
  · have hinj : Function.Injective fun i : Fin (Fintype.card T) => ((e.symm i : T) : Fin r) :=
      fun i j h => e.symm.injective (Subtype.ext h)
    exact hind.comp hinj
  · intro i
    obtain ⟨h1, h2, h3, h4⟩ := hy (e.symm i).1
    exact ⟨h1, h2, (e.symm i).2, h3, h4⟩
  · have hs1 : ∑ i : Fin (Fintype.card T), ArtinGalois.UnitaryFormCount.mlt m θ (σ (e.symm i).1 w₁) = ∑ t : T, ArtinGalois.UnitaryFormCount.mlt m θ (σ t.1 w₁) :=
      Equiv.sum_comp e.symm (fun t : T => ArtinGalois.UnitaryFormCount.mlt m θ (σ t.1 w₁))
    have hs2 : ∑ t : T, ArtinGalois.UnitaryFormCount.mlt m θ (σ t.1 w₁) = ∑ y, ArtinGalois.UnitaryFormCount.mlt m θ (σ y w₁) := by
      have h0 : ∑ i : {y : Fin r // ¬ ArtinGalois.UnitaryFormCount.mlt m θ (σ y w₁) ≠ 0}, ArtinGalois.UnitaryFormCount.mlt m θ (σ i.1 w₁) = 0 :=
        Finset.sum_eq_zero fun i _ => not_not.mp i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (fun y => ArtinGalois.UnitaryFormCount.mlt m θ (σ y w₁) ≠ 0), h0, add_zero]
    refine hle.trans ((Finset.sum_le_sum fun y _ => hb y).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, hs1, hs2]

end ArtinAllFieldsProofs.EligibleFormCount.Count
