import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem grpExD_holds : GrpExD := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hD
  letI := UnitaryBaseChange.DefiniteFrameBoxes.dS (↥k) n
  letI := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra (↥k) n
  have hn : 1 ≤ n := hC.1
  have hp : (p : NumberField.RingOfIntegers k) ∈ w₁.asIdeal := hC.2.2.2.2.2.2.1
  have hne : UnitaryLift.cP w₁ ≠ w₁ := hC.2.2.2.2.2.1 w₁ hp
  obtain ⟨hij, -, hmul, -, hdec, hcomm, -⟩ := hD k n unr so w₁ h₁ hn hne
  let Z := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so
  let j : AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁ →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := MonoidHom.mk' (fun x => unitaryElementAtSplitPlace Z w₁ h₁ x) hmul
  let q : ∀ w : AdelicSymplecticBasics.Pl k, UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* (UnitaryBaseChange.LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)ˣ := fun w => (UnitaryBaseChange.prW w).comp (Subgroup.subtype _)
  let pr : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁ := (Z.gl h₁).comp (q w₁)
  let T : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := (q w₁).ker ⊓ (q (UnitaryLift.cP w₁)).ker
  refine ⟨{ j := j, pr := pr, T := T, U' := T ⊓ ⨅ w, (Z.K w).comap (q w),
            hj := fun x => rfl, hpr := fun g => rfl, hT := fun g => Iff.rfl,
            hU' := fun g => ?_, D := ⟨hij, ?_, ?_, ?_⟩ }⟩
  · show g ∈ T ⊓ ⨅ w, (Z.K w).comap (q w) ↔ _
    rw [Subgroup.mem_inf, Subgroup.mem_iInf]
    exact Iff.rfl
  · intro g
    obtain ⟨h, h1, h2, h3⟩ := hdec g
    exact ⟨h, ⟨h1, h2⟩, h3⟩
  · intro x h hh
    exact hcomm x h hh.1 hh.2
  · intro g hg
    show Z.gl h₁ (UnitaryBaseChange.prW w₁ g.1) = 1
    have hg1 : UnitaryBaseChange.prW w₁ g.1 = 1 := hg.1
    rw [hg1, map_one]

end ArtinAllFieldsProofs.EligibleFormCount.Count
