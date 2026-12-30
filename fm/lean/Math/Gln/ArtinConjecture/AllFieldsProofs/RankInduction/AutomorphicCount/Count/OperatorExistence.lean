import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.DoubleCosets.Representatives
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem heckeOperatorExistence_holds : HeckeOperatorExistence₂ := by
  classical
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hD G P b hOk
  let _ : StarRing (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := UnitaryBaseChange.DefiniteFrameBoxes.dS k n
  have _ : StarModule k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra k n
  have hb : b.1 ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB := by simp [UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame]
  have hn : 1 ≤ n := hC.1
  obtain ⟨hcp, hbw, hbcw, hb2, hpW⟩ := hOk
  obtain ⟨hgl, htriv, -, -, -, -, -⟩ := hD k n unr so b.1 hb hn hcp
  have hinj : ∀ x y, unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1 hb x = unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1 hb y → x = y := by
    intro x y hxy
    rw [← hgl x, ← hgl y, hxy]
  obtain ⟨J', hJ'⟩ := ArtinAllFieldsProofs.DoubleCosetRepresentatives₆.reps_exist (SymplecticTransfer.IntegralGLSubgroup b.1 (Fin (2 * n + 1))) SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open
    (if b.1 ∈ W₀ then (UnitaryTraceFormula.tk b.1 (2 * n + 1) b.2)⁻¹ else UnitaryTraceFormula.tk b.1 (2 * n + 1) b.2)
  refine ⟨J'.image (fun c => unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1 hb c),
    if b.1 ∈ W₀ then (Ideal.absNorm b.1.asIdeal : AutomorphyLiftingStatement.Ql p) ^ ((κ - 1) * b.2 * (2 * n + 1 - b.2) / 2) else 1,
    ?_, ?_, ?_, ?_, hb, J', hJ', ?_⟩
  · split_ifs
    · apply pow_ne_zero
      rw [Nat.cast_ne_zero]
      intro h0
      exact b.1.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
    · exact one_ne_zero
  · intro g hg
    simp only [Finset.mem_image] at hg
    obtain ⟨c, -, rfl⟩ := hg
    rw [G.hT]
    have hc1 : w₁ ≠ UnitaryLift.cP b.1 := by
      intro h; apply hbcw; rw [h]; exact (AutomorphyLiftingStatement.cPl_cPl b.1).symm
    have hc2 : UnitaryLift.cP w₁ ≠ UnitaryLift.cP b.1 := by
      intro h; apply hbw
      have := congrArg UnitaryLift.cP h
      simp only [UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl] at this
      exact this.symm
    exact ⟨htriv c w₁ (Ne.symm hbw) hc1, htriv c (UnitaryLift.cP w₁) (Ne.symm hbcw) hc2⟩
  · intro g hg r c'
    simp only [Finset.mem_image] at hg
    obtain ⟨c, hc, rfl⟩ := hg
    by_cases hW : b.1 ∈ W₀
    · rw [if_pos hW, Matrix.smul_apply, smul_eq_mul]
      have hc' := hJ'.1 c hc
      rw [if_pos hW] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc'
      exact P.intW b.1 hW hb b.2 hb2 x hx y hy r c'
    · rw [if_neg hW, one_smul]
      have hp : (p : NumberField.RingOfIntegers k) ∉ b.1.asIdeal := by
        rcases hpW with h | h
        · exact h
        · exact absurd h hW
      have h1 : P.τ (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1 hb c) = 1 := by
        apply P.trivialAwayFromP
        intro w hw
        apply htriv
        · rintro rfl; exact hp hw
        · rintro rfl; exact hp ((DefiniteUnitaryGroup.nat_c b.1 p).mp hw)
      rw [h1, Matrix.one_apply]
      split_ifs
      · exact (LocalLiftingRing.OE P.E).one_mem
      · exact (LocalLiftingRing.OE P.E).zero_mem
  · intro c
    unfold nvD
    split_ifs <;> simp
  · intro y
    funext x
    unfold HcD ArtinGaloisProofs.UnitaryCountDimensionReduction.Og
    rw [map_sum, Finset.sum_apply, Finset.sum_image (fun x _ y _ h => hinj x y h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [P.right, one_smul]

end ArtinAllFieldsProofs.EligibleFormCount.Count
