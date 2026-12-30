import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.LocallyConstantFunctions

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

open Classical in
theorem pt_h0 (p : ℕ) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}
    (c : Fin k → F) (s : Fin k) (W : Subgroup F) (hWo : IsOpen (W : Set F)) (hCW : Cyc (c s) ≤ W) :
    ∃ h0 : locallyConstantModP p (procyclicCosetSpace c), (∀ g : F, h0 (g • baseEdge c s) = if g ∈ W then 1 else 0) ∧
      ∀ z : procyclicCosetSpace c, z.1 ≠ s → h0 z = 0 := by
  let χ : F → ZMod p := fun g => if g ∈ W then 1 else 0
  let f : procyclicCosetSpace c → ZMod p := fun z => Quotient.liftOn' z.2 (fun g => if z.1 = s then χ g else 0)
    (fun g g' hgg' => by
      rw [QuotientGroup.leftRel_apply] at hgg'
      by_cases hz : z.1 = s
      · simp only [hz, if_true, χ]
        rw [hz] at hgg'
        have h1 := hCW hgg'
        have hiff : g ∈ W ↔ g' ∈ W := by
          constructor
          · intro h
            have := W.mul_mem h h1
            simpa using this
          · intro h
            have := W.mul_mem h (inv_mem h1)
            simpa using this
        simp only [hiff]
      · simp only [hz, if_false])
  have hf : IsLocallyConstant f := by
    refine pt_lc_sig (fun i => Cyc (c i)) f fun i => ?_
    show IsLocallyConstant fun g : F => if i = s then χ g else 0
    by_cases hi : i = s
    · simp only [hi, if_true]
      exact pt_chi_lc p W hWo
    · simp only [hi, if_false]
      exact IsLocallyConstant.const 0
  refine ⟨⟨f, hf⟩, fun g => ?_, fun z hz => ?_⟩
  · show (if s = s then χ (g * 1) else 0) = _
    rw [if_pos rfl, mul_one]
  · obtain ⟨i, y⟩ := z
    induction y using QuotientGroup.induction_on with | _ g => ?_
    show (if i = s then χ g else 0) = 0
    exact if_neg hz
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
