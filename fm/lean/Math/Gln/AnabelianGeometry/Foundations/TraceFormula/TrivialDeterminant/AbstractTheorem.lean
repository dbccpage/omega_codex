import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TruncatedDeterminant.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem abstractDetTrivial_of_truncDet (hRev : TruncatedDetReverseCharpoly) (hLev : TruncatedDetQuotientLevel) (hGG : TruncatedDetTwistedEqOne) :
    AbstractDetTrivial := by
  intro k V R _ _ _ _ _ U _ hU Q hQ Φ hΦ hcomm hpole σ hσ M hgen A hA
  have hkeep : ∀ j, U j ≤ (U j).comap Φ := fun j v hv => hU (show j ≤ Q * j + 1 by nlinarith) (hΦ j v hv)
  let fam : ∀ j, ℕ → Module.End k (V ⧸ U j) := fun j i =>
    if i = 1 then -(Submodule.mapQ (U j) (U j) Φ (hkeep j)) else 0
  have hfam : ∀ j i v, fam j i (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((if i = 1 then -Φ v else 0 : V)) := by
    intro j i v
    by_cases h : i = 1 <;> simp [fam, h]
  have hA0 : Submodule.mapQ (U 0) (U 0) Φ (hkeep 0) = A := by
    ext v; simp [hA]
  have hlev : ∀ j, truncatedDeterminant k (V ⧸ U j) M (fam j) = truncatedDeterminant k (V ⧸ U 0) M (fam 0) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      refine hLev k V (U j) (U (j + 1)) (hU (by omega)) M (fun i v => if i = 1 then -Φ v else 0)
        (fam j) (fam (j + 1)) ?_ (hfam j) (hfam (j + 1))
      intro i _ _ v hv
      by_cases h : i = 1
      · simp only [h, if_true]
        exact (U (j + 1)).neg_mem (hU (by nlinarith) (hΦ j v hv))
      · simp only [h, if_false]; exact (U (j + 1)).zero_mem
  obtain ⟨j0, hj0⟩ := hGG k V R U hU Q hQ Φ hΦ hcomm hpole σ hσ M hgen (fun i => if i = 1 then -1 else 0)
  have h1 : truncatedDeterminant k (V ⧸ U j0) M (fam j0) = 1 := by
    refine hj0 j0 le_rfl _ fun i v => ?_
    rw [hfam]
    by_cases h : i = 1
    · subst h; simp
    · simp [h]
  rw [hRev, ← hA0]
  have : (fun i => if i = 1 then -(Submodule.mapQ (U 0) (U 0) Φ (hkeep 0)) else 0) = fam 0 := rfl
  rw [this, ← hlev j0, h1]

end G
end PadicSections
