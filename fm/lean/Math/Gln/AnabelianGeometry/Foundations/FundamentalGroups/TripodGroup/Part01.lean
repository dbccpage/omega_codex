import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.GradedAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.CompactGroupStatements

noncomputable section

namespace PadicSections
namespace G

open NrLE

theorem deviation_filtration_rigid : DeviationFiltrationRigid := by
  intro D _ _ _ _ _ I x hG hTf H _ al hc h q hSc
  obtain ⟨hq, hx⟩ := hSc
  let be : D ≃ₜ* D :=
    { toMulEquiv := al h, continuous_toFun := hc h, continuous_invFun := by
        have := hc h⁻¹; rw [map_inv] at this; exact this }
  let x' : Option I → D := fun o => o.elim 1 x
  have hG' : Gen x' := by
    rw [Gen, eq_top_iff, ← hG]
    apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
    refine le_trans (Subgroup.closure_mono ?_) (Subgroup.le_topologicalClosure _)
    rintro y ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  let g' : Option I → D := fun o => o.elim 1 (fun i => Classical.choose (hx i))
  have hbe : ∀ o, be (x' o) = g' o * x' o ^ q * (g' o)⁻¹ := by
    intro o
    cases o with
    | none => simp [x', g']
    | some i => exact Classical.choose_spec (hx i)
  have e0 := (NrLE.powerMapOnLowerCentralGraded_holds D (Option I) x' none hG').1 be q g' hbe
  have key : ∀ (j : ℕ) (f : D), dev al h f ∈ ClosedLowerCentralTerm D j → f ∈ ClosedLowerCentralTerm D j := by
    intro j
    induction j with
    | zero => intro f _; exact closedLowerCentralSeries_antitone (by norm_num : 0 ≤ 1) (mem_closedLowerCentralSeries_one f)
    | succ j ih =>
      intro f hf
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact mem_closedLowerCentralSeries_one f
      have hfj : f ∈ ClosedLowerCentralTerm D j := ih f (closedLowerCentralSeries_antitone (Nat.le_succ j) hf)
      have hz : al h f * (f ^ (q ^ j))⁻¹ ∈ ClosedLowerCentralTerm D (j + 1) := e0 j hj f hfj
      have hN := closedLowerCentralSeries_normal (G := D) (j + 1)
      have hqj : q ≤ q ^ j := Nat.le_self_pow (by omega) q
      obtain ⟨m, hm⟩ : ∃ m, q ^ j = m + 1 := ⟨q ^ j - 1, by omega⟩
      have hpow : f ^ m ∈ ClosedLowerCentralTerm D (j + 1) := by
        have e : f ^ m = (f⁻¹ * (al h f * (f ^ (q ^ j))⁻¹) * f)⁻¹ * dev al h f := by
          rw [hm, dev]; group
        rw [e]
        exact mul_mem (inv_mem (hN.conj_mem' _ hz f)) hf
      exact hTf j hj f hfj m (by omega) hpow
  refine ⟨key, fun hSep f hf => hSep f fun j => key j f ?_⟩
  have : dev al h f = 1 := by simp [dev, hf]
  rw [this]; exact one_mem _

end G
end PadicSections
