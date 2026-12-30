import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.ConclusionAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.ComponentDifferentials
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.EtaAtVector
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Defs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PointsSpecialisationsForms.Lv Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem visiblePointsOnCurve_of_level_of_reps_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (hL : z.Level) (hA : AbPAtEveryPrime z)
    (XX : Finset z.G.CC) (hXX : z.Reps XX) (hP : lr_Pack_atEveryPrime z XX) : visiblePointsOnCurveAtEveryPrime M z := by
  obtain ⟨δ, U, MU, A, B, w, hAB, hBA, hU0, hinj, hMU, hθY, hw, h1, h2, hco, htr, hform⟩ := hP
  have hcrv := crv_linear_image_of_trdeg_le_one z.G.θ (gaussField_theta_algebraicIndependent z.G) A B hAB hBA U hU0 hinj hθY hco htr
  have hne : ∀ a, lr_mv z.G.io B (U a) ≠ 0 := fun a => (hcrv.2.1 a).1
  have hw' : ∀ x ∈ XX, z.E x ≠ 0 → w x ≠ 0 := fun x hx h => ((hw x hx).resolve_left h).1
  have hvis : ∀ y, z.IsVisible₂ y ↔ y ≠ 0 ∧ ∃ (a : Fin δ) (la : z.G.CC), y = la • lr_mv z.G.io B (U a) := fun y => by
    rw [vis_iff_ne_zero_and_sum_ne_zero_atEveryPrime hC z hL XX hXX w hw]
    exact and_congr_right fun hy => proportionalSum_ne_zero_iff_exists_smul XX _ z.E w _ MU hMU hne h1 h2 y hy
  have hfrm : ∀ XX', z.Reps XX' → ∀ y j k, z.G.frm (z.c j) (fun i => z.etaAt XX' y i k) =
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k := fun XX' hXX' y j k =>
    lr_frm_S_atEveryPrime hC z hL XX hXX w hw XX' hXX' y j k
  refine ⟨δ, fun a => lr_mv z.G.io B (U a), ?_, ?_, hcrv, hvis,
    lr_last_atEveryPrime z XX w U MU A B hAB hBA hU0 hvis hfrm h1 hform⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    subst h0
    obtain ⟨N, hh, μ, -, -, -, -, -, h⟩ := hA
    obtain ⟨j, k, h3⟩ := (h XX hXX).1
    exact h3 (lr_abs_total XX _ z.E w hw' (fun v hv => h2 v hv fun a => a.elim0) j k)
  · have h3 := lr_abs_card XX _ z.E w hw' _ MU hMU hne h1 hcrv.2.2.1
    have h4 := (hC.cl1 X M z).2.2.2.2.1 XX hXX
    have h5 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => hXX.1 x hx
    omega

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
