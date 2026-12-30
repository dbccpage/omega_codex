import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.FormsDetectVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0
  Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_span_zero_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (v : Fin M.h → z.G.CC)
    (h0 : ∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → z.G.frm c v = 0) (h1 : ∀ j, z.G.frm (z.c j) v = 0) : v = 0 := by
  obtain ⟨act, c, up, U, hP, -, ⟨hHT, -⟩, hc, -⟩ := (((hC.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hu : ∀ l a, form (fun i => up l (Pi.single i 1)) a = up l (toV p a) := fun l a =>
    (Tp.continuous_addHom_toV_eq_sum _ (hHT.2.2.2.1 l) a).symm
  have hw : ∀ l, M.FormHasWeight 0 fun i => up l (Pi.single i 1) := fun l => by
    refine ⟨act.G, act.G_open, hP.1, ⟨?_, fun a b => ?_⟩, fun σ hσ u hu' => ?_⟩
    · simp only [hu]
      refine (hHT.2.2.2.1 l).comp (continuous_pi fun i => continuous_subtype_val.comp ?_)
      exact (hP.2.2.1 i).1.restrict
    · simp only [hu]
      rw [← map_add]
      congr 1
      funext i
      exact congrArg Subtype.val ((hP.2.2.1 i).2 a a.2 b b.2)
    · simp only [hu]
      rw [zpow_zero, Units.val_one, map_one, one_mul, ← hHT.2.2.2.2.2.2.1 σ hσ]
      congr 1
      funext i
      exact hP.2.2.2.2 σ hσ u u.2 i
  have h2 : v ᵥ* (linearFormMatrix c up).map z.G.io = 0 := by
    funext k
    rw [vecMul, dotProduct, Pi.zero_apply]
    induction k using Fin.addCases with
    | left j =>
      rw [← h1 j, GaussField₂.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (Pi.single i 1) := funext fun l => by
        by_cases h : l = i <;> simp [toV, h]
      rw [Matrix.map_apply, linearFormMatrix_left, e, hc, form, Finset.sum_eq_single i
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
      simp [mul_comm]
    | right l =>
      rw [← h0 _ (hw l), GaussField₂.frm]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.map_apply, linearFormMatrix_right, mul_comm]
  have h3 := congrArg (· ᵥ* (linearFormMatrixInv c up).map z.G.io) h2
  simp only [vecMul_vecMul, zero_vecMul] at h3
  rwa [← Matrix.map_mul, linearFormMatrix_mul_linearFormMatrixInv hHT, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at h3

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
