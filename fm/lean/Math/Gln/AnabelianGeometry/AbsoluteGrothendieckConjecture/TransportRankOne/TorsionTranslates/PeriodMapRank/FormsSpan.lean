import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_addHom_toV_eq_form {h : ℕ} (F : padicRationalSpace p h →+ ℂ_[p]) (hF : Continuous F) (b : Fin h → ℤ_[p]) :
    F (toV p b) = form (fun i => F (Pi.single i 1)) b := by
  rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single F hF]
  rfl

theorem weightZero_of_equivariant {X : Ctx p} {M : Mod X} {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab)
    (F : padicRationalSpace p M.h →+ ℂ_[p]) (hF : Continuous F) (hs : ∀ σ ∈ act.G, ∀ a, F (act σ a) = σ • F a) :
    M.FormHasWeight 0 fun i => F (Pi.single i 1) := by
  have e : (fun v : M.V => form (fun i => F (Pi.single i 1)) (M.ab v)) = fun v : M.V => F (toV p (M.ab v)) :=
    funext fun v => (continuous_addHom_toV_eq_form F hF _).symm
  unfold Mod.FormHasWeight
  rw [e]
  refine ⟨act.G, act.G_open, hP.1, ⟨hF.comp (continuous_pi fun i => ?_), fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · exact continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.1 (hP.2.2.1 i).1)
  · rw [← map_add]
    refine congrArg F (funext fun i => ?_)
    have := (hP.2.2.1 i).2 u u.2 v v.2
    simp only [toV, Subgroup.coe_mul, Pi.add_apply, this, PadicInt.coe_add]
  · have e2 : toV p (M.ab (X.ρ σ u)) = act σ (toV p (M.ab u)) := funext fun i => hP.2.2.2.2 σ hσ u u.2 i
    simp only [zpow_zero, Units.val_one, map_one, one_mul]
    rw [e2, hs σ hσ]

theorem eq_zero_of_forms_vanish (hEx : GenusZeroDataExist p) {X : Ctx p} {M : Mod X} (z : Pt M) (y : Fin M.h → z.G.CC)
    (h1 : ∀ j, z.G.frm (z.c j) y = 0) (h0 : ∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → z.G.frm c y = 0) : y = 0 := by
  classical
  obtain ⟨act, c, up, U, hP, -, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, -, hcc, huc, -, -, hus, hind⟩ := hB.1
  have hci : ∀ j i, c j (Pi.single i 1) = z.c j i := fun j i => by
    have e : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (Pi.single i 1) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [toV]
      · simp [toV, hk]
    rw [e, hc]
    simp [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]
  let v : Fin (M.d + 1) ⊕ Fin M.e → Fin M.h → ℂ_[p] := Sum.elim z.c fun l i => up l (Pi.single i 1)
  have hv : LinearIndependent ℂ_[p] v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgi : ∀ i, ∑ j, g (Sum.inl j) * z.c j i + ∑ l, g (Sum.inr l) * up l (Pi.single i 1) = 0 := fun i => by
      have := congrFun hg i
      simpa [v, Fintype.sum_sum_type, Finset.sum_apply] using this
    obtain ⟨e1, e2⟩ := hind (fun j => g (Sum.inl j)) (fun l => g (Sum.inr l)) fun a => by
      have a1 : ∀ j, c j a = _ := fun j => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c j) (hcc j) a
      have a2 : ∀ l, up l a = _ := fun l => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (up l) (huc l) a
      simp only [a1, a2, hci, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin M.e))), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrArg (fun t => algebraMap ℚ_[p] ℂ_[p] (a i) * t) (hgi i)
      simp only [mul_add, Finset.mul_sum, mul_zero] at this
      simpa only [mul_left_comm] using this
    rintro (j | l)
    · exact congrFun e1 j
    · exact congrFun e2 l
  have htop := hv.span_eq_top_of_card_eq_finrank (by simp)
  have hall : ∀ c' ∈ Submodule.span ℂ_[p] (Set.range v), z.G.frm c' y = 0 := by
    intro c' hc'
    induction hc' using Submodule.span_induction with
    | mem c' hc' =>
      obtain ⟨j | l, rfl⟩ := hc'
      · exact h1 j
      · exact h0 _ (weightZero_of_equivariant hP (up l) (huc l) fun σ hσ a => hus σ hσ l a)
    | zero => simp [GaussField₂.frm]
    | add a b _ _ ha hb =>
      simp only [GaussField₂.frm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at ha hb ⊢
      rw [ha, hb, add_zero]
    | smul t a _ ha =>
      simp only [GaussField₂.frm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at ha ⊢
      rw [ha, mul_zero]
  funext i
  have := hall (Pi.single i 1) (htop ▸ Submodule.mem_top)
  simpa [GaussField₂.frm, Pi.single_apply, apply_ite z.G.io] using this

end
end AbsoluteGrothendieck.TransportRankOne.Res
