import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassRanks
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClusterCount


namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (EigBasis Eqv Hol KK Split Tors dd es form onS onZ val FunAuxiliaryStatement)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClosedEigensectionsKilledAtZero)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (y_rad powerSeriesSaturation)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_mul_beta_delta_eq_zero_of_mulVec_eq_zero_atEveryPrime (hU : Up.L0.ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {L : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) ℂ_[p]} (hL : kernelSpannedByCuspValuesAtEveryPrime p M L)
    {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) (β : M.B → CC)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (v : Fin M.FreeModuleRank₂ → CC)
    (hv : (L.map io).mulVec v = 0) : ∑ r, v r * β (M.δ r) = 0 := by
  obtain ⟨-, ⟨c, hc, hc'⟩, hl, -, -, hd, -⟩ := hU X.P M.up z.up
  have h0 : ∀ y ∈ Up.L0.Rad X.P.x, ∑ r, MvPowerSeries.constantCoeff (M.D y r) • M.δ r = 0 := fun y hy => by
    have h1 := congrArg (PowerSeries.coeff 1) (hd y (M.up.cap.1 hy))
    rw [W72.Step.st_lam, M.up.cap.2 y hy, beta_zero₂_atEveryPrime, AbsoluteGrothendieck.L0.expSeries_zero₅, sub_self, map_zero] at h1
    refine beta_injective_of_norm_lower_bound_atEveryPrime z.up hc hc' ?_
    rw [beta_sum_smul _ _ hl, beta_zero₂_atEveryPrime, ← h1]
    exact Finset.sum_congr rfl fun r _ => congrArg (· * _) (W71.Ch.onZ_const _).symm
  have hb : β 0 = 0 := by rw [hβ]; simp
  have h2 := (hL CC io v).1 hv
  clear hv
  induction h2 using Submodule.span_induction with
  | mem v hv => obtain ⟨y, hy, rfl⟩ := hv; rw [← hb, ← h0 y hy, beta_sum_smul io β hβ]
  | zero => simp
  | add u v _ _ hu hv => simp [add_mul, Finset.sum_add_distrib, hu, hv]
  | smul c v _ hv => simp [mul_assoc, ← Finset.mul_sum, hv]

theorem fine_freeModuleStep_scale_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (N : ℕ) {μ C : ℝ}
    (h : IsFineMarkedStepAtEveryPrime ((freeModuleStepAtEveryPrime s).scale N) μ C) : IsFineMarkedStepAtEveryPrime (freeModuleStepAtEveryPrime (s.scale N)) μ C := by
  have key : ∀ (w : Up.L0.PtAtEveryPrime M'.up) (_ : w = (s.pt N).up) (u : Up.L0.StepAtEveryPrime z.up w),
      HEq u (freeModuleStepAtEveryPrime (s.scale N)) → IsFineMarkedStepAtEveryPrime u μ C → IsFineMarkedStepAtEveryPrime (freeModuleStepAtEveryPrime (s.scale N)) μ C := by
    intro w e u hu hf
    subst e
    rwa [← eq_of_heq hu]
  exact key _ (freeModuleStep_pt_atEveryPrime s N) _ HEq.rfl h

open Classical in
theorem fine_step_of_cusp_basis_atEveryPrime (hU : Up.L0.ClassesOfPointAtEveryPrime p) (hUI : Up.L0.KernelClassesInvariantAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hI : kernelAtBasePointBoundAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}
    (s : StepAtEveryPrime z z') {μ μ' C : ℝ} (hm : 0 < μ) (hle : μ ≤ μ') (hs : z.Sep s.k μ') (h1 : IsFineMarkedStepAtEveryPrime (freeModuleStepAtEveryPrime s) μ C)
    {L : Matrix (Fin M'.FreeModuleRank₂) (Fin M'.FreeModuleRank₂) ℂ_[p]} (hL1 : kernelSpannedByCuspValuesAtEveryPrime p M' L)
    (hL2 : ∀ x, z'.CuspValuedAtZeroSections x = ClosedEigensectionsKilledAtZero p z'.β z'.T M'.δ (L.map z'.G.io) x)
    (hL : Lin z.G.io fun a => z.β (s.π a))
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a)
    {x0 : Fin M'.FreeModuleRank₂ → z.G.CC} {w0 : Fin M'.FreeModuleRank₂ → Fin M'.FreeModuleRank₂ → PowerSeries z.G.CC} {i0 : Fin M'.FreeModuleRank₂}
    (hE0 : EigBasis p (fun a => z.β (s.π a)) (M'.up.LineGradedSenMatrix z.G fun a => z.β (s.π a)) x0 w0) (hx0 : x0 i0 = 0)
    (h00 : dd (fun a => z.β (s.π a)) M'.δ (w0 i0) = PowerSeries.X)
    (h01 : ∀ i, i ≠ i0 → dd (fun a => z.β (s.π a)) M'.δ (w0 i) = 0)
    (hcmp : ∀ x1 w1, EigBasis p z'.β z'.T x1 w1 → ∀ y : z'.G.CC,
      (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i)).card =
        (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i))).card ∧ (True →
      finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.FreeModuleRank₂ → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i)) ∧
            v = ((L.map z.G.io).map s.φ).mulVec (ev0 fun r => PowerSeries.map s.φ (w0 i r))}) ≤
        finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.FreeModuleRank₂ → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i) ∧ v = ((L.map z.G.io).map s.φ).mulVec (ev0 (w1 i))})))
    {n : ℕ} {y0 : Fin n → z.G.CC} {y1 : Fin n → z'.G.CC} (c0 : ∀ f, z.up.RepresentsMarkedClass₂ (y0 f)) (c1 : ∀ f, z'.up.RepresentsMarkedClass₂ (y1 f))
    (d1 : ∀ f, ‖y1 f - s.φ (y0 f)‖ ≤ μ)
    (hc0 : ∀ κ, finrank z.G.CC (z.CuspSections₂ κ) = (Finset.univ.filter fun f => Eqv (fun a => z.β (s.π a)) (y0 f) κ).card)
    (hc1 : ∀ x', finrank z'.G.CC (z'.CuspSections₂ x') = (Finset.univ.filter fun f => Eqv z'.β (y1 f) x').card) :
    s.Fine μ' C := by
  have hLL : (L.map z.G.io).map s.φ = L.map z'.G.io := by
    rw [Matrix.map_map]
    exact congrArg L.map (funext s.mapCompEmbedding)
  refine step_fine_of_cluster_finrank_atEveryPrime hU hCu s hle hs h1 fun XX hX κ hκ => ⟨?_, ?_⟩
  · have a := ((cluster_count_of_step_atEveryPrime hU (freeModuleStepAtEveryPrime s) hm.le h1.2.1 h1.2.2.1 hr hE0 hx0 h00 h01 (L.map z.G.io)
      (fun κ => finrank z.G.CC (z.CuspValuedAtTorsionSections s.k κ)) True (fun _ => sum_mul_beta_delta_eq_zero_of_mulVec_eq_zero_atEveryPrime hU z' hL1 z.G.io _ hL)
      (fun κ => ⟨hUI X.P M.up M'.up z.up s.k s.π (freeModuleStepAtEveryPrime s).hV (freeModuleStepAtEveryPrime s).hπ κ,
        fun _ => hI X M M' z s.k s.π s.hV s.hπ L hL1 κ⟩) hcmp).2 XX hX κ hκ).2 trivial
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) a
    rw [hL2 x]
    exact congrArg (fun A => finrank z'.G.CC (ClosedEigensectionsKilledAtZero p z'.β z'.T M'.δ A x)) hLL.symm
  · exact ((Finset.sum_congr rfl fun x _ => hc1 x).trans
      (sum_card_eqv_cluster_eq_card_eqv_atEveryPrime hU (freeModuleStepAtEveryPrime s) hm.le h1.2.1 h1.2.2.1 hr h1.2.2.2.1 y0 y1 c0 c1 d1 XX hX κ hκ)).trans (hc0 κ).symm

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
