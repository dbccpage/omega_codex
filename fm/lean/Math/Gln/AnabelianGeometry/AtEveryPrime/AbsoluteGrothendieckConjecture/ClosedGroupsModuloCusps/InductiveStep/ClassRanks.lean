import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassRanks
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClusterRepresentatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.MarkedStepStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements


namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (EigBasis Eqv Hol KK Split Tors dd es form onS onZ val FunAuxiliaryStatement)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClosedEigensectionsKilledAtZero)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (y_rad powerSeriesSaturation)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem finrank_Cu_KY_JK_identities_atEveryPrime (hU : Up.L0.ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (z : PtAtEveryPrime M) (x : z.G.CC) :
    z.m x + finrank z.G.CC (z.CuspSections₂ x) = z.up.m x ∧ z.ky x + finrank z.G.CC (z.CuspSections₂ x) = finrank z.G.CC (z.CuspValuedAtZeroSections x) ∧
      z.ky x ≤ z.m x ∧ ∀ k, z.jk k x + finrank z.G.CC (z.CuspSections₂ x) = finrank z.G.CC (z.CuspValuedAtTorsionSections k x) := by
  have : FiniteDimensional z.G.CC (z.K x) := ((hU X.P M.up z.up).2.2.2.2.2.2.1 x).1
  obtain ⟨⟨g, n, α, β, y, h1, h2⟩, h⟩ := hCu X M
  obtain ⟨a, t, H, xc, w, -, -, -, -, -, -, -, -, h3⟩ := (h g n α β y h1 h2).2.2.2.2.2.2.2 z
  have h4 := (h3 x).2.2.2.1
  have hY : z.CuspValuedAtZeroSections x ≤ z.K x := Submodule.span_le.2 fun _ h => h.1
  have : FiniteDimensional z.G.CC (z.CuspValuedAtZeroSections x) := Submodule.finiteDimensional_of_le hY
  have r1 := Submodule.finrank_mono hY
  have r2 := Submodule.finrank_mono ((h4 0).1.trans (h4 0).2)
  have e : z.up.m x = finrank z.G.CC (z.K x) := rfl
  refine ⟨by rw [e, PtAtEveryPrime.m]; omega, by rw [PtAtEveryPrime.ky]; omega, by rw [PtAtEveryPrime.ky, PtAtEveryPrime.m]; omega, fun k => ?_⟩
  have : FiniteDimensional z.G.CC (z.CuspValuedAtTorsionSections k x) := Submodule.finiteDimensional_of_le (h4 k).2
  have r3 := Submodule.finrank_mono (h4 k).1
  rw [PtAtEveryPrime.jk]; omega

open Classical in
theorem step_fine_of_cluster_finrank_atEveryPrime (hU : Up.L0.ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (s : StepAtEveryPrime z z') {μ μ' C : ℝ} (hle : μ ≤ μ')
    (hs : z.Sep s.k μ') (hF : IsFineMarkedStepAtEveryPrime (freeModuleStepAtEveryPrime s) μ C)
    (hY : ∀ XX : Finset z'.G.CC, z'.up.Reps XX → ∀ κ : z.G.CC, z.up.RepresentsMarkedClass₂ κ →
      ∑ x' ∈ XX.filter (fun x' => (freeModuleStepAtEveryPrime s).Clu x' κ), finrank z'.G.CC (z'.CuspValuedAtZeroSections x') ≤ finrank z.G.CC (z.CuspValuedAtTorsionSections s.k κ) ∧
      ∑ x' ∈ XX.filter (fun x' => (freeModuleStepAtEveryPrime s).Clu x' κ), finrank z'.G.CC (z'.CuspSections₂ x') = finrank z.G.CC (z.CuspSections₂ κ)) :
    s.Fine μ' C := by
  obtain ⟨f1, -, f3, f4, f5, f6⟩ := hF
  have hsum : ∀ XX : Finset z'.G.CC, z'.up.Reps XX → ∀ κ : z.G.CC, z.up.RepresentsMarkedClass₂ κ →
      ∑ x' ∈ XX.filter (fun x' => (freeModuleStepAtEveryPrime s).Clu x' κ), z'.m x' = z.m κ ∧
      ∑ x' ∈ XX.filter (fun x' => (freeModuleStepAtEveryPrime s).Clu x' κ), z'.ky x' ≤ z.jk s.k κ := fun XX hX κ hκ => by
    have a1 := (f5 XX hX κ hκ).1
    obtain ⟨a2, a3⟩ := hY XX hX κ hκ
    obtain ⟨b1, -, -, b2⟩ := finrank_Cu_KY_JK_identities_atEveryPrime hU hCu z κ
    have b3 := b2 s.k
    have a4 := ((Finset.sum_add_distrib).symm.trans
      (Finset.sum_congr rfl fun x _ => (finrank_Cu_KY_JK_identities_atEveryPrime hU hCu z' x).1)).trans a1
    have a5 := (((Finset.sum_add_distrib).symm.trans
      (Finset.sum_congr rfl fun x _ => (finrank_Cu_KY_JK_identities_atEveryPrime hU hCu z' x).2.1)).le).trans a2
    exact ⟨Nat.add_right_cancel (((congrArg (_ + ·) a3).symm.trans a4).trans b1.symm),
      Nat.le_of_add_le_add_right ((((congrArg (_ + ·) a3).symm.le).trans a5).trans b3.symm.le)⟩
  have hcap : ∀ x' κ, z'.Cl x' → (freeModuleStepAtEveryPrime s).Near x' κ → z.Cl κ := fun x' κ hx hn => by
    obtain ⟨XX, h1, h2, -⟩ := exists_reps_superset_atEveryPrime hU z'.up ({x'} : Finset z'.G.CC)
      (fun y hy => Finset.mem_singleton.1 hy ▸ cuspClasses_up_atEveryPrime hx)
      (fun y hy y' hy' _ => (Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hy').symm)
    have h3 := (hsum XX h1 κ hn.1).1
    have h4 : x' ∈ XX.filter (fun x' => (freeModuleStepAtEveryPrime s).Clu x' κ) :=
      Finset.mem_filter.2 ⟨h2 (Finset.mem_singleton_self _), κ, 0, hn, by
        rw [smul_zero, beta_zero₂_atEveryPrime, add_zero]⟩
    exact lt_of_lt_of_le hx (h3 ▸ Finset.single_le_sum (f := fun x => z'.m x) (fun _ _ => Nat.zero_le _) h4)
  have hnear : ∀ x' κ, z'.Cl x' → (s.Near x' κ ↔ (freeModuleStepAtEveryPrime s).Near x' κ) := fun x' κ hx => by
    refine ⟨fun h => ⟨cuspClasses_up_atEveryPrime h.1, fun κ' h' => ?_⟩, fun h => ⟨hcap x' κ hx h, fun κ' h' => h.2 κ' (cuspClasses_up_atEveryPrime h')⟩⟩
    obtain ⟨κ0, h0, -⟩ := f4 x' (cuspClasses_up_atEveryPrime hx)
    exact (h.2 κ0 (hcap x' κ0 hx h0)).trans (h0.2 κ' h')
  have limitVector_eventually : ∀ x' κ, z'.Cl x' → (s.Clu x' κ ↔ (freeModuleStepAtEveryPrime s).Clu x' κ) := fun x' κ hx =>
    exists_congr fun κ0 => exists_congr fun a => and_congr_left fun _ => hnear x' κ0 hx
  refine ⟨f1.trans_le hle, hs, fun l hl i => (f3 l hl i).trans hle, fun x' hx => ?_, fun XX hX κ hκ => ?_,
    fun x' x hx ⟨κ0, h1, h2⟩ => ?_⟩
  · obtain ⟨κ, h1, h2⟩ := f4 x' (cuspClasses_up_atEveryPrime hx)
    exact ⟨κ, (hnear x' κ hx).2 h1, h2.trans hle⟩
  · obtain ⟨X1, h1, h2, h3⟩ := exists_reps_superset_atEveryPrime hU z'.up XX (fun x hx => cuspClasses_up_atEveryPrime (hX.1 x hx)) hX.2.1
    have h4 : ∀ y ∈ X1, y ∉ XX → z'.m y = 0 := fun y hy hn => by
      by_contra h0
      obtain ⟨x, hx, e⟩ := hX.2.2 y (Nat.pos_of_ne_zero h0)
      exact h3 y hy hn x hx e
    have h5 : ∀ g : z'.G.CC → ℕ, (∀ y, g y ≤ z'.m y) → ∑ x' ∈ XX.filter (fun x' => s.Clu x' κ), g x' =
        ∑ x' ∈ X1.filter (fun x' => (freeModuleStepAtEveryPrime s).Clu x' κ), g x' := fun g hg => by
      refine Finset.sum_subset (fun y hy => ?_) fun y hy hn => ?_
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨h2 a, (limitVector_eventually y κ (hX.1 y a)).1 b⟩
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 hy
        have := h4 y a fun hy' => hn (Finset.mem_filter.2 ⟨hy', (limitVector_eventually y κ (hX.1 y hy')).2 b⟩)
        have := hg y
        omega
    rw [h5 _ fun _ => le_rfl, h5 _ fun y => (finrank_Cu_KY_JK_identities_atEveryPrime hU hCu z' y).2.2.1]
    exact hsum X1 h1 κ (cuspClasses_up_atEveryPrime hκ)
  · obtain ⟨a, b, c⟩ := f6 x' x (cuspClasses_up_atEveryPrime hx) ⟨κ0, (hnear x' κ0 hx).1 h1, h2⟩
    exact ⟨fun i j => (a i j).trans hle, fun i l hl => (b i l hl).trans hle, c⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
