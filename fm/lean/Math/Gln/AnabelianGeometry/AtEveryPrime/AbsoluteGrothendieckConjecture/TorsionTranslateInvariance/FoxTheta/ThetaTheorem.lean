import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.ThetaTheorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeBasisStatement


namespace AbsoluteGrothendieck.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72.Fox AbsoluteGrothendieck.W72.Step

noncomputable section

theorem theta_main_atEveryPrime (p : ℕ) [Fact p.Prime] : FoxBasisSublatticeOfInputsAtEveryPrime p := by
  classical
  intro _ hFun hC X M M' z k π hV hπ
  obtain ⟨hVo, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  obtain ⟨hVo', hb', act', -, -, -, hP', -⟩ := M'.ex
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).mp hv).1
  obtain ⟨m, q, hB⟩ := th_bas hVo' hle hb'
  have hL := (hC X M z).2.2.1
  have hL0 := lin_comp_linearMap_eq_sum z.G.io hL π
  have hF' := hFun _ z.G.io _ z.β z.G.io_norm hL
  have hF0' := hFun _ z.G.io _ (fun a => z.β (π a)) z.G.io_norm hL0
  have hth := hF'.2.2.2.2.2.2.2.2.1
  have hF := fun f hf => (hF'.2.2.2.2.2.2.2.2.2 f hf).1
  have hF0 := fun f hf => (hF0'.2.2.2.2.2.2.2.2.2 f hf).1
  have tate : ∀ {h : ℕ} (f : padicIntMvPowerSeries p h), ∀ r ∈ admissibleNormRadii ℂ_[p] p,
      MvPowerSeries.map (GaussFieldAbelConverse.zc p) f ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun f r hr =>
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f (le_trans (by positivity) hr.1) hr.2.1
  have hcong : ∀ y ∈ M.V, ∀ y' ∈ M.V, Cong k (M.ab y) (M.ab y') ↔ y * y'⁻¹ ∈ M'.V := by
    intro y hy y' hy'
    have h1 := abelianCoords_mul hP.2.2.1 (M.V.mul_mem hy (M.V.inv_mem hy')) hy'
    rw [inv_mul_cancel_right] at h1
    rw [hV, h1]
    simp [Cong, M.V.mul_mem hy (M.V.inv_mem hy')]
  have h1 : M.ab 1 = 0 := abelianCoords_one hP.2.2.1
  clear hF' hF0'
  let g : Fin (m + 1) → X.F := Fin.cons 1 q
  have hg : ∀ i, g i ∈ M.V := Fin.cases M.V.one_mem fun j => (hB.2.2.1 j).1
  have hq0 : ∀ j, ¬ Cong k (M.ab (q j)) 0 := fun j h => by
    rw [← h1, hcong _ (hB.2.2.1 j).1 _ M.V.one_mem] at h
    exact (hB.2.2.1 j).2 (by simpa using h)
  have hqq : ∀ j j', Cong k (M.ab (q j)) (M.ab (q j')) → j = j' := fun j j' h =>
    (hB.2.2.2 _ (hB.2.2.1 j).1 (hB.2.2.1 j).2).unique (by simp)
      ((hcong _ (hB.2.2.1 j).1 _ (hB.2.2.1 j').1).mp h)
  have hon := th_onto X.hyp.1.2.2.1 hVo' hVo hB hb hP'.2.2.1
  have hsec := fun t : Fin (M'.R + m) => (Submodule.mem_span_range_iff_exists_fun _).mp
    (hon ▸ Submodule.mem_top (x := Pi.single t (1 : padicIntMvPowerSeries p M'.h)))
  choose cc hcc using hsec
  let J := th_J z.G.io z.β
  let J0 := th_J z.G.io fun a => z.β (π a)
  let D := foxDerivation hB.2.1 M'.ab M.V q
  have hexp : ∀ y ∈ M.V, ∀ r : Fin M.R, J (M.D y r) =
      ∑ t, foxColumnMatrix₂AtEveryPrime p M M' z (fun r j => J (M.D (q j) r)) r t * J0 (D y (finSumFinEquiv t)) := by
    intro y hy r
    have := th_exp hB hP'.2.2.1 (ab := M.ab) (fun i => π (Pi.single i 1))
      (fun v hv => by
        rw [hπ v hv]
        conv_lhs => rw [← Finset.univ_sum_single (M'.ab v), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one])
      (E := fun y => M.D y r) (fun v hv y hy => congrFun (hD.1 v hv y hy) r) (fun k => hD.2.2.2.1 k r) hy
    rw [Fintype.sum_sum_type]
    refine (congrArg J this).trans ?_
    simp only [map_add, map_sum, map_mul, foxColumnMatrix₂AtEveryPrime, Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, J, th_J_phi z.G.io z.β hth, ← th_J_eq]
    rfl
  refine ⟨m, m + 1, fun j => M.ab (q j), fun i => M.ab (g i), fun r j => J (M.D (q j) r),
    fun t u => J0 ((D (g u.1 * M.b u.2) - D (g u.1)) (finSumFinEquiv t)), fun u t => J0 (cc (finSumFinEquiv t) u),
    hq0, hqq, fun a => ?_, fun i i' => ?_, fun r j => ?_, fun t u => ⟨?_, ?_⟩, fun r u => ?_, ?_, fun j => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hP.2.2.2.1 a
    by_cases h : y ∈ M'.V
    · exact ⟨0, (hcong _ hy _ M.V.one_mem).mpr (by simpa using h)⟩
    · obtain ⟨j, hj, -⟩ := hB.2.2.2 y hy h
      exact ⟨j.succ, (hcong _ hy _ (hB.2.2.1 j).1).mpr hj⟩
  · refine Fin.cases ?_ (fun j => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) i'
    · exact fun _ => rfl
    · intro h
      refine absurd (fun l => ?_) (hq0 j')
      have := (h l).neg_right
      simpa [g, h1] using this
    · intro h
      exact absurd (by simpa [g, h1] using h) (hq0 j)
    · exact fun h => congrArg Fin.succ (hqq j j' h)
  · simp only [J, th_J_eq]; exact hF _ (tate _)
  · simp only [J0, th_J_eq]; exact hF0 _ (tate _)
  · simp only [J0, th_J_eq]; exact hF0 _ (tate _)
  · refine Matrix.mul_apply.trans ?_
    simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← hexp _ (M.V.mul_mem (hg _) (M.b _).2), ← hexp _ (hg _), ← map_sub,
      hD.1 _ (hg _) _ (M.b u.2).2, hD.2.1 u.2]
    have e : M.D (g u.1) r + th p (M.ab (g u.1)) * (Pi.single u.2 1 : Fin M.R → padicIntMvPowerSeries p M.h) r -
        M.D (g u.1) r = if r = u.2 then th p (M.ab (g u.1)) else 0 := by
      simp [Pi.single_apply]
    refine (congrArg J e).trans ?_
    split_ifs
    · rw [th_J_eq, hth]
    · exact map_zero _
  · refine Matrix.ext fun t t' => Matrix.mul_apply.trans ?_
    have := congrArg J0 (congrFun (hcc (finSumFinEquiv t')) (finSumFinEquiv t))
    rw [Finset.sum_apply, map_sum] at this
    rw [Matrix.one_apply]
    refine (Finset.sum_congr rfl fun u _ => ?_).trans (this.trans ?_)
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
    · simp [Pi.single_apply, apply_ite J0]
  · simp only [J, th_J_eq]
    exact (hC X M z).2.2.2.2.2.1 _ (hB.2.2.1 j).1

end

end AbsoluteGrothendieck.W72.Th
