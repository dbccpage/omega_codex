import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PeriodMapRank.SenMatrixOnTranslate
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.S0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_not_lat (hCL : ClassesOfPoint p) (hHy : EtaExistsUnique p) {X : Ctx p} {M : Mod X} (z : Pt M)
    (x : z.G.CC) (hx : z.eta x ≠ 0) (a : M.B) : x ≠ z.β a := by
  intro he
  obtain ⟨c, hc, hb⟩ := (hCL X M z).2.1
  have hP : z.P x = fun _ _ => 0 := by
    funext σ
    have h0 : σ.1 x - x = 0 := by rw [he, σ.2.2 _ (r1_beta_mem z a), sub_self]
    have h1 : z.β (z.P x σ) = σ.1 x - x :=
      Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨0, by rw [h0, r1_beta_zero]⟩
    have h2 := hb (z.P x σ)
    rw [h1, h0, norm_zero] at h2
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_left (by rwa [mul_zero]) hc)
  have h3 : z.G.IsEtaFormOf (fun _ (_ : Fin M.h) => 0) fun _ _ => 0 :=
    ⟨0, ∅, fun _ hs => absurd hs (Finset.notMem_empty _), fun σ _ => by simp⟩
  have h4 : z.G.IsEtaFormOf (fun _ (_ : Fin M.h) => 0) (z.G.hy fun _ _ => 0) := Classical.epsilon_spec ⟨_, h3⟩
  refine hx ?_
  rw [Pt.eta, hP]
  exact (hHy _ _ z.G).1 _ _ _ h4 h3

theorem r1_row {X : Ctx p} (hp : 3 ≤ p) (M : Mod X) (act : OpenInertiaAction p M.h)
    (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) (hD : Data p M act c up U)
    (t : Fin (M.d + 1) → padicComplexPowerSeries p M.h) (u : Fin M.e → padicComplexPowerSeries p M.h) (hL : isLogHodgeTateDecomposition p M.d M.e c up t u)
    (r : Fin M.R) : senDerivation₂ p M.d M.e c t (iA p (th p (del p M r) - 1)) =
      ∑ l, M.T l r * iA p (th p (del p M l) - 1) :=
  AbsoluteGrothendieck.W71.Sn.equivariant_map_commutes_with_theta hp M.d M.e M.R act c up U M.T hD.2.2 act.G (fun r => th p (del p M r) - 1) act.G_open
    (fun σ hσ r => by
      have h1 := boundary_moduleAction_comm M act c up U hD hσ (Pi.single r 1)
      rw [omv_single_eq_column, dZ_single_one] at h1
      exact h1) t u hL r

theorem eigensectionInKernel_of_hypotheses (hEx : MarkedGroupDataExist p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hCL : ClassesOfPoint p)
    (hSh : TorsionTranslationRingHom p) (hHy : EtaExistsUnique p) : eigensectionInKernel p := by
  intro X M M' z k' π hV hπ ζ hζ x hx
  have hp : 3 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : p ≠ 2 := X.hyp.1.1
    omega
  obtain ⟨c', ι, hwt, hind, hcι⟩ := r1_pt_forms hEx z k' π hV hπ
  let z' : Pt M' := ⟨c', hwt, hind, (hEx.2.1 (M'.d + 1)).some⟩
  obtain ⟨act, c, up, U, hP, hF, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z').2
  obtain ⟨hHT, H0, H1, n1, c1, -, hS⟩ := id hB
  obtain ⟨t, u, hLog⟩ := hS.2.2.2.2.1
  have hβ : beta p z.G.io (fun l => ∑ j, if ι j = l then z.G.θ j else 0) c = fun a => z.β (π a) := by
    funext a
    simp only [beta, Pt.β, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hc]
    change _ * z.G.io (form (c' (ι j)) a) = _
    rw [hcι, form_pullbackFormCoords]
  have hE := ((hO M'.d M'.e c up z.G.CC z.G.io fun l => ∑ j, if ι j = l then z.G.θ j else 0).2.2.2
    act t u hHT hLog).2.2
  rw [hβ] at hE
  have hH := holomorphicClosureProperties_of_disc hFun z.G (fun a => z.β (π a)) fun a => r1_beta_pull_lin z π a
  have hhol := (hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => r1_beta_pull_lin z π a)).2.2.2.2.2.2.2.2.2
  have hδ : ∀ r, res p z.G.io (fun a => z.β (π a)) ζ (iA p (th p (M'.ab (M'.b r)))) - 1 =
      res p z.G.io (fun a => z.β (π a)) ζ (iA p (th p (del p M' r) - 1)) := fun r => by
    rw [← translateRestrictionHom_apply hSh _ _ ζ hζ, ← translateRestrictionHom_apply hSh _ _ ζ hζ, map_sub, map_one]
    rfl
  have hm : ∀ f : padicIntMvPowerSeries p M'.h, iA p f ∈ polydiscFunctionSubring p M'.h := fun f => (hSh M'.h).1 f
  have hT : ∀ i j, M'.T i j ∈ polydiscFunctionSubring p M'.h := fun i j r hr => hS.2.2.1 r hr i j
  refine eigensectionsInKernelDelta_eq_of_row hH _ _ (fun r => ?_) (fun r => ?_) x ?_
  · rw [hδ]
    exact (hhol _ ((((hSh M'.h).2.2.2.2.2 ζ hζ).1 _ (hm _)).1)).1
  · simp only [hδ, Matrix.map_apply]
    have h1 := congrArg (res p z.G.io (fun a => z.β (π a)) ζ) (r1_row hp M' act c up U ⟨hP, hF, hB⟩ t u hLog r)
    rw [translateRes_sum _ _ hSh hζ _ fun l => mul_mem (hT l r) (hm _)] at h1
    rw [Finset.sum_congr rfl fun l _ => (translateRes_mul z.G.io (fun a => z.β (π a)) hSh hζ (hT l r) (hm _)).symm, ← h1]
    unfold AbsoluteGrothendieck.TransportRankOne.res
    rw [(sh_E hSh hζ hHT hLog (hm _)).2, hE]
  · rintro ⟨a, ha⟩
    exact r1_not_lat hCL hHy z x hx (π a) (by rw [ha, zero_add])

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem r1_Dim_of (hEx : MarkedGroupDataExist p) (hU : ClassesEqOnTorsionTranslates p) (hUh : vanishingCombinationIsPullback p) (hIso : KernelClassesInvariant p) (hFun : FunAuxiliaryStatement p)
    (hSh : TorsionTranslationRingHom p) (hKE : eigensectionInKernel p) : r1_Dim_St p := by
  intro X M z k cm k' M' ψ v π hcov x hx
  obtain ⟨-, hV, hψ, -, -, -, -, hπ⟩ := hcov
  obtain ⟨xs, hxs⟩ := r1_U_at hEx hU hUh z k' π hV hπ
  have hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ) := ⟨k, fun i => hψ _⟩
  have h1 : IsPrimePowerTorsionPoint p (1 : Fin M'.h → ℂ_[p]) := ⟨0, fun i => by simp⟩
  obtain ⟨w, hw⟩ := hxs (addCharBasisValues p ψ) hζ
  obtain ⟨w1, hw1⟩ := hxs 1 h1
  have hA := hKE X M M' z k' π hV hπ (addCharBasisValues p ψ) hζ x hx
  have hB := hKE X M M' z k' π hV hπ 1 h1 x hx
  have hres : ∀ f, res p z.G.io (fun a => z.β (π a)) 1 f = onS z.G.io (fun a => z.β (π a)) f := fun f => by
    rw [AbsoluteGrothendieck.TransportRankOne.res, (hSh M'.h).2.1 f]
  have hes := (hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => r1_beta_pull_lin z π a)).2.2.2.2.2.2.2.2.1
  have hT1 : M'.T.map (res p z.G.io (fun a => z.β (π a)) 1) = M'.T.map (onS z.G.io (fun a => z.β (π a))) := by
    ext i j
    simp only [Matrix.map_apply, hres]
  have hδ1 : (fun r => res p z.G.io (fun a => z.β (π a)) 1 (iA p (th p (M'.ab (M'.b r)))) - 1) =
      fun r => es (z.β (π (M'.ab (M'.b r)))) - 1 := by
    funext r
    rw [hres, ← hes]
    rfl
  have hK1 : EigensectionsInKernelDelta p (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) 1))
      (fun r => res p z.G.io (fun a => z.β (π a)) 1 (iA p (th p (M'.ab (M'.b r)))) - 1) x =
      KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io (fun a => z.β (π a)))) (fun r => M'.ab (M'.b r)) x := by
    rw [hT1, hδ1]
    exact KZ_expSeries_sub_one_eq_KK _ _ _ x
  refine ((LinearEquiv.ofEq _ _ hA).finrank_eq).trans ?_
  rw [(hw.2.2.2.2 x).2.2.2, ← (hw1.2.2.2.2 x).2.2.2]
  refine ((LinearEquiv.ofEq _ _ hB).finrank_eq).symm.trans ?_
  refine ((LinearEquiv.ofEq _ _ hK1).finrank_eq).trans ?_
  exact hIso X M M' z k' π hV hπ x

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
