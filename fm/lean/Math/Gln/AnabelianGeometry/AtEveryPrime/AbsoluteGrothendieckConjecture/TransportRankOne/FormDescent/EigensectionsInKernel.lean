import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.EigensectionsInKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.EigenvaluesOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.ClassNotInLattice

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eigensectionMemKerOnTranslate_holds_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hCL : ClassesOfPointAtEveryPrime p)
    (hSh : TorsionTranslationRingHom p) (hHy : EtaExistsUnique p) : eigensectionMemKerOnTranslateAtEveryPrime p := by
  intro X M M' z k' π _ hL hV hπ ζ hζ x hx
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨c', ι, hwt, hind, hcι⟩ := pt_forms_atEveryPrime hEx z k' π hV hπ
  let z' : PtAtEveryPrime M' := ⟨c', hwt, hind, (hEx.2.1 (M'.d + 1)).some⟩
  obtain ⟨act, c, up, U, hP, hF, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z').2
  obtain ⟨hHT, H0, H1, n1, c1, -, hS⟩ := id hB
  obtain ⟨t, u, hLog⟩ := hS.2.2.2.2.1
  have hβ : beta p z.G.io (fun l => ∑ j, if ι j = l then z.G.θ j else 0) c = fun a => z.β (π a) := by
    funext a
    simp only [beta, PtAtEveryPrime.β, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hc]
    change _ * z.G.io (form (c' (ι j)) a) = _
    rw [hcι, form_pullbackFormCoords]
  have hE := ((hO M'.d M'.e c up z.G.CC z.G.io fun l => ∑ j, if ι j = l then z.G.θ j else 0).2.2.2
    act t u hHT hLog).2.2
  rw [hβ] at hE
  have hH := holomorphicClosureProperties_of_disc hFun z.G (fun a => z.β (π a)) fun a => beta_pull_lin_atEveryPrime z π a
  have hhol := (hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => beta_pull_lin_atEveryPrime z π a)).2.2.2.2.2.2.2.2.2
  have hδ : ∀ r, res p z.G.io (fun a => z.β (π a)) ζ (iA p (th p (M'.ab (M'.b r)))) - 1 =
      res p z.G.io (fun a => z.β (π a)) ζ (iA p (th p (delAtEveryPrime p M' r) - 1)) := fun r => by
    rw [← translateRestrictionHom_apply hSh _ _ ζ hζ, ← translateRestrictionHom_apply hSh _ _ ζ hζ, map_sub, map_one]
    rfl
  have hm : ∀ f : padicIntMvPowerSeries p M'.h, iA p f ∈ Fl.polydiscFunctionSubring p M'.h := fun f => (hSh M'.h).1 f
  have hT : ∀ i j, M'.T i j ∈ Fl.polydiscFunctionSubring p M'.h := fun i j r hr => hS.2.2.1 r hr i j
  refine eigensectionsInKernelDelta_eq_of_row hH _ _ (fun r => ?_) (fun r => ?_) x ?_
  · rw [hδ]
    exact (hhol _ ((((hSh M'.h).2.2.2.2.2 ζ hζ).1 _ (hm _)).1)).1
  · simp only [hδ, Matrix.map_apply]
    have h1 := congrArg (res p z.G.io (fun a => z.β (π a)) ζ) (groupElement_sub_one_row_commutes_senOperator_atEveryPrime hp M' act c up U ⟨hP, hF, hB⟩ t u hLog r)
    rw [translateRes_sum _ _ hSh hζ _ fun l => mul_mem (hT l r) (hm _)] at h1
    rw [Finset.sum_congr rfl fun l _ => (translateRes_mul z.G.io (fun a => z.β (π a)) hSh hζ (hT l r) (hm _)).symm, ← h1]
    unfold res
    rw [(sh_E hSh hζ hHT hLog (hm _)).2, hE]
  · rintro ⟨a, ha⟩
    exact h2_not_lat_atEveryPrime hCL hHy z hL x hx (π a) (by rw [ha, zero_add])

end

end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
