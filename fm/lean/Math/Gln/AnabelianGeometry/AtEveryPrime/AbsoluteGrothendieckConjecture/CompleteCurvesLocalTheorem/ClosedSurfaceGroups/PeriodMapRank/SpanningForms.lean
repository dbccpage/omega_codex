import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.SpanningForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.BlockPeriodMap

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_span_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (y : Fin M.h → z.G.CC)
    (h1 : ∀ j, z.G.frm (z.c j) y = 0) (h0 : ∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 0 c → z.G.frm c y = 0) : y = 0 := by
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
      · exact h0 _ (r1_up_wt_atEveryPrime hP (up l) (huc l) fun σ hσ a => hus σ hσ l a)
    | zero => simp [GF.frm]
    | add a b _ _ ha hb =>
      simp only [GF.frm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at ha hb ⊢
      rw [ha, hb, add_zero]
    | smul t a _ ha =>
      simp only [GF.frm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at ha ⊢
      rw [ha, mul_zero]
  funext i
  have := hall (Pi.single i 1) (htop ▸ Submodule.mem_top)
  simpa [GF.frm, Pi.single_apply, apply_ite z.G.io] using this

theorem r1_form_of_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC)
    (hx : z.RepresentsMarkedClass₂ x) (ρ : z.G.CC) (y : Fin (M.d + 1) → z.G.CC) (hρ : ρ ≠ 0) (hy : y ≠ 0)
    (hE : ∀ j k, z.E x j k = ρ * y j * y k) :
    ∃ (r : z.G.CC) (Y : Fin M.h → z.G.CC), r ≠ 0 ∧ ∀ i k, z.eta x i k = r * Y i * z.G.frm (z.c k) Y := by
  obtain ⟨-, -, hW, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
  have hl' : y l ≠ 0 := hl
  refine ⟨(ρ * y l * y l)⁻¹, fun i => z.eta x i l, inv_ne_zero (mul_ne_zero (mul_ne_zero hρ hl') hl'),
    fun i k => ?_⟩
  have hlin : ∀ c : Fin M.h → ℂ_[p], z.G.frm c (fun i => z.eta x i k * y l - z.eta x i l * y k) =
      z.G.frm c (fun i => z.eta x i k) * y l - z.G.frm c (fun i => z.eta x i l) * y k := fun c => by
    simp only [GF.frm, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have h0 := r1_span_atEveryPrime hEx z (fun i => z.eta x i k * y l - z.eta x i l * y k) (fun j => by
    have e1 : z.G.frm (z.c j) (fun i => z.eta x i k) = _ := hE j k
    have e2 : z.G.frm (z.c j) (fun i => z.eta x i l) = _ := hE j l
    rw [hlin, e1, e2]
    ring) (fun c hc => by rw [hlin, hW c hc k, hW c hc l, zero_mul, zero_mul, sub_zero])
  have h1 : z.eta x i k * y l - z.eta x i l * y k = 0 := congrFun h0 i
  have e3 : z.G.frm (z.c k) (fun i => z.eta x i l) = _ := hE k l
  rw [e3]
  field_simp
  linear_combination h1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
