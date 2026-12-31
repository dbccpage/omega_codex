import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.WeightOneCombinations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem h2_disj_atEveryPrime {X : CtxAtEveryPrime p} {M' : ModAtEveryPrime X} (z' : PtAtEveryPrime M') (act' : OpenInertiaAction p M'.h)
    (C : Fin (M'.d + 1) → (padicRationalSpace p M'.h →+ ℂ_[p])) (UP : Fin M'.e → (padicRationalSpace p M'.h →+ ℂ_[p]))
    (hHT : openActionHodgeTateData p M'.d M'.e act' C UP) (hC : ∀ j a, C j (toV p a) = form (z'.c j) a)
    (v : Fin M'.h → ℂ_[p]) (h1 : v ∈ Submodule.span ℂ_[p] (Set.range z'.c))
    (h2 : v ∈ Submodule.span ℂ_[p] (Set.range fun m i => UP m (Pi.single i 1))) : v = 0 := by
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h1
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h2
  have hCi : ∀ j i, C j (Pi.single i 1) = z'.c j i := fun j i => by
    rw [single_one_eq_toV, hC, form_single_one₂]
  have hβi : ∀ i, ∑ m, β m * UP m (Pi.single i 1) = ∑ j, α j * z'.c j i := fun i => by
    have := congrFun hβ i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have key := hHT.2.2.2.2.2.2.2 α (-β) fun a => by
    simp only [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (C _) (hHT.2.2.1 _) a,
      AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (UP _) (hHT.2.2.2.1 _) a, hCi, Finset.mul_sum, Pi.neg_apply]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (m : Fin M'.e) (i : Fin M'.h) => -β m * (algebraMap ℚ_[p] ℂ_[p] (a i) * UP m (Pi.single i 1))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e := hβi i
    calc ∑ j, α j * (algebraMap ℚ_[p] ℂ_[p] (a i) * z'.c j i) +
          ∑ m, -β m * (algebraMap ℚ_[p] ℂ_[p] (a i) * UP m (Pi.single i 1))
        = algebraMap ℚ_[p] ℂ_[p] (a i) * ((∑ j, α j * z'.c j i) - ∑ m, β m * UP m (Pi.single i 1)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := by rw [e, sub_self, mul_zero]
  rw [key.1]
  simp

end

end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
