import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.CycleUniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F}
variable {g : ℕ} {α β : Fin g → V}

variable (p) in
theorem formUniqueness_of_generatorsExist_atEveryPrime (hGEN : GenericOrGeneratorStatementAtEveryPrime p) : AuxiliaryLinearStatementAtEveryPrime p := by
  intro B c V V' hV hV' hle a κ hκ h
  obtain ⟨⟨g, α, β, hG, hg⟩, -⟩ := hGEN B c V hV.1
  have hg2 : 2 ≤ g := by have := hV.2; omega
  have key : ∀ ψ : c.F → ℂ_[p], (fun v : V => ψ v) ∈ WeightHomSpan p c.ρ V 0 → (fun v : V => ψ v) ≠ 0 → κ (ψ ^ a) = 0 := by
    intro ψ hψ h0
    obtain ⟨Φ, hΦ, hz⟩ := kl_nz hV.1 hG hg2 hψ h0
    obtain ⟨z, hz, hne⟩ := hz V' hV'
    have e := h _ (hΦ.sk (a + 2)) z hz
    rw [contraction_family_eq_choose_mul hΦ hκ (a := a) (fun i hi => by simpa using hi) _ (hle hz.1), Nat.add_sub_cancel_left] at e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hne)).resolve_left
      (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')
  refine kl_mon hκ.1 fun ψ hψ => ?_
  by_cases h0 : (fun v : V => ψ v) = 0
  · rcases a with _ | a
    · have hr := (hG.surface₃.iso 0 (Or.inl rfl)).2
      obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := WeightHomSpan p c.ρ V 0) fun hb => by
        rw [hb, finrank_bot] at hr
        omega
      exact key (extendByZeroLinear₂ p V x) (by simpa only [extendByZeroLinear_apply] using hx) (by simpa only [extendByZeroLinear_apply] using hne)
    · exact hκ.1 _ fun v hv => by simp [show ψ v = 0 from congrFun h0 ⟨v, hv⟩]
  · exact key ψ hψ h0

end

end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
