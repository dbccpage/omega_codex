import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IndependenceFromDescent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IdempotentConstantTerm

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def weightFormsDescendAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k' M'.V → (∀ w ∈ M'.V, M.ab w = π (M'.ab w)) → ∀ (n : ℕ) (la : Fin n → ℂ_[p])
    (c' : Fin n → Fin M'.h → ℂ_[p]), (∀ l, M'.FormHasWeight 1 (c' l)) →
    (∀ a : M'.B, π a = 0 → form (∑ l, la l • c' l) a = 0) →
    ∑ l, la l • c' l ∈ Submodule.span ℂ_[p] (Set.range fun j => pullbackFormCoords π (z.c j))
variable {p}

theorem pullbackFormsIndependence_of_weightFormsDescend_atEveryPrime (hD : weightFormsDescendAtEveryPrime p) : PullbackFormsSpanAnnihilatorAtEveryPrime p := by
  intro X M M' z k' π hV hπ c' ι hwt hind hcι c hc la H
  have h1 : ∀ a : M'.B, π a = 0 → form (∑ l, la l • c' l) a = 0 := by
    intro a ha
    have h2 := H (toV p a) fun j => by rw [hc, hcι, form_pullbackFormCoords, ha]; simp [form]
    rw [form_lin_c, ← h2]
    exact Finset.sum_congr rfl fun l _ => by rw [hc]
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1
    (hD X M M' z k' π hV hπ _ la c' hwt h1)
  classical
  let g : Fin (M'.d + 1) → ℂ_[p] := fun l => ∑ j, if ι j = l then μ j else 0
  have hg : ∑ l, g l • c' l = ∑ l, la l • c' l := by
    rw [← hμ]
    simp only [g, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hcι]
  have h3 : ∑ l, (la l - g l) • c' l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hg, sub_self]
  intro l hl
  have h4 := Fintype.linearIndependent_iff.1 hind _ h3 l
  have h5 : g l = 0 := Finset.sum_eq_zero fun j _ => if_neg fun h => hl ⟨j, h⟩
  rw [h5, sub_zero] at h4
  exact h4

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
