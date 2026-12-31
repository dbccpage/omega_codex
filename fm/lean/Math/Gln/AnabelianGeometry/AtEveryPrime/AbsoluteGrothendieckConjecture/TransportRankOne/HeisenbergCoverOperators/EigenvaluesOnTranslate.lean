import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.EigenvaluesOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IdempotentConstantTerm

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def eigensectionMemKerOnTranslateAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsFull → z.Level → M.IsModPowerKernel k' M'.V → (∀ w ∈ M'.V, M.ab w = π (M'.ab w)) →
    ∀ ζ : Fin M'.h → ℂ_[p], IsPrimePowerTorsionPoint p ζ → ∀ x, z.Cl x →
      EigensectionsInKernelDelta p (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) ζ))
        (fun r => res p z.G.io (fun a => z.β (π a)) ζ (iA p (th p (M'.ab (M'.b r)))) - 1) x =
      Eig (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) ζ)) x
variable {p}

theorem U_at_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hUh : PullbackFormsSpanAnnihilatorAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) :
    ∃ xs : Fin M'.R → z.G.CC, ∀ ζ : Fin M'.h → ℂ_[p], (∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) →
      ∃ w, EigBasis p (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) ζ)) xs w := by
  obtain ⟨c', ι, hwt, hind, hcι⟩ := pt_forms_atEveryPrime hEx z k' π hV hπ
  let G' : GaussField₂ p (M'.d + 1) := (hEx.2.1 (M'.d + 1)).some
  let z'' : PtAtEveryPrime M' := ⟨c', hwt, hind, G'⟩
  obtain ⟨act, c, up, U, -, -, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z'').2
  have hU1 := hUh X M M' z k' π hV hπ c' ι hwt hind hcι c hc
  obtain ⟨x, hx⟩ := hU (by have h1 := (Fact.out : p.Prime).two_le; have h2 : 2 ≤ p := X.hyp.1.1; omega)
    M'.d M'.e M'.R act c up U M'.T hB M.d z.G ι hU1
  have hβ : beta p z.G.io z.G.θ (fun j => c (ι j)) = fun a => z.β (π a) := by
    funext a
    simp only [beta, PtAtEveryPrime.β]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hc]
      change _ * z.G.io (form (c' (ι j)) a) = _
      rw [hcι, form_pullbackFormCoords]
  refine ⟨x, fun ζ hζ => ?_⟩
  obtain ⟨w, hw⟩ := hx ζ hζ
  rw [hβ] at hw
  exact ⟨w, hw⟩

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
