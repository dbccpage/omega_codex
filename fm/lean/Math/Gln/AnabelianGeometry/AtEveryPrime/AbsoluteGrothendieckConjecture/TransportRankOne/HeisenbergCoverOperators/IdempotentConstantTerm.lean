import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IdempotentConstantTerm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.WeightOneFormsBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SenMatrixSplitting

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PullbackFormsSpanAnnihilatorAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k' M'.V → (∀ w ∈ M'.V, M.ab w = π (M'.ab w)) →
    ∀ (c' : Fin (M'.d + 1) → Fin M'.h → ℂ_[p]) (ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)),
      (∀ l, M'.FormHasWeight 1 (c' l)) → LinearIndependent ℂ_[p] c' → (∀ j, c' (ι j) = pullbackFormCoords π (z.c j)) →
    ∀ c : Fin (M'.d + 1) → (padicRationalSpace p M'.h →+ ℂ_[p]), (∀ l a, c l (toV p a) = form (c' l) a) →
    ∀ la : Fin (M'.d + 1) → ℂ_[p], (∀ a, (∀ j, c (ι j) a = 0) → ∑ l, la l * c l a = 0) →
      ∀ l, l ∉ Set.range ι → la l = 0
variable {p}

theorem senMatrixOnTranslate_constantCoeff_idempotent_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hUh : PullbackFormsSpanAnnihilatorAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : ModAtEveryPrime X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F)
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hcov : isHeisenbergCover₂AtEveryPrime p z k i0 l0 k' M' ψ v π) :
    (senMatrixOnTranslateAtEveryPrime p z π ψ).map PowerSeries.constantCoeff * (senMatrixOnTranslateAtEveryPrime p z π ψ).map PowerSeries.constantCoeff =
      (senMatrixOnTranslateAtEveryPrime p z π ψ).map PowerSeries.constantCoeff := by
  obtain ⟨-, -, -, -, -, hV, hψ, -, -, -, -, hπ⟩ := hcov
  obtain ⟨c', ι, hwt, hind, hcι⟩ := pt_forms_atEveryPrime hEx z k' π hV hπ
  let G' : GaussField₂ p (M'.d + 1) := (hEx.2.1 (M'.d + 1)).some
  let z'' : PtAtEveryPrime M' := ⟨c', hwt, hind, G'⟩
  obtain ⟨act, c, up, U, -, -, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z'').2
  have hU1 := hUh X M M' z k' π hV hπ c' ι hwt hind hcι c hc
  obtain ⟨x, hx⟩ := hU (by have h1 := (Fact.out : p.Prime).two_le; have h2 : 2 ≤ p := X.hyp.1.1; omega) M'.d M'.e M'.R act c up U M'.T hB M.d z.G ι hU1
  obtain ⟨w, hw⟩ := hx (addCharBasisValues p ψ) ⟨k, fun i => hψ _⟩
  have hβ : beta p z.G.io z.G.θ (fun j => c (ι j)) = fun a => z.β (π a) := by
    funext a
    simp only [beta, PtAtEveryPrime.β]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hc]
      change _ * z.G.io (form (c' (ι j)) a) = _
      rw [hcι, form_pullbackFormCoords]
  rw [hβ] at hw
  exact T0_idem _ _ x w hw.1

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
