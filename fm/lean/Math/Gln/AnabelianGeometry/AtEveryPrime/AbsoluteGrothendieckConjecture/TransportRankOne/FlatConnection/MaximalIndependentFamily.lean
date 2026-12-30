import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.MaximalIndependentFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_mulVec_eq_mulVec_of_fibre_action_atEveryPrime (hJ : SenMatrixOnTorsionFibreAtEveryPrime p) (hp : 2 ≤ p) {d e R : ℕ} {act c up U T} (hB : Bare p d e R act c up U T)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (H : Subgroup (padicInertiaSubgroup p)) {m : ℕ} (E : Matrix (Fin R) (Fin m) ℂ_[p])
    (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p]) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hinj : Function.Injective E.mulVec) (hTE : T.map (evZ p ζ) * E = 0)
    (hcol : ∀ σ ∈ H, ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc σ) r j) (a : Matrix (Fin R) (Fin m) ℂ_[p])
    (ha : ∀ σ ∈ H, ∀ y : Fin m → ℂ_[p], ∃ b, chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ (a.mulVec y) -
      a.mulVec ((cc σ).mulVec fun j => σ • y j) = E.mulVec b) (y : Fin m → ℂ_[p]) : ∃ b, a.mulVec y = E.mulVec b := by
  obtain ⟨⟨H0, v, w, hH0, hv⟩, h2⟩ := hJ hp d e R act c up U T hB ζ hζ
  have hT := fun l => (hv l).2.1
  have hv' := fun l => (hv l).2.2
  have hH' : IsOpen ((H ⊓ H0 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hH0
  have hle := le_span_fixed_vectors_of_stable₂ p (H ⊓ H0) (imageCoordinateSubmodule v E) (smul_mem_imageCoordinateSubmodule U ζ v w H H0 _ hT hv' E cc hTE hcol)
  let g := v.equivFun.toLinearMap ∘ₗ E.mulVecLin
  have hg : Function.Injective g := v.equivFun.injective.comp hinj
  have hsp : Submodule.span ℂ_[p] {f | f ∈ imageCoordinateSubmodule v E ∧ ∀ σ ∈ H ⊓ H0, ∀ y, σ • f y = f y} ≤
      Submodule.map g ((LinearMap.range E.mulVecLin).comap a.mulVecLin) := by
    rw [Submodule.span_le]
    rintro u ⟨hu, hfix⟩
    obtain ⟨x, rfl⟩ := (mem_imageCoordinateSubmodule v E u).1 hu
    refine ⟨x, ?_, rfl⟩
    have h1 : ∀ σ ∈ H ⊓ H0, (cc σ).mulVec (fun j => σ • x j) = x := by
      intro σ hσ
      apply hinj
      apply v.equivFun.injective
      rw [← fib_E U ζ σ E (cc σ) (hcol σ hσ.1), equivFun_fib_mulVec U ζ v w H0 _ hT hv' E hTE σ hσ.2 x]
      funext y
      exact hfix σ hσ y
    obtain ⟨b, hb⟩ := (h2 (H ⊓ H0) m E cc hH' hinj hTE fun σ hσ => hcol σ hσ.1).1 (a.mulVec x) fun σ hσ => by
      have := ha σ hσ.1 x
      rwa [h1 σ hσ] at this
    exact ⟨b, hb.symm⟩
  obtain ⟨x, ⟨b, hb⟩, hxa⟩ := hsp (hle ((mem_imageCoordinateSubmodule v E _).2 ⟨y, rfl⟩))
  rw [← hg hxa]
  exact ⟨b, hb.symm⟩

end

end AbsoluteGrothendieck.TransportRankOne.Fl
