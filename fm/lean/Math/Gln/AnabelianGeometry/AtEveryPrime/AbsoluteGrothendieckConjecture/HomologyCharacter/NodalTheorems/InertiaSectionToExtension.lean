import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.InertiaSectionToExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem weight_one_extension_of_weight_one_atEveryPrime (hp : 2 ≤ p) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hfd : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p U))
    {ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker} (hO : isInertiaSectionConjugation p π Γ ρ) (hWE : KernelHomologyHodgeTateZeroOne p π) (h : W1 p ρ) : W1E p π := by
  obtain ⟨V, H', φ, hV, hH'o, -, hφ0, hE⟩ := h
  by_contra hn
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have := hfd V hV
  obtain ⟨H, hHo, hHI, hK, hsp⟩ := exists_open_span_weightZero_eigen_eq_top hΓ hπ hO hWE hn V hV
  obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent ℂ_[p] {ψ : ContinuousPadicComplexHoms p V | isCyclotomicEigenHom p ρ V H 0 (ψ : V → ℂ_[p])}
  have hfin : b.Finite := hli.setFinite
  let _ : Fintype b := hfin.fintype
  let bs : Module.Basis b ℂ_[p] (ContinuousPadicComplexHoms p V) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan, hsp])
  have hw : ∀ i : b, isCyclotomicEigenHom p ρ V H 0 ((bs i : ContinuousPadicComplexHoms p V) : V → ℂ_[p]) := by
    intro i
    rw [Module.Basis.mk_apply]
    exact hbS i.2
  apply hφ0
  have h0 : bs.repr ⟨φ, hE.1⟩ = 0 := by
    ext i
    rw [Finsupp.zero_apply]
    exact SenOperatorFreeProP.FreeSenOperatorExistence.th_coef (diffQuotientLimitZero_holds_atEveryPrime hp) ρ V bs (fun _ => 0) H hHo hHI hK hw H' 1 ⟨φ, hE.1⟩ hH'o hE i zero_ne_one
  exact congrArg Subtype.val (bs.repr.map_eq_zero_iff.1 h0)

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
