import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.SpanningOpenSubgroup

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem inertiaSection_G1 (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hP : ProP p π.ker) (hFr : IsFreeProP p (⊤ : Subgroup π.ker))
    (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) (hO : isInertiaSectionConjugation p π G3 ρ) (hWE : KernelHomologyHodgeTateZeroOne p π) :
    openSubgroupHomologyHodgeTate p (InertiaOfOpenSubgroup p G3) π.ker ρ := by
  intro U hU
  obtain ⟨H, hHo, hHI, hK, hsp⟩ := exists_open_span_weightZeroOneEigenHomsOver p π G3 hG3 hπ hP hFr ρ hO hWE U hU
  refine ⟨H, hHo, hHI, hK, fun φ hφ => ?_⟩
  have hm : (⟨φ, hφ⟩ : ContinuousPadicComplexHoms p U) ∈ Submodule.span ℂ_[p] (weightZeroOneEigenHomsOver p π G3 ρ U H) := hsp ▸ Submodule.mem_top
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hm
  choose k hk using fun i => (g i).2
  refine ⟨n, c, fun i => ((g i : ContinuousPadicComplexHoms p U) : U → ℂ_[p]), k, fun i => (hk i).2, ?_⟩
  funext u
  have e := congrFun (congrArg Subtype.val hg) u
  rw [FreeSenOperatorExistence.th_coe_sum] at e
  exact e.symm

theorem inertiaSection_W01 (hp : p ≠ 2) (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hP : ProP p π.ker) (hFr : IsFreeProP p (⊤ : Subgroup π.ker))
    (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) (hO : isInertiaSectionConjugation p π G3 ρ) (hWE : KernelHomologyHodgeTateZeroOne p π) : OnlyWeightsZeroOne p ρ := by
  intro V H' k φ hV hH'o _ hφ0 hE
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have := AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.finiteDimensional_hc_of_freeP p hP hFr V hV
  obtain ⟨H, hHo, hHI, hK, hsp⟩ := exists_open_span_weightZeroOneEigenHomsOver p π G3 hG3 hπ hP hFr ρ hO hWE V hV
  obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent ℂ_[p] (weightZeroOneEigenHomsOver p π G3 ρ V H)
  have hfin : b.Finite := hli.setFinite
  let _ : Fintype b := hfin.fintype
  let bs : Module.Basis b ℂ_[p] (ContinuousPadicComplexHoms p V) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan, hsp])
  have hw : ∀ i : b, ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ isCyclotomicEigenHom p ρ V H w ((bs i : ContinuousPadicComplexHoms p V) : V → ℂ_[p]) := by
    intro i
    rw [Module.Basis.mk_apply]
    exact hbS i.2
  choose w hw01 hwE using hw
  by_contra hk
  have hk' : ∀ i, w i ≠ k := fun i h => hk (by rw [← h]; exact hw01 i)
  apply hφ0
  have h0 : bs.repr ⟨φ, hE.1⟩ = 0 := by
    ext i
    rw [Finsupp.zero_apply]
    exact FreeSenOperatorExistence.th_coef (diffQuotientLimitZero_of_ne_two hp) ρ V bs w H hHo hHI hK hwE H' k ⟨φ, hE.1⟩ hH'o hE i (hk' i)
  exact congrArg Subtype.val (bs.repr.map_eq_zero_iff.1 h0)

theorem inertiaSection_MHyp_and_W01 (hp : p ≠ 2) (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hP : ProP p π.ker) {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
    (hMS : MarkSys p α β x) (hME : IsMarkedExtension p π x) (hWE : KernelHomologyHodgeTateZeroOne p π) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker)
    (hO : isInertiaSectionConjugation p π G3 ρ) : MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p G3) π.ker ρ α β x ∧ OnlyWeightsZeroOne p ρ := by
  have hFr := AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hMS
  exact ⟨⟨⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hG3, hP, hFr, inertiaSection_action p π G3 ρ hO, inertiaSection_G1 p π G3 hG3 hπ hP hFr ρ hO hWE⟩,
    hMS, inertiaSection_marked p π G3 ρ hO x hME⟩, inertiaSection_W01 p hp π G3 hG3 hπ hP hFr ρ hO hWE⟩
end

end
end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
