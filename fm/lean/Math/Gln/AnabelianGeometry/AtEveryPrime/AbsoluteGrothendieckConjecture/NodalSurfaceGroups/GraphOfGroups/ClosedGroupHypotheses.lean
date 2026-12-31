import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.ClosedGroupHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension AbsoluteGrothendieck.CrossedProductExtension.InertiaSection

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem weights_zero_one_of_inertia_action_atEveryPrime (hp : 2 ≤ p) (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hP : ProP p π.ker) (hS : Surf p (⊤ : Subgroup π.ker)) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker)
    (hO : IsSectionConjOverInertia p π ρ) (hWE : KernelHomologyHodgeTateZeroOne p π) : OnlyWeightsZeroOne p ρ := by
  intro V H' k φ hV hH'o _ hφ0 hE
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have := finiteDimensional_continuousHom_open p hP hS V hV
  obtain ⟨H, hHo, hHI, hK, hsp⟩ := exists_open_inertia_span_eq_top p π hΓ hπ hP hS ρ hO hWE V hV
  obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent ℂ_[p] (weightZeroOneEigenHoms p π ρ V H)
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
    exact FreeSenOperatorExistence.th_coef (diffQuotientLimitZero_holds_atEveryPrime hp) ρ V bs w H hHo hHI hK hwE H' k ⟨φ, hE.1⟩ hH'o hE i (hk' i)
  exact congrArg Subtype.val (bs.repr.map_eq_zero_iff.1 h0)

theorem inertia_section_conj_hypotheses_atEveryPrime (hp : 2 ≤ p) (π : E →* Γ) {g : ℕ} {a b : Fin g → (⊤ : Subgroup π.ker)}
    (hH : IsInertiaCyclotomicSurfaceExtension p π a b) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ InertiaOfOpenSubgroup p Γ), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧
      ClosedSurfaceGroupHypothesesAtEveryPrime p (ρ.comp (Subgroup.inclusion h)) a b ∧ OnlyWeightsZeroOne p (ρ.comp (Subgroup.inclusion h)) ∧ OnlyWeightsZeroOne p ρ := by
  obtain ⟨hΓ, hπ, -, hP, hS, ⟨U, hU, h2⟩, hWE⟩ := hH
  have hS' : Surf p (⊤ : Subgroup π.ker) := ⟨g, a, b, hS⟩
  have hW := weights_zero_one_of_inertia_action_atEveryPrime p hp π hΓ hπ hP hS' ρ hO hWE
  have ho : IsOpen ((InertiaOfOpenSubgroup p Γ ⊓ InertiaOfOpenSubgroup p U : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
    (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ).inter (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hU)
  refine ⟨InertiaOfOpenSubgroup p Γ ⊓ InertiaOfOpenSubgroup p U, inf_le_left, ho, ⟨⟨hp, ho, hP, hS', ?_,
    closedGroupHypotheses_g1_res p _ ho (closedGroupHypotheses_g1 p π hΓ hπ hP hS' ρ hO hWE)⟩, hS, ?_⟩, w01_res p _ hW, hW⟩
  · have hc : Continuous (Subgroup.inclusion (inf_le_left : InertiaOfOpenSubgroup p Γ ⊓ InertiaOfOpenSubgroup p U ≤ InertiaOfOpenSubgroup p Γ)) :=
      continuous_subtype_val.subtype_mk fun σ => σ.2.1
    exact Continuous.comp (inertia_action_of_overI p π ρ hO) ((hc.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨s, -, hs, hρ⟩ := hO
  intro σ l l' hl hl'
  let τ : InertiaOfOpenSubgroup p Γ := Subgroup.inclusion inf_le_left σ
  have e : ∀ z : π.ker, ρ τ z = MulAut.conjNormal (s τ) z := fun z =>
    Subtype.ext (by rw [hρ, MulAut.conjNormal_apply])
  have h := h2 (s τ) (by rw [hs]; exact σ.2.2) (by rw [hs]; exact (σ : padicInertiaSubgroup p).2) l l' hl hl'
  show AbsoluteGrothendieck.SecondMomentModules.om p a b (fun z => l (ρ τ z)) (fun z => l' (ρ τ z)) = _
  simp only [e]
  rw [h]
  unfold AbsoluteGrothendieck.MarkedGraphOfGroups.chE
  rw [hs]
  rfl

end

end AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
