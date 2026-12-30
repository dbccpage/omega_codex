import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.InertiaHypotheses

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem ex_open (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {s : InertiaOfOpenSubgroup p Γ →* E}
    (hs : Continuous s) {W : Subgroup E} (hW : IsOpen (W : Set E)) :
    IsOpen (((W.comap s).map (InertiaOfOpenSubgroup p Γ).subtype : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
  rw [Subgroup.coe_map, Subgroup.coe_comap]
  exact (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ).isOpenMap_subtype_val _ (hW.preimage hs)

theorem ex_mem {s : InertiaOfOpenSubgroup p Γ →* E} {W : Subgroup E} (σ : InertiaOfOpenSubgroup p Γ)
    (h : (σ : padicInertiaSubgroup p) ∈ (W.comap s).map (InertiaOfOpenSubgroup p Γ).subtype) : s σ ∈ W := by
  obtain ⟨y, hy, hyσ⟩ := Subgroup.mem_map.1 h
  have : y = σ := Subtype.ext hyσ
  rw [← this]
  exact hy

theorem ex_w1 (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker} (hO : isInertiaSectionConjugation p π Γ ρ)
    (h : W1E p π) : W1 p ρ := by
  obtain ⟨V, ψ, U, hV, hU, h0, h1, h2⟩ := h
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  exact ⟨V, (U.comap s).map (InertiaOfOpenSubgroup p Γ).subtype, ψ, hV, ex_open hΓ hsc hU, Subgroup.map_subtype_le _, h0,
    inertiaSection_eigenvector p π Γ ρ s hs hρ V ψ h1 1 U (fun e he u y hy => by rw [zpow_one]; exact h2 e he u y hy) _
      fun σ hσ => ex_mem σ hσ⟩

theorem exists_open_span_weightZero_eigen_eq_top (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) {ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker}
    (hO : isInertiaSectionConjugation p π Γ ρ) (hWE : KernelHomologyHodgeTateZeroOne p π) (hn : ¬ W1E p π) (U : Subgroup π.ker) (hU : IsOpen (U : Set π.ker))
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p U)] :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ InertiaOfOpenSubgroup p Γ ∧ actionPreservesSubgroup p ρ H U ∧
      Submodule.span ℂ_[p] {ψ : ContinuousPadicComplexHoms p U | isCyclotomicEigenHom p ρ U H 0 (ψ : U → ℂ_[p])} = ⊤ := by
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨H1, hH1o, hH1, hK1⟩ := VertexGaloisAction.keeps_open p ρ (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ) (inertiaSection_action p π Γ ρ hO) U hU
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  let B := Module.finBasis ℂ_[p] (ContinuousPadicComplexHoms p U)
  choose n c g hg using fun j => Submodule.mem_span_set'.1 (hWE U hU _ (B j).2)
  choose k W hk hWo hW using fun q : (Σ j, Fin (n j)) => (g q.1 q.2).2.2
  let H : Subgroup (padicInertiaSubgroup p) := H1 ⊓ ⨅ q : (Σ j, Fin (n j)), ((W q).comap s).map (InertiaOfOpenSubgroup p Γ).subtype
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH1o.inter (isOpen_iInter_of_finite fun q => ex_open hΓ hsc (hWo q))
  have hmem : ∀ q : (Σ j, Fin (n j)), (⟨(g q.1 q.2 : U → ℂ_[p]), (g q.1 q.2).2.1⟩ : ContinuousPadicComplexHoms p U) ∈
      Submodule.span ℂ_[p] {ψ : ContinuousPadicComplexHoms p U | isCyclotomicEigenHom p ρ U H 0 (ψ : U → ℂ_[p])} := fun q => by
    rcases hk q with h | h
    · have h1 := inertiaSection_eigenvector p π Γ ρ s hs hρ U _ (g q.1 q.2).2.1 (k q) (W q) (hW q) H
        fun σ hσ => ex_mem σ (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hσ).2 q)
      rw [h] at h1
      exact Submodule.subset_span h1
    · have h0 : (g q.1 q.2 : U → ℂ_[p]) = 0 := by
        by_contra h0
        refine hn ⟨U, _, W q, hU, hWo q, h0, (g q.1 q.2).2.1, fun e he u y hy => ?_⟩
        have h2 := hW q e he u y hy
        rwa [h, zpow_one] at h2
      rw [show (⟨(g q.1 q.2 : U → ℂ_[p]), (g q.1 q.2).2.1⟩ : ContinuousPadicComplexHoms p U) = 0 from Subtype.ext h0]
      exact Submodule.zero_mem _
  refine ⟨H, hHo, inf_le_left.trans hH1, fun σ hσ u => hK1 σ (Subgroup.mem_inf.1 hσ).1 u, ?_⟩
  rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have e : B j = ∑ i, c j i • (⟨(g j i : U → ℂ_[p]), (g j i).2.1⟩ : ContinuousPadicComplexHoms p U) := by
    apply Subtype.ext
    funext u
    rw [SenOperatorFreeProP.FreeSenOperatorExistence.th_coe_sum, ← hg j, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [SetLike.mem_coe, e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem ⟨j, i⟩)

theorem weight_one_extension_of_weight_one (hp : p ≠ 2) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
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
    exact SenOperatorFreeProP.FreeSenOperatorExistence.th_coef (diffQuotientLimitZero_of_ne_two hp) ρ V bs (fun _ => 0) H hHo hHI hK hw H' 1 ⟨φ, hE.1⟩ hH'o hE i zero_ne_one
  exact congrArg Subtype.val (bs.repr.map_eq_zero_iff.1 h0)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
