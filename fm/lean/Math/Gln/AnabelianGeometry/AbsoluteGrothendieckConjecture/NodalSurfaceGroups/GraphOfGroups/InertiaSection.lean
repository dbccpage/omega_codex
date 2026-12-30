import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension AbsoluteGrothendieck.CrossedProductExtension.InertiaSection
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finiteDimensional_continuousHom_open {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F))
    (N : Subgroup F) (hN : IsOpen (N : Set F)) : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := by
  obtain ⟨h, a, b, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hS N hN
  let L : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : N → ℂ_[p]) (Sum.elim a b i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf N hN a b ha _ f.2 (fun i => congrFun hf (Sum.inl i))
      (fun i => congrFun hf (Sum.inr i))
  exact Module.Finite.of_injective L hinj

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem exists_open_inertia_span_eq_top (π : E →* Γ)
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hP : ProP p π.ker)
    (hS : Surf p (⊤ : Subgroup π.ker)) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ)
    (hWE : KernelHomologyHodgeTateZeroOne p π) (U : Subgroup π.ker) (hU : IsOpen (U : Set π.ker)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ InertiaOfOpenSubgroup p Γ ∧ actionPreservesSubgroup p ρ H U ∧
      Submodule.span ℂ_[p] (weightZeroOneEigenHoms p π ρ U H) = ⊤ := by
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have := finiteDimensional_continuousHom_open p hP hS U hU
  obtain ⟨H1, hH1o, hH1, hK1⟩ := VertexGaloisAction.keeps_open p ρ (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ) (inertia_action_of_overI p π ρ hO) U hU
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  let B := Module.finBasis ℂ_[p] (ContinuousPadicComplexHoms p U)
  choose n c g hg using fun j => Submodule.mem_span_set'.1 (hWE U hU _ (B j).2)
  choose k W hk hWo hW using fun q : (Σ j, Fin (n j)) => (g q.1 q.2).2.2
  let H : Subgroup (padicInertiaSubgroup p) := H1 ⊓ ⨅ q : (Σ j, Fin (n j)), ((W q).comap s).map (InertiaOfOpenSubgroup p Γ).subtype
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    refine hH1o.inter (isOpen_iInter_of_finite fun q => ?_)
    rw [Subgroup.coe_map, Subgroup.coe_comap]
    exact (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ).isOpenMap_subtype_val _ ((hWo q).preimage hsc)
  have hHW : ∀ q : (Σ j, Fin (n j)), ∀ σ : InertiaOfOpenSubgroup p Γ, (σ : padicInertiaSubgroup p) ∈ H → s σ ∈ W q := by
    intro q σ hσ
    obtain ⟨y, hy, hyσ⟩ := Subgroup.mem_map.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hσ).2 q)
    have : y = σ := Subtype.ext hyσ
    rw [← this]
    exact hy
  have hmem : ∀ q : (Σ j, Fin (n j)),
      (⟨(g q.1 q.2 : U → ℂ_[p]), (g q.1 q.2).2.1⟩ : ContinuousPadicComplexHoms p U) ∈ weightZeroOneEigenHoms p π ρ U H :=
    fun q => ⟨k q, hk q, inertia_section_eigen_homomorphism p π ρ s hs hρ U _ (g q.1 q.2).2.1 (k q) (W q) (hW q) H (hHW q)⟩
  have hBj : ∀ j, B j ∈ Submodule.span ℂ_[p] (weightZeroOneEigenHoms p π ρ U H) := by
    intro j
    have e : B j = ∑ i, c j i • (⟨(g j i : U → ℂ_[p]), (g j i).2.1⟩ : ContinuousPadicComplexHoms p U) := by
      apply Subtype.ext
      funext u
      rw [FreeSenOperatorExistence.th_coe_sum, ← hg j, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem ⟨j, i⟩))
  refine ⟨H, hHo, inf_le_left.trans hH1, fun σ hσ u => hK1 σ (Subgroup.mem_inf.1 hσ).1 u, ?_⟩
  rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hBj j

end
end AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
