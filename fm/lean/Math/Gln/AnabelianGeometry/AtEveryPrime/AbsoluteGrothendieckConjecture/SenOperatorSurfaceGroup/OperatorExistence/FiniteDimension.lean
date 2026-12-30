import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem th_fd_atEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hyp : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (N : Subgroup F) (hN : IsOpen (N : Set F)) :
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := by
  obtain ⟨h, a, b, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hyp.2.2.1 hyp.2.2.2.1 N hN
  let L : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : N → ℂ_[p]) (Sum.elim a b i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact th_zero_of_surf N hN a b ha _ f.2 (fun i => congrFun hf (Sum.inl i))
      (fun i => congrFun hf (Sum.inr i))
  exact Module.Finite.of_injective L hinj

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
