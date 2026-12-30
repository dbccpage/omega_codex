import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.ExtensionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.EigenBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem finiteDimensional_continuousHoms_of_isOpen {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP l F) (hFr : IsFreeProP l (⊤ : Subgroup F))
    (N : Subgroup F) (hN : IsOpen (N : Set F)) : FiniteDimensional ℂ_[l] (ContinuousPadicComplexHoms l N) := by
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds l F hP hFr N hN
  let L : ContinuousPadicComplexHoms l N →ₗ[ℂ_[l]] (Fin h → ℂ_[l]) :=
    { toFun := fun f i => (f : N → ℂ_[l]) (a i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_zero_of_free N hN a ha _ f.2 (fun i => congrFun hf i)
  exact Module.Finite.of_injective L hinj

theorem chi_zpow_eq_cyclotomicCharPow (σ : padicInertiaSubgroup l) (k : ℤ) : AbsoluteGrothendieck.L0.chi l (σ : padicAbsGaloisGroup l) ^ k = cyclotomicCharPow l σ k := by
  rw [chiPow_eq]
  rfl

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ ℚ} {ι : Kb ℚ →+* Qb l}
  {H0 : Subgroup (padicInertiaSubgroup l)}

theorem eigenHom_of_section (ρ : H0 →* MulAut pr.ker) (s : H0 →* Gam pr l ι)
    (hs : ∀ σ : H0, (s σ : E × padicAbsGaloisGroup l).2 = ((σ : padicInertiaSubgroup l) : padicAbsGaloisGroup l))
    (hρ : ∀ (σ : H0) (f : pr.ker), ((ρ σ f : pr.ker) : E) = (s σ : E × padicAbsGaloisGroup l).1 * f * (s σ : E × padicAbsGaloisGroup l).1⁻¹)
    (U : Subgroup pr.ker) (ψ : U → ℂ_[l]) (hψ : isContinuousHomToCp l U ψ) (k : ℤ) (W : Subgroup (Gam pr l ι))
    (hW : ∀ g ∈ W, (g : E × padicAbsGaloisGroup l).2 ∈ padicInertiaSubgroup l → ∀ (u : U) (y : pr.ker),
        (y : E) = (g : E × padicAbsGaloisGroup l).1 * ((u : pr.ker) : E) * (g : E × padicAbsGaloisGroup l).1⁻¹ →
        ∃ hy : y ∈ U, ψ ⟨y, hy⟩ = AbsoluteGrothendieck.L0.chi l (g : E × padicAbsGaloisGroup l).2 ^ k * (g : E × padicAbsGaloisGroup l).2 • ψ u)
    (H : Subgroup (padicInertiaSubgroup l)) (hH : ∀ σ : H0, (σ : padicInertiaSubgroup l) ∈ H → s σ ∈ W) :
    isCyclotomicEigenHom l ρ U H k ψ := by
  refine ⟨hψ, fun σ hσ u hu => ?_⟩
  obtain ⟨hy, e⟩ := hW (s σ) (hH σ hσ) (by rw [hs]; exact σ.1.2) u (ρ σ (u : pr.ker)) (hρ σ u)
  rw [hs σ, chi_zpow_eq_cyclotomicCharPow] at e
  exact e

end
end AbsoluteGrothendieck.ThricePuncturedLine
