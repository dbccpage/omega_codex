import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.EigenBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.Heis

namespace AbsoluteGrothendieck.CrossedProductExtension.InertiaSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem inertia_action_of_overI (π : E →* Γ) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ) :
    isJointlyContinuousAction p (InertiaOfOpenSubgroup p Γ) π.ker ρ := by
  obtain ⟨s, hsc, -, hρ⟩ := hO
  show Continuous fun q : InertiaOfOpenSubgroup p Γ × π.ker => ρ q.1 q.2
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun q : InertiaOfOpenSubgroup p Γ × π.ker => ρ q.1 q.2) =
      fun q => s q.1 * (q.2 : E) * (s q.1)⁻¹ := by
    funext q; exact hρ q.1 q.2
  rw [this]
  exact ((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hsc.comp continuous_fst).inv

theorem marked_of_overI (π : E →* Γ) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ) {n : ℕ}
    (x : Fin n → π.ker) (hM : IsMarkedExtension p π x) : Marked p ρ x := by
  obtain ⟨s, -, hs, hρ⟩ := hO
  intro c
  obtain ⟨u, hu, hu1, hconj⟩ := hM c
  refine ⟨u, hu, hu1, fun σ => ?_⟩
  obtain ⟨t, ht⟩ := hconj (s σ)
  refine ⟨t, ?_⟩
  apply Subtype.ext
  rw [hρ σ (x c), ht, hs σ]
  rfl
end

theorem freeP_top_of_markSys {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ}
    {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) : IsFreeProP p (⊤ : Subgroup F) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  exact ⟨_, _, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hM⟩

theorem finiteDimensional_hc_of_freeP {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (hFr : IsFreeProP p (⊤ : Subgroup F))
    (N : Subgroup F) (hN : IsOpen (N : Set F)) : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := by
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hP hFr N hN
  let L : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] (Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : N → ℂ_[p]) (a i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_zero_of_free N hN a ha _ f.2 (fun i => congrFun hf i)
  exact Module.Finite.of_injective L hinj

theorem chi_zpow_eq_cyclotomicCharPow₂ (σ : padicInertiaSubgroup p) (k : ℤ) : AbsoluteGrothendieck.L0.chi p (σ : padicAbsGaloisGroup p) ^ k = cyclotomicCharPow p σ k := by
  rw [chiPow_eq]
  rfl

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]

theorem inertia_section_eigen_homomorphism (π : E →* Γ) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (s : InertiaOfOpenSubgroup p Γ →* E)
    (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (hρ : ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹)
    (U : Subgroup π.ker) (ψ : U → ℂ_[p]) (hψ : isContinuousHomToCp p U ψ) (k : ℤ) (W : Subgroup E)
    (hW : ∀ e ∈ W, ∀ (u : U) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
        ∃ hy : y ∈ U, ψ ⟨y, hy⟩ = AbsoluteGrothendieck.L0.chi p (π e) ^ k * (π e : padicAbsGaloisGroup p) • ψ u)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : ∀ σ : InertiaOfOpenSubgroup p Γ, (σ : padicInertiaSubgroup p) ∈ H → s σ ∈ W) :
    isCyclotomicEigenHom p ρ U H k ψ := by
  refine ⟨hψ, fun σ hσ u hu => ?_⟩
  obtain ⟨hy, e⟩ := hW (s σ) (hH σ hσ) u (ρ σ (u : π.ker)) (hρ σ u)
  rw [hs σ, chi_zpow_eq_cyclotomicCharPow₂] at e
  exact e
end

end
end AbsoluteGrothendieck.CrossedProductExtension.InertiaSection
