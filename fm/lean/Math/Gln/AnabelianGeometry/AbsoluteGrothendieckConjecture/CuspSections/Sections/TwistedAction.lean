import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Independence
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sec_act_tw {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ ρ' : H0 →* MulAut F) (f : H0 → F) (hf : Continuous f)
    (hk : ∀ σ z, ρ' σ z = f σ * ρ σ z * (f σ)⁻¹) (hA : isJointlyContinuousAction p H0 F ρ) : isJointlyContinuousAction p H0 F ρ' := by
  show Continuous fun q : H0 × F => ρ' q.1 q.2
  have e : (fun q : H0 × F => ρ' q.1 q.2) = fun q => f q.1 * ρ q.1 q.2 * (f q.1)⁻¹ := by
    funext q; exact hk q.1 q.2
  rw [e]
  exact ((hf.comp continuous_fst).mul hA).mul (hf.comp continuous_fst).inv

theorem hypothesesPassToTwist_holds : HypothesesPassToTwist p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM f ρ' hf hcoc hk
  obtain ⟨⟨hp, hH0, hP, hFr, hA, hG1⟩, hMS, hMk⟩ := hM
  have hA' : isJointlyContinuousAction p H0 F ρ' := sec_act_tw p ρ ρ' f hf hk hA
  have hk' : ∀ σ z, ρ σ z = (f σ)⁻¹ * ρ' σ z * ((f σ)⁻¹)⁻¹ := fun σ z => by rw [hk]; group
  have hcoc' : ∀ σ τ, (fun σ => (f σ)⁻¹) (σ * τ) = (f σ)⁻¹ * ρ' σ ((f τ)⁻¹) := fun σ τ => by
    show (f (σ * τ))⁻¹ = _
    rw [hcoc, hk, map_inv]; group
  refine ⟨⟨⟨hp, hH0, hP, hFr, hA', g1_tr p ρ ρ' f hk hcoc hf hA hH0 hG1⟩, hMS, ?_⟩,
    ZG_subset_ZG_of_sections p ρ' ρ (fun σ => (f σ)⁻¹) hk' hcoc' hf.inv hA' hH0,
    fun hW => w01_tr p ρ ρ' f hk hcoc hf hA hH0 hW⟩
  intro c
  obtain ⟨e, he, he1, ht⟩ := hMk c
  refine ⟨e, he, he1, fun σ => ?_⟩
  obtain ⟨t, htt⟩ := ht σ
  exact ⟨f σ * t, by rw [hk, htt]; group⟩

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
