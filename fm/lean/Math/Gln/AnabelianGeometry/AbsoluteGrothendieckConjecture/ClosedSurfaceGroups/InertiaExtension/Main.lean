import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.FiniteOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem noStableClassPassesToInertia_of_finite (hS35 : AbsoluteGrothendieck.ProPTreeDecomposition.StabilityStep p) (hF : FinitelyManyStableClasses p) (hS : StableClassMemClosed p) :
    NoStableClassPassesToInertia p := by
  intro Γ E _ _ _ _ _ _ π ρ hΓ hπ hsurj hO
  have : CompactSpace π.ker := compactSpace_ker_galois_extension p π hπ
  refine ⟨?_, ?_⟩
  · rintro g n α β x hM hNS c hc hcx ⟨H, hHo, hHle, hH⟩
    obtain ⟨k, z, -, -, hZ⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.supportFinitelyManyProcyclic_holds p (InertiaOfOpenSubgroup p Γ) π.ker ρ g n α β x hM
    exact hNS c hc hcx (finite_conjCyc_orbit_of_maximal p π hΓ ρ hO z hZ hc
      (hS35 _ _ ρ g n α β x hM c H hHo hHle hH))
  · intro g a b hG hSS hχ hNS c hc hK
    obtain ⟨k, z, -, hZ⟩ := hF (InertiaOfOpenSubgroup p Γ) π.ker ρ g a b ⟨hG, hSS, hχ⟩
    refine hNS c hc ?_ (finite_conjCyc_orbit_of_maximal p π hΓ ρ hO z hZ hc
      (hS _ _ ρ g a b ⟨hG, hSS, hχ⟩ c hc hK))
    rintro ⟨i, -⟩
    exact i.elim0

theorem u0k_of (hN : NoStableClassPassesToInertia p) (hU : AbsoluteGrothendieck.SenWeightsSurfaceGroups.WeightTheoremNoStableClass p) : WeightTheoremGaloisGroupExtension p := by
  intro Γ E _ _ _ _ _ _ π ρ hΓ hπ hsurj hO g a b hG hSS hχ hNS
  have : CompactSpace π.ker := compactSpace_ker_galois_extension p π hπ
  exact hU _ _ ρ g a b hG hSS hχ ((hN Γ E π ρ hΓ hπ hsurj hO).2 g a b hG hSS hχ hNS)

theorem u1k_of (hN : NoStableClassPassesToInertia p) : WeightOccurrenceGaloisGroupExtension p := by
  intro Γ E _ _ _ _ _ _ π ρ hΓ hπ hsurj hO g n α β x hM hNS
  have : CompactSpace π.ker := compactSpace_ker_galois_extension p π hπ
  have hZ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.cuspSupportOfNoStableClass_holds p _ _ ρ g n α β x hM
    ((hN Γ E π ρ hΓ hπ hsurj hO).1 g n α β x hM hNS)
  obtain ⟨h1, h2, -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.uniformWeightsOfCuspSupport_holds p _ _ ρ g n α β x hM hZ
  exact ⟨hZ, h1, h2, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.uniform_weights_capped_groups p _ _ ρ g n α β x hM hZ⟩

theorem genus_zero_galois_extension : GenusZeroGaloisGroupExtension p := by
  intro Γ E _ _ _ _ _ _ π ρ hΓ hπ hsurj hO g n α β x hM hg
  have : CompactSpace π.ker := compactSpace_ker_galois_extension p π hπ
  exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.genus_zero_weights_zero_one p _ _ ρ g n α β x hM hg

theorem conditionDAtCuspsGaloisExtension_of_twist (hSE : AbsoluteGrothendieck.TruncatedMagnusSeries.SectionAtConjugateCusp p) (hI : AbsoluteGrothendieck.TruncatedMagnusSeries.HypothesesPassToTwist p)
    (hD : AbsoluteGrothendieck.TruncatedMagnusSeries.ConditionDOfWAtCusps p) : ConditionDOfWAtCuspsGaloisGroupExtension p := by
  intro Γ E _ _ _ _ _ _ π ρ hΓ hπ hsurj hO g n α β x hM hW c
  have : CompactSpace π.ker := compactSpace_ker_galois_extension p π hπ
  obtain ⟨f, ρ', hfc, hfm, hρ', hAt, -, -⟩ := hSE (InertiaOfOpenSubgroup p Γ) π.ker ρ n x hM.1.2.1 hM.1.2.2.1
    hM.1.2.2.2.2.1 hM.2.2 c 1
  have hAt' : AtCusp p ρ' (x c) := by simpa using hAt
  obtain ⟨hM', -, hW'⟩ := hI _ _ ρ g n α β x hM f ρ' hfc hfm hρ'
  refine ⟨ρ', ?_, hAt', hD _ _ ρ' g n α β x hM' (hW' hW) c hAt'⟩
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  have hf1 : f 1 = 1 := by
    have h := hfm 1 1
    rw [mul_one, map_one, MulAut.one_apply] at h
    exact (mul_eq_left.mp h.symm)
  refine ⟨{ toFun := fun σ => (f σ : E) * s σ, map_one' := ?_, map_mul' := ?_ }, ?_, ?_, ?_⟩
  · rw [hf1, map_one]; simp
  · intro σ τ
    rw [hfm, Subgroup.coe_mul, hρ, map_mul]; group
  · exact (continuous_subtype_val.comp hfc).mul hsc
  · intro σ
    show ((π ((f σ : E) * s σ) : Γ) : padicAbsGaloisGroup p) = _
    rw [map_mul, show π (f σ : E) = 1 from (f σ).2, one_mul, hs]
  · intro σ z
    show ((ρ' σ z : π.ker) : E) = (f σ : E) * s σ * z * ((f σ : E) * s σ)⁻¹
    rw [hρ', Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ]; group

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
