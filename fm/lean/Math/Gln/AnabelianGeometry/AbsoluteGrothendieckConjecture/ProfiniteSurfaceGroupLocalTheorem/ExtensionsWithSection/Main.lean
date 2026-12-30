import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.OpenStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.SplitCaseHypotheses

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ExtensionsWithSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.CrossedProductExtension AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem htg_of_hasOpenHodgeTateSection {π : E →* Γ} (h : HasOpenHodgeTateSection p π) : HasHodgeTateJetsSectionG1 p π := by
  obtain ⟨G3, H3, s, ρ3, ρ, ⟨hsc, hs, hρ⟩, ha, hG, hM⟩ := h
  obtain rfl : H3 = ClosedSurfaceGroups.InertiaOfOpenSubgroup p G3 := Subgroup.ext fun τ => ha.2.2.1 τ
  let j : ClosedSurfaceGroups.InertiaOfOpenSubgroup p G3 →* G3 := ((padicInertiaSubgroup p).subtype.comp (ClosedSurfaceGroups.InertiaOfOpenSubgroup p G3).subtype).codRestrict G3 fun τ => τ.2
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨G3, ρ, ⟨ha.1, fun σ hσ => ?_, s.comp j, hsc.comp hj, fun σ => hs (j σ), fun σ f => ?_⟩, hG, hM⟩
  · have := (π (s ⟨σ, hσ⟩)).2
    rwa [hs] at this
  · rw [← ha.2.2.2 σ (j σ) rfl]
    exact hρ _ f

theorem isCurveE_of_section_of_isCurve1 [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (hD : CompleteCurveDescent p) (hp : p ≠ 2) {π : E →* Γ}
    {g : ℕ} {G3 : Subgroup (padicAbsGaloisGroup p)} {s : G3 →* E} {ρ3 : G3 →* MulAut π.ker} (hπ : Continuous π)
    (hsu : Function.Surjective π) (hg : 2 ≤ g) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (hS : Sct p π s ρ3)
    (hC : AbsoluteGrothendieck.L1.IsCurve1 p ρ3 (nil π.ker) g) : IsCurveE p π.ker.subtype π (nil π.ker) g := by
  obtain ⟨hsc, hs, hρ⟩ := hS
  have : CompactSpace π.ker := AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨M, _, _, _, _, _, b, S, π0, a3, ε, hX⟩ := hC
  have hX' : IsCurveW p ρ3 (nil π.ker) g M b S π0 a3 ε := hX
  obtain ⟨hGr, hEp, hCu⟩ := ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hX'
  obtain ⟨ac, h1, h2, h3⟩ := hD hp G3 π.ker ρ3 g (nil π.ker) M b S π0 a3 ε E (Γ.subtype.comp π) (dsK π) hX'
    hG3 hg fun e => ⟨continuous_kernelConj π e, gMor_kernelConj π hs hρ e⟩
  obtain ⟨a', ha'⟩ := exists_induced_action_on_base_field h1 h2
  have hF := kernel_action_eq_galois_action h2
  obtain ⟨a, ha⟩ := exists_ringAut_factor_of_ker_trivial hsu a' (induced_action_ker_eq_one hX.2.2.2.2.1 h2 a' fun e => (ha' e).2.2)
  have hop : ∀ z : KernelFixedField₃ π0, IsOpen {e : E | ac e z = z} := fun z =>
    isOpen_stabilizer_extension_action π hG3 hsc hπ hs hρ ac z (h3 (continuous_section_conj_action π hsc hρ) z)
  obtain ⟨-, hpl⟩ := place_stabilisers_holds p M π.ker 0 (nil π.ker) b S π0 ε hGr hEp hCu
  have hA : Acts π0 (ac.comp π.ker.subtype) := fun γ z => hF γ z
  obtain ⟨hinj, -, hfix, -⟩ := hpl _ hA
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π0, a, ε, ac,
    hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2.1, fun σ => ?_, ?_, hop, hF,
    fun e z => by rw [ha]; exact (ha' e).2.2 z, fun T hT => ?_, hX.2.2.2.2.2.2.2.2.1, hX.2.2.2.2.2.2.2.2.2⟩
  · obtain ⟨e, rfl⟩ := hsu σ
    rw [ha e]
    exact ⟨(ha' e).1, fun c => c.elim0⟩
  · refine (injective_iff_map_eq_one ac).2 fun e he => ?_
    have k1 : a' e = 1 := RingEquiv.ext fun m => (algebraMap M (KernelFixedField₃ π0)).injective (by
      rw [← (ha' e).2.2, he]
      rfl)
    have k2 : ((π e : Γ) : padicAbsGaloisGroup p) = 1 := AlgEquiv.ext fun s => (algebraMap (Qb p) M).injective (by
      have := (ha' e).1 s
      rw [k1] at this
      exact this.symm)
    have k3 : e ∈ π.ker := MonoidHom.mem_ker.2 (Subtype.ext k2)
    have : (⟨e, k3⟩ : π.ker) = 1 := hinj (by
      show ac e = ac 1
      rw [he, map_one])
    exact congrArg Subtype.val this
  · refine ProfiniteSections.artinSurjectivity_holds E (KernelFixedField₃ π0) ac hop T fun z hz => ?_
    obtain ⟨m, rfl⟩ := (hfix z).1 fun d => hz d
    refine hT m fun σ => ?_
    obtain ⟨e, rfl⟩ := hsu σ
    apply (algebraMap M (KernelFixedField₃ π0)).injective
    rw [ha, ← (ha' e).2.2, hz]

theorem sp_eq {π : E →* Γ} {G3 : Subgroup (padicAbsGaloisGroup p)} {s : G3 →* E} {ρ3 : G3 →* MulAut π.ker}
    (hS : Sct p π s ρ3) : ρ3 = MulAut.conjNormal.comp s :=
  MonoidHom.ext fun σ => MulEquiv.ext fun v => Subtype.ext ((hS.2.2 σ v).trans (MulAut.conjNormal_apply _ _).symm)
end

theorem proPLocalTheorem_section_of_descent (hL : ClosedSurfaceTowers.LocalTheoremWithoutWeights p) (hD : CompleteCurveDescent p) : ProPLocalTheorem p (cS p) := by
  intro hp Γ E _ _ _ _ _ _ π g a b hΓ hπ hsu hP hab hH hC
  obtain ⟨⟨G3, H3, s, ρ3, ρ, hS, ha, hG, hM⟩, hN⟩ := hC
  have : CompactSpace π.ker := AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  refine isCurveE_of_section_of_isCurve1 hD hp hπ hsu hab.1 ha.1 hS (hL G3 H3 π.ker ρ3 ρ g a b ⟨hp, ?_, hP, ⟨g, a, b, hab⟩, ?_, hG⟩ hab ha
    (fun σ l l' hl hl' => ?_) hM ?_)
  · have e : (H3 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G3 : Set (padicAbsGaloisGroup p)) := Set.ext fun τ => ha.2.2.1 τ
    rw [e]
    exact ha.1.preimage continuous_subtype_val
  · let j : H3 → G3 := fun τ => ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have e : (fun q : H3 × π.ker => ρ q.1 q.2) = fun q : H3 × π.ker => ρ3 (j q.1) q.2 :=
      funext fun q => by rw [ha.2.2.2 q.1 (j q.1) rfl]
    show Continuous fun q : H3 × π.ker => ρ q.1 q.2
    rw [e]
    exact ha.2.1.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  · have := hH (s σ) l l' hl hl'
    rw [hS.2.1 σ] at this
    rw [sp_eq hS]
    exact this
  · rw [sp_eq hS]
    exact CuspidalSection.NS1_conj_section p π hπ G3 ha.1 s hS.2.1 _ hN

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ExtensionsWithSection
