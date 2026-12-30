import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.OpenStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveDescent₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem completeCurve_descent_from_open_subgroup : Dsc_Of p := by
  intro hD hp Γ E _ _ _ _ _ _ π g G3 ρ3 hΓ hπ hsu hP hg hS hC
  obtain ⟨hG3, -, s, hsc, hs, hρ'⟩ := hS
  have hρ : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹ := hρ'
  have : CompactSpace π.ker := AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨M, _, _, _, _, _, b, S, π0, a3, ε, hX⟩ := hC
  have hX' : IsCurveW p ρ3 (Fin.elim0 : Fin 0 → π.ker) g M b S π0 a3 ε := hX
  obtain ⟨hGr, hEp, hCu⟩ := ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hX'
  obtain ⟨ac, h1, h2, h3⟩ := hD hp G3 π.ker ρ3 g 0 Fin.elim0 M b S π0 a3 ε E (Γ.subtype.comp π) (dsK π) hX'
    hG3 (Or.inl trivial) (by omega) fun e => ⟨continuous_kernelConj π e, gMor_kernelConj π hs hρ e⟩
  obtain ⟨a', ha'⟩ := exists_induced_action_on_base_field h1 h2
  have hF := kernel_action_eq_galois_action h2
  obtain ⟨a, ha⟩ := exists_ringAut_factor_of_ker_trivial hsu a' (induced_action_ker_eq_one hX.2.2.2.2.1 h2 a' fun e => (ha' e).2.2)
  have hop : ∀ z : KernelFixedField₃ π0, IsOpen {e : E | ac e z = z} := fun z =>
    isOpen_stabilizer_extension_action π hG3 hsc hπ hs hρ ac z (h3 (continuous_section_conj_action π hsc hρ) z)
  obtain ⟨-, hpl⟩ := place_stabilisers_holds p M π.ker 0 Fin.elim0 b S π0 ε hGr hEp hCu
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
  · refine AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections.artinSurjectivity_holds E (KernelFixedField₃ π0) ac hop T fun z hz => ?_
    obtain ⟨m, rfl⟩ := (hfix z).1 fun d => hz d
    refine hT m fun σ => ?_
    obtain ⟨e, rfl⟩ := hsu σ
    apply (algebraMap M (KernelFixedField₃ π0)).injective
    rw [ha, ← (ha' e).2.2, hz]

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveDescent₂
