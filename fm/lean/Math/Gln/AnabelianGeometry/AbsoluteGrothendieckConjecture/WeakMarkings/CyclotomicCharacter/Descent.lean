import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.Main

namespace AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* Γ)

theorem exists_mem_cyc_iff_of_markU [T2Space E] {n : ℕ} {x : Fin n → π.ker} {w : Γ →* ℤ_[p]ˣ} (hM : IsWeakMarking p π x w) (e : E)
    (c : Fin n) :
    ∃ t : π.ker, ∀ y : π.ker, y ∈ Cyc (x c) ↔ dsK π e y ∈ Cyc (t * x c * t⁻¹) := by
  obtain ⟨u, hu, hu1, hE⟩ := hM c
  obtain ⟨t, ht⟩ := hE e
  let θ : π.ker ≃* π.ker := (dsK π e).trans (MulAut.conj t⁻¹)
  have hθ : ∀ y, θ y = t⁻¹ * dsK π e y * t := fun y => by simp [θ]
  have hθc : Continuous θ := by
    have : (θ : π.ker → π.ker) = fun y : π.ker => t⁻¹ * dsK π e y * t := funext hθ
    rw [this]
    exact (continuous_const.mul (continuous_kernelConj π e)).mul continuous_const
  have h : θ (u (Multiplicative.ofAdd 1)) =
      u (Multiplicative.ofAdd ((w (π e) : ℤ_[p]ˣ) : ℤ_[p])) := by
    rw [hu1, hθ]
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_kernelConj, ht]
    group
  refine ⟨t, fun y => ?_⟩
  rw [PlaceStabilisers.mem_cyc_conj_iff₄, ← hθ, ← hu1, ← CrossedProductTowers.LA.range_padicHom_eq_procyclic hu]
  exact mem_range_iff_map_mem_range_of_unit hu hθc _ h y

theorem keepC_of_markU [T2Space E] {n : ℕ} {x : Fin n → π.ker} {w : Γ →* ℤ_[p]ˣ} (hM : IsWeakMarking p π x w) (e : E) :
    PreservesCuspClasses x x (dsK π e) :=
  ⟨fun c => let ⟨t, ht⟩ := exists_mem_cyc_iff_of_markU π hM e c; ⟨c, t, ht⟩,
    fun c => let ⟨t, ht⟩ := exists_mem_cyc_iff_of_markU π hM e c; ⟨c, t, ht⟩⟩

theorem isCurveE_of_isCurve1_descent [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (hp : p ≠ 2) {g n : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} {w : Γ →* ℤ_[p]ˣ} {G3 : Subgroup (padicAbsGaloisGroup p)} {s : G3 →* E}
    {ρ3 : G3 →* MulAut π.ker} (hπ : Continuous π) (hsu : Function.Surjective π) (hP : ProP p π.ker)
    (hMS : MarkSys p α β x) (hME : IsWeakMarking p π x w) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (hsc : Continuous s)
    (hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ)
    (hρ : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹)
    (hC : AbsoluteGrothendieck.L1.IsCurve1 p ρ3 x g) : CrossedProductExtension.IsCurveE p π.ker.subtype π x g := by
  have : CompactSpace π.ker := AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨M, _, _, _, _, _, b, S, π0, a3, ε, hX⟩ := hC
  have hX' : IsCurveW p ρ3 x g M b S π0 a3 ε := hX
  obtain ⟨hGr, hEp, hCu⟩ := ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hX'
  have hx := ProPIsomorphismAssembly.cusp_generator_ne_one (isomorphism_hypotheses_hold p) (centralisers_torsion_holds p) (cuspSectionOpenSubgroup_holds p) hp hX' hG3 hMS.2.1
  obtain ⟨ac, h1, h2, h3⟩ := curveDescentPosCusps_holds p hp G3 π.ker ρ3 g n x M b S π0 a3 ε E (Γ.subtype.comp π) (dsK π) hX'
    hG3 hMS.1 hMS.2.1 fun e => ⟨continuous_kernelConj π e, keepC_of_markU π hME e, gMor_kernelConj π hs hρ e⟩
  obtain ⟨a', ha'⟩ := exists_induced_action_on_base_field h1 h2
  have hF := kernel_action_eq_galois_action h2
  obtain ⟨a, ha⟩ := exists_ringAut_factor_of_ker_trivial hsu a' (induced_action_ker_eq_one hX.2.2.2.2.1 h2 a' fun e => (ha' e).2.2)
  have hop : ∀ z : KernelFixedField₃ π0, IsOpen {e : E | ac e z = z} := fun z =>
    isOpen_stabilizer_extension_action π hG3 hsc hπ hs hρ ac z (h3 (continuous_section_conj_action π hsc hρ) z)
  obtain ⟨-, hpl⟩ := place_stabilisers_holds p M π.ker n x b S π0 ε hGr hEp hCu
  have hA : Acts π0 (ac.comp π.ker.subtype) := fun γ z => hF γ z
  obtain ⟨hinj, -, hfix, -⟩ := hpl _ hA
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π0, a, ε, ac,
    hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2.1, fun σ => ?_, ?_, hop, hF,
    fun e z => by rw [ha]; exact (ha' e).2.2 z, fun T hT => ?_, hX.2.2.2.2.2.2.2.2.1, hX.2.2.2.2.2.2.2.2.2⟩
  · obtain ⟨e, rfl⟩ := hsu σ
    rw [ha e]
    obtain ⟨Ψ, hΨ⟩ := (ha' e).2.1
    exact ⟨(ha' e).1, mem_cusp_place_iff_map_mem hp hP hMS hGr hEp hCu hx (ha' e).1 hΨ (exists_mem_cyc_iff_of_markU π hME e)⟩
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
  · refine CrossedProductExtension.ProfiniteSections.artinSurjectivity_holds E (KernelFixedField₃ π0) ac hop T fun z hz => ?_
    obtain ⟨m, rfl⟩ := (hfix z).1 fun d => hz d
    refine hT m fun σ => ?_
    obtain ⟨e, rfl⟩ := hsu σ
    apply (algebraMap M (KernelFixedField₃ π0)).injective
    rw [ha, ← (ha' e).2.2, hz]

end
end AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
