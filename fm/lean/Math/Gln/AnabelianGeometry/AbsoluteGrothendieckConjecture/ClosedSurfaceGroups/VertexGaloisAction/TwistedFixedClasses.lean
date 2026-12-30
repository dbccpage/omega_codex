import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.MarkedCusps

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cocyc_one {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    {ρ : H0 →* MulAut F} {D : Subgroup F} {h2 : H2 ≤ H0} {f2 : H2 → F} {ρ2 : H2 →* MulAut D}
    (hT : TwistOn p ρ D H2 h2 f2 ρ2) : f2 1 = 1 :=
  InertiaProjectiveLifting.SectionConsequences.crossedHom_cocycle_apply_one p (ρ.comp (Subgroup.inclusion h2)) f2 hT.2.1

theorem exists_open_cocycle_mem_subgroup {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    {ρ : H0 →* MulAut F} {D : Subgroup F} {h2 : H2 ≤ H0} {f2 : H2 → F} {ρ2 : H2 →* MulAut D}
    (hT : TwistOn p ρ D H2 h2 f2 ρ2) (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p))) (W : Subgroup F)
    (hW : IsOpen (W : Set F)) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H2 ∧
      ∀ σ : H2, (σ : padicInertiaSubgroup p) ∈ H → f2 σ ∈ W :=
  exists_open_inertia_subgroup_subset_nhds p hH2 (f2 ⁻¹' W) (hW.preimage hT.1) (by
    show f2 1 ∈ W
    rw [cocyc_one p hT]
    exact W.one_mem)

theorem coe_mem_ZG_of_twistOn {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) {D : Subgroup F}
    {h2 : H2 ≤ H0} {f2 : H2 → F} {ρ2 : H2 →* MulAut D} (hT : TwistOn p ρ D H2 h2 f2 ρ2)
    (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p))) (d : D) (hd : d ∈ GaloisEigenclassElements p ρ2) : (d : F) ∈ GaloisEigenclassElements p ρ := by
  intro W hW hdW
  obtain ⟨H, hHo, hH2', hK, hu⟩ := hd (W.comap D.subtype) (hW.preimage continuous_subtype_val) hdW
  obtain ⟨HW, hHWo, hHW0, hKW, -⟩ := hG1 W hW
  obtain ⟨Hf, hHfo, hHf2, hHf⟩ := exists_open_cocycle_mem_subgroup p hT hH2 W hW
  refine ⟨H ⊓ HW ⊓ Hf, by rw [Subgroup.coe_inf, Subgroup.coe_inf]; exact (hHo.inter hHWo).inter hHfo,
    fun σ hσ => h2 (hH2' hσ.1.1), fun σ hσ => hKW σ hσ.1.2, fun σ hσ => ?_⟩
  · obtain ⟨u, hu'⟩ := hu ⟨σ, hH2' hσ.1.1⟩ hσ.1.1
    refine ⟨u, fun lam hlam => ?_⟩
    have h1 := hu' (fun v : D => lam v)
      ⟨hlam.1.comp continuous_subtype_val.continuousOn (fun v hv => hv),
        fun x hx y hy => hlam.2 _ hx _ hy⟩
    rw [hT.2.2] at h1
    have hfW : f2 ⟨σ, hH2' hσ.1.1⟩ ∈ W := hHf _ hσ.2
    have hρd : ρ σ d ∈ W := (hKW σ hσ.1.2 d).2 hdW
    rw [hom_apply_conj_eq_of_mem p hlam hfW hρd] at h1
    exact h1

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
