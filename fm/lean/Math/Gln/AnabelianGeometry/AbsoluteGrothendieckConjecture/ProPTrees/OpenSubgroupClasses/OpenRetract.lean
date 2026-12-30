import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.SubgroupCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RelationDescent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.CuspClassExponent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finiteRankClosedSubgroupRetract_holds : FiniteRankClosedSubgroupRetract p := by
  intro F _ _ _ _ _ _ hP hFr G U0 hGc hU0 hGU0 hfd
  have hGcpt : CompactSpace G := isCompact_iff_compactSpace.1 hGc.isCompact
  obtain ⟨r, g, χ, hχg, hχsp⟩ := exists_dual_points_basis (locallyConstantHomsZMod p G)
  have hext : ∀ i, ∃ (U : Subgroup F) (h' : F → ZMod p), IsOpen (U : Set F) ∧ G ≤ U ∧
      isLocallyConstantHomZMod p U h' ∧ ∀ x ∈ G, h' x = zmodExtendByZero p G (χ i) x :=
    fun i => AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.exists_open_extension_of_character p G _ (hat_hom p G _ (χ i).2)
  choose Ui h' hUio hGUi hh' hh'G using hext
  let U : Subgroup F := U0 ⊓ ⨅ i, Ui i
  have hUo : IsOpen (U : Set F) := by
    show IsOpen ((U0 : Set F) ∩ ((⨅ i, Ui i : Subgroup F) : Set F))
    rw [Subgroup.coe_iInf]
    exact hU0.inter (isOpen_iInter_of_finite hUio)
  have hUU0 : U ≤ U0 := inf_le_left
  have hUUi : ∀ i, U ≤ Ui i := fun i => inf_le_right.trans (iInf_le _ i)
  have hGU : G ≤ U := le_inf hGU0 (le_iInf hGUi)
  have hUc : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hUo).isCompact
  have hPU : ProP p U := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hUo
  obtain ⟨R, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hP hFr U hUo
  have hv : FreeSys p (⊤ : Subgroup U) R fun j => Subgroup.topEquiv.symm (a j) :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_free_map p (Subgroup.topEquiv (G := U)).symm
      (continuous_id.subtype_mk _) continuous_subtype_val a ha
  let y : Fin r → U := fun j => ⟨g j, hGU (g j).2⟩
  have hfi : ∀ i, (fun u : U => h' i u) ∈ locallyConstantHomsZMod p U := fun i => restrict_mem_modPHom_of_le p (Ui i) U (hUUi i) _ (hh' i)
  have hfy : ∀ i e, h' i (y e) = if e = i then 1 else 0 := by
    intro i e
    show h' i (g e) = _
    rw [hh'G i _ (g e).2, zmodExtendByZero_coe, hχg]
  have hind : ∀ ξ : Fin r → ZMod p, ∃ l ∈ locallyConstantHomsZMod p U, ∀ e, l (y e) = ξ e := by
    intro ξ
    refine ⟨∑ i, ξ i • (fun u : U => h' i u),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hfi i), fun e => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [hfy, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hB := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_main p U hPU R _ hv
  obtain ⟨h, u, hhm, hsep⟩ := hB.2 r y hind
  let w : Fin (h + r) → U := Fin.append u y
  let v' : Fin R → (⊤ : Subgroup U) := fun k => ⟨w (Fin.cast hhm.symm k), Subgroup.mem_top _⟩
  have hv' : FreeSys p ⊤ R v' := hB.1 v' (by
    intro l hl hl0
    apply hsep l hl
    · intro j
      have h1 := hl0 (Fin.cast hhm (Fin.castAdd r j))
      simpa [v', w] using h1
    · intro e
      have h1 := hl0 (Fin.cast hhm (Fin.natAdd h e))
      simpa [v', w] using h1)
  have hGP : ProP p G := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP G
  obtain ⟨ψ, hψc, hψv⟩ := exists_continuous_hom_of_free_system p v' hv' G hGP
    (fun k => Fin.append (fun _ : Fin h => (1 : G)) g (Fin.cast hhm.symm k))
  refine ⟨U, hGU, ψ, hUo, hUU0, hψc, ?_⟩
  have hψg : ∀ j, ψ (y j) = g j := by
    intro j
    have h1 := hψv (Fin.cast hhm (Fin.natAdd h j))
    simpa [v', w] using h1
  let E : Subgroup G := MonoidHom.eqLocus (ψ.comp (Subgroup.inclusion hGU)) (MonoidHom.id G)
  have hEc : IsClosed (E : Set G) :=
    isClosed_eq (hψc.comp (continuous_subtype_val.subtype_mk _)) continuous_id
  intro x
  by_contra hx
  have hxE : x ∉ E := hx
  obtain ⟨m, hm, ⟨z, hz⟩, hmE⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hGP E hEc hxE
  apply hz
  have hmg : ∀ j, m (g j) = 0 := fun j => hmE _ (hψg j)
  have h2 := hχsp ⟨m, hm⟩
  have h3 := congrArg (fun f : locallyConstantHomsZMod p G => (f : G → ZMod p) z) h2
  simp only [hmg, zero_smul, Finset.sum_const_zero] at h3
  simpa using h3
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
