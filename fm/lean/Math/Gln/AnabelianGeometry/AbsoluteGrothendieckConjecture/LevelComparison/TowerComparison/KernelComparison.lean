import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.LevelPairs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.IdentificationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ArtinTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.InducedActions

namespace AbsoluteGrothendieck.LevelTreeComparison.TowerComparison₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Id
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem mem_normaliser_of_centralisesModProPResidual {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {p : ℕ} {N V : Subgroup F} {s : F}
    (hO : Op p N ≤ V) (h : CentralisesModProPResidual p N V s) : s ∈ nz V := by
  rw [mem_normaliser_iff_conj_eq]
  ext a
  rw [mem_cj_iff]
  constructor
  · intro ha
    simpa [mul_assoc] using V.mul_mem (hO (h.2 _ ha)) ha
  · intro ha
    have h1 := conj_mem_proPResidual (inv_mem h.1) (inv_mem (h.2 a ha))
    simpa [mul_assoc] using V.mul_mem (V.inv_mem (hO (inv_mem h1))) ha
theorem mem_normaliser_levelImage {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {N V' : Subgroup F} {s : F}
    (h1 : s ∈ nz N) (h2 : s ∈ nz V') : s ∈ nz (Im p N V') := by
  rw [mem_normaliser_iff_conj_eq, ← Im_cj_of_mem_nz h1, mem_normaliser_iff_conj_eq.1 h2]

variable (p : ℕ) [Fact p.Prime]
theorem kernelComparison_of_towerComparison (hL : LevelTrees p) (h1 : OneCaseStatement p) (hT : TwistedConjugationAction p) (hI : Id_Cut p) (hC : TowerComparison p) : VertexOverVertexKernelGroups p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' ho hle hn V' hV' hV
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage H.2.1 : IsClosed (π.ker : Set E)).isCompact
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  obtain ⟨c1, c2, -⟩ := (h1 hp Γ E π g n α β x H N' ho).1 V' (Or.inl hV')
  obtain ⟨⟨KK, _, _, ac, hac⟩, k⟩ := hT hp Γ E π g n α β x H N hoN _ hV
  obtain ⟨⟨KK', _, _, ac', hac'⟩, k'⟩ := hT hp Γ E π g n α β x H N' ho _ hV'
  obtain ⟨i, i1, i2⟩ := hC hp Γ E π g n α β x H N N' _ V' ho hle hn hV hV' rfl KK ac KK' ac' hac hac'
  have k1 := (k KK ac hac).1
  have k2 := (k' KK' ac' hac').1
  refine ⟨fun s hs hK => ?_, fun s hs hK => ?_⟩
  · have h2 := mem_normaliser_of_centralisesModProPResidual c2.le hK
    let e : Sv π N (Im p N V') := ⟨s, (coe_NE π).2 hs, (coe_NE π).2 (mem_normaliser_levelImage hs h2)⟩
    let e' : Sv π N' V' := ⟨s, (coe_NE π).2 hK.1, (coe_NE π).2 h2⟩
    refine (k1 s e rfl).1 (RingEquiv.ext fun w => (i : KK →+* KK').injective ?_)
    exact (i1 e e' rfl w).trans (by rw [(k2 s e' rfl).2 hK]; rfl)
  · have h2 := mem_normaliser_of_centralisesModProPResidual (proPResidual_le_stabiliserImage N V') hK
    have h3 : cj s V' ∈ LevelVertices π x N' := by
      have := ((hL hp Γ E π g n α β x H N' ho).2.2.2 s V').1 hV'
      rwa [cE_coe_eq_cj, cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 hs] at this
    obtain ⟨o, h4, h5⟩ := ((hI hp Γ E π g n α β x H N N' ho hle hn).2.2.2.1 V' hV' hV).1 _ h3
      (by rw [Im_cj_of_mem_nz hK.1, mem_normaliser_iff_conj_eq.1 h2])
    have oN := proPResidual_le₂ N h4
    have t1 : o⁻¹ * s ∈ nz V' := by rw [mem_normaliser_iff_conj_eq, cj_mul_left, h5, cj_inv_cj₂]
    have t2 : o⁻¹ * s ∈ nz N := mul_mem (inv_mem (Subgroup.le_normalizer oN)) hK.1
    have t3 : o⁻¹ * s ∈ nz N' := mul_mem (inv_mem (hn oN)) hs
    have t4 : CentralisesModProPResidual p N (Im p N V') (o⁻¹ * s) := ⟨t2, fun d hd => by
      have := mul_mem (mul_mem (inv_mem h4) (hK.2 d hd)) (conj_mem_proPResidual (Subgroup.le_normalizer (stabiliserImage_le N V' hd)) h4)
      simpa [mul_assoc] using this⟩
    let e : Sv π N (Im p N V') := ⟨(o⁻¹ * s : π.ker), (coe_NE π).2 t2, (coe_NE π).2 (mem_normaliser_levelImage t2 t1)⟩
    let e' : Sv π N' V' := ⟨(o⁻¹ * s : π.ker), (coe_NE π).2 t3, (coe_NE π).2 t1⟩
    have hG : ∀ a : (Op p N ⊓ nz V' : Subgroup π.ker), ((a : π.ker) : E) ∈ Sv π N' V' := fun a =>
      ⟨(coe_NE π).2 (hn (proPResidual_le₂ N a.2.1)), (coe_NE π).2 a.2.2⟩
    have : CompactSpace (Op p N ⊓ nz V' : Subgroup π.ker) := isCompact_iff_compactSpace.1
      ((isClosed_proPResidual₂ (N.isClosed_of_isOpen hoN)).inter (NoNodeOpenStabilisers.isClosed_normaliser_of_isClosed₂ c1)).isCompact
    let _ : Algebra KK KK' := (i : KK →+* KK').toAlgebra
    obtain ⟨f, hf⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv (M := KK) (af := rs π ac' (Op p N ⊓ nz V') hG)
      (fun z => (hac'.2.1 z).preimage
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hG))
      (fun z hz => (i2 z).2 fun a γ ha hγ => by
        have := hz ⟨a, ha, (coe_NE π).1 (hγ ▸ γ.2.2)⟩
        rwa [show γ = ⟨a, hγ ▸ γ.2⟩ from Subtype.ext hγ])
      (fun f m => (i2 _).1 ⟨m, rfl⟩ f ⟨_, hG f⟩ f.2.1 rfl)
      (AlgEquiv.ofRingEquiv (f := ac' e') fun w => (i1 e e' rfl w).symm.trans (by rw [(k1 _ e rfl).2 t4]; rfl))
    have h6 : ac' ⟨_, hG f⟩ = ac' e' := RingEquiv.ext hf
    refine ⟨(f : π.ker)⁻¹ * o⁻¹, mul_mem (inv_mem f.2.1) (inv_mem h4),
      (k2 _ ((⟨_, hG f⟩ : Sv π N' V')⁻¹ * e') (by simp [e', mul_assoc])).1 ?_⟩
    rw [map_mul, map_inv, h6, inv_mul_cancel]

end
end AbsoluteGrothendieck.LevelTreeComparison.TowerComparison₂
