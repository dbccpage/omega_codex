import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.MatchingSystems

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem treeMatching_of_lifting_of_rootedTree (hL : Lift_Cut) (hT : Tree_Cut p) : Match_Cut p := by
  intro F _ _ _ _ _ _ k n S x D y hy t j0 hv he hj hC
  choose α β z hg hz using fun v : Fin (S.r + 1) => (hv v).2.2
  have hd : ∀ b : GraphFlag k n, ∃ d ∈ D (S.vx b), Cyc (zb (S.gr D y hy t α β z) b) = Cyc (d * y b * d⁻¹) := by
    intro b
    obtain ⟨d, h⟩ := hz (S.vx b) ((S.ev (S.vx b)).symm ⟨b, rfl⟩)
    have h1 := procyclic_map_eq_of_eq (D (S.vx b)).subtype continuous_subtype_val h
    refine ⟨d, d.2, h1.trans ?_⟩
    have h2 : ((S.yv D y hy (S.vx b) ((S.ev (S.vx b)).symm ⟨b, rfl⟩) : D (S.vx b)) : F) = y b := by
      show y (S.ev (S.vx b) ((S.ev (S.vx b)).symm ⟨b, rfl⟩)).1 = y b
      rw [Equiv.apply_symm_apply]
    rw [map_mul, map_mul, map_inv, Subgroup.coe_subtype, h2]
  choose d hd1 hd2 using hd
  choose f hf using hj
  obtain ⟨t', ht'⟩ : ∃ t' : Fin k → F, ∀ e : Fin k,
      t' e = d (Sum.inl (e, true)) * t e * (d (Sum.inl (e, false)))⁻¹ := ⟨_, fun _ => rfl⟩
  have hC' : IsTreeConnected p S.vx D t' := by
    intro b h1 h2 h3
    refine hC b h1 h2 fun e g => ?_
    have h4 := h3 e (g * (d (Sum.inl (e, true)))⁻¹)
    rw [ht', h2 _ _ _ (inv_mem (hd1 (Sum.inl (e, true)))),
      show g * (d (Sum.inl (e, true)))⁻¹ * (d (Sum.inl (e, true)) * t e * (d (Sum.inl (e, false)))⁻¹) =
        g * t e * (d (Sum.inl (e, false)))⁻¹ by group, h2 _ _ _ (inv_mem (hd1 (Sum.inl (e, false))))] at h4
    exact h4
  obtain ⟨b0, ht, hR⟩ := hT F k n (S.gr D y hy t' α β z) j0 hC'
  have hd3 : ∀ b : GraphFlag k n, Cyc (zb (S.gr D y hy t' α β z) b) = Cyc (d b * y b * (d b)⁻¹) := hd2
  have hE : ∀ e : Fin k, Cyc (zb (S.gr D y hy t' α β z) (Sum.inl (e, true))) =
      Cyc (t' e * zb (S.gr D y hy t' α β z) (Sum.inl (e, false)) * (t' e)⁻¹) := by
    intro e
    rw [procyclic_conj_eq_of_eq (t' e) (hd3 (Sum.inl (e, false))), hd3, procyclic_conj_eq_of_eq _ ((procyclic_conj_onto_iff _ _ _).1 (he e)), ht']
    congr 1
    group
  have hJ : ∀ j : Fin n, Cyc (zb (S.gr D y hy t' α β z) (Sum.inr j)) =
      Cyc (d (Sum.inr j) * f j * x j * (d (Sum.inr j) * f j)⁻¹) := by
    intro j
    rw [hd3, procyclic_conj_eq_of_eq _ ((procyclic_conj_onto_iff _ _ _).1 (hf j))]
    congr 1
    group
  obtain ⟨u, u1, u2, u3⟩ := exists_system_matching_along_tree (G := S.gr D y hy t' α β z) hL (fun v => (hv v).1) hE hR (hJ j0).symm
  have u4 := good_cyc u1
  refine ⟨u, mem_vertexGroup_of_isUnitPowerOfCuspsAt u1, t', α, β, z, b0, ht, ⟨fun v => ⟨(hv v).1, (hv v).2.1, hg v, ?_⟩, fun e => ?_,
    fun j => ⟨_, (u4 _).trans (hJ j)⟩⟩, hC', hR, u3, ?_, fun b => ⟨d b, hd1 b, (procyclic_conj_onto_iff _ _ _).2 ((u4 b).trans (hd3 b))⟩⟩
  · obtain ⟨Y, y1, y2⟩ := u1 v
    have : (yG (S.gr D u (mem_vertexGroup_of_isUnitPowerOfCuspsAt u1) t' α β z) v : Fin (S.nv v) → D v) = Y :=
      funext fun j => Subtype.ext (y2 j).symm
    exact (congrArg Cyc this).trans y1
  · exact ((procyclic_conj_eq_of_eq (t' e) (u4 _)).trans (hE e).symm).trans (u4 _).symm
  · rw [u2]
    exact (isConj_iff.2 ⟨_, rfl⟩).symm

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
