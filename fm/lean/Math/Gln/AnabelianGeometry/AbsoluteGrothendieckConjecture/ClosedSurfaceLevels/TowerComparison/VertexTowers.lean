import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.TowerComparison.VertexTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.LocalFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.TowerComparison.Core
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.LevelVertices

namespace AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃
end AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃

namespace AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Tw AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def VerticesHaveMarkedTowers : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∀ V ∈ LevelVertices₂ π x N, HasMarkedTowerAction₂ x N V

theorem towerComparison_of_vertex_towers (hT : towerTransportTwoGroups p) (hPk : VerticesHaveMarkedTowers p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hK : LevelKernelGroupsStatement p) (hD : InvertedEdgeVanishes p)
    (hF : Fld_Cut p) (hE : Eq_Cut p) (hI : Id_Cut p) : TowerComparison p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N N' V V' _ _ ho hle hn hV hV' hIm KK _ _ ac KK' _ _ ac' hac hac'
  have : CompactSpace π.ker := id_ker hA.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have c := levelPairProperties_of_isOpen hL h1 hD hp hA ho hle hn
  obtain ⟨L, hLi⟩ := (hL hp Γ E π g n α β x hA N hoN).2.1
  have hU := hLi.2.1
  have o1 := (h1 hp Γ E π g n α β x hA N hoN).1
  obtain ⟨D, _, _, _, _, _, _, q, g1, n1, y, Y, EU, K1, _, _, af1, B, Φ, H, -, -, hS, -⟩ :=
    hPk hp Γ E π g n α β x hA N hoN V hV
  obtain ⟨D', _, _, _, _, _, _, q', g2, n2, y', Y', EU', K2, _, _, af2, B', Φ', H', -, -, hS', -⟩ :=
    hPk hp Γ E π g n α β x hA N' ho V' hV'
  obtain ⟨h, γ, m, ρ, al, z, X, a, f1, -, f3, f4, f5, f6, -, -, f9⟩ :=
    hF hp Γ E π g n α β x hA N N' ho hle hn V' hV' KK' ac' hac' L.F1 L.q hU
  obtain ⟨e1, -, e3, -⟩ := hE hp Γ E π g n α β x hA N N' ho hle hn
  obtain ⟨-, i2, -, i4, -⟩ := hI hp Γ E π g n α β x hA N N' ho hle hn
  obtain ⟨-, k2, k3, -⟩ := (hK hp Γ E π g n α β x hA N' ho).2 V' hV'
  have hKO : CentraliserModProPResidual₂ p N' V' ⊓ N ≤ Op p N := fun s hs => by
    obtain ⟨m, a, b⟩ := k3 s ((k2 s).1 hs.1)
    exact id_cop a hs.2 (id_Op_mono hle b)
  have u : ∀ Y ∈ LevelFlags₂ π x N', Y ≤ V' → Im p N Y ≠ Op p N → ∃! i : Fin al, ∃ s ∈ N ⊓ nz V', Y = cj s (X (a i)) := by
    intro Y hY hle hi
    obtain ⟨j, ⟨s, hs, rfl⟩, hj⟩ := f1.2 Y hY hle
    obtain ⟨i, rfl⟩ := (f4 j).1 fun h2 => hi ((Im_cj_eq_Op_iff (Subgroup.le_normalizer hs.1) _).2 h2)
    exact ⟨i, ⟨s, hs, rfl⟩, fun i' h' => f3 (hj _ h')⟩
  have h1al : 1 ≤ al := by
    obtain ⟨-, Y, a, b, d⟩ : HasNontrivialFlagStabiliser π x N N' V' :=
      by_contra fun h => (o1 V (Or.inl hV)).2.1.ne' (hIm.symm.trans (e1 V' hV' h))
    obtain ⟨i, -⟩ := u Y a b d
    exact i.pos
  obtain ⟨g1', -, g3⟩ := f9 h1al
  have eq := e3 V' _ γ m ρ al z X a hV' f1 f3 f4 h1al f5 f6 g1'
  obtain ⟨w, w1, -, -, LL, _, _, i, af, hGT, b1, b2⟩ := g3 eq _ rfl
  have al1 : ∀ i : Fin al, Im p N (X (a i)) ≠ Op p N := fun i => (f4 _).2 ⟨i, rfl⟩
  have hw : ∀ i : Fin al, Im p N (X (a i)) = Cyc (z (a i) : π.ker) ⊔ Op p N := fun i => by
    obtain ⟨b1, b2, b3⟩ := f1.1 (a i)
    have hd := c.dead _ b1 V' hV' b2 (al1 i)
    have : N ⊓ nz (X (a i)) = N ⊓ nz V' ⊓ nz (X (a i)) :=
      le_antisymm (le_inf (le_inf inf_le_left hd) inf_le_right) (inf_le_inf_right _ inf_le_left)
    rw [Im, this, b3, sup_assoc, sup_eq_right.2 hKO]
  have hcl : IsClosed ((((N ⊓ nz V').subgroupOf N).map L.q : Subgroup L.F1) : Set L.F1) := by
    have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hoN).isCompact
    rw [Subgroup.coe_map]
    exact ((((N.isClosed_of_isOpen hoN).inter (id_nz_closed H'.cl)).preimage
      continuous_subtype_val).isCompact.image hU.1).isClosed
  have := isCompact_iff_compactSpace.1 hcl.isCompact
  have := H.cpt
  have hpre : L.pre (((N ⊓ nz V').subgroupOf N).map L.q) = V := (id_pre_map L hU inf_le_left).trans hIm
  have sV : N ⊓ nz V' ≤ V := hIm ▸ le_sup_left
  let q0 : V →* ((N ⊓ nz V').subgroupOf N).map L.q := (L.q.comp (Subgroup.inclusion H.marked_vertex_le_level)).codRestrict _ fun u =>
    (mem_pre' L ⟨u, H.marked_vertex_le_level u.2⟩).1 (hpre.symm ▸ u.2)
  have qc : Continuous q0 := (hU.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have qs : Function.Surjective q0 := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, sV ht⟩, rfl⟩
  have qk : q0.ker = (Op p N).subgroupOf V := Subgroup.ext fun t =>
    Subtype.ext_iff.trans (mem_proPResidual_iff_map_eq_one hU ⟨t, H.marked_vertex_le_level t.2⟩).symm
  have hG : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) (af.comp q0) ((Op p N).subgroupOf V) (fun j : Fin al => ⟨z (a j), sV (z (a j)).2⟩) γ := by
    rw [← qk, tw_GT_iff qc qs]
    convert hGT using 2
    exact Subtype.ext (w1 _ _ rfl).symm
  have hY : ∀ j : Fin al, Im p N (X (a j)) ∈ LevelFlags₂ π x N ∧ Im p N (X (a j)) ≤ V ∧
      Im p N (X (a j)) = Cyc (z (a j) : π.ker) ⊔ Op p N := fun j =>
    ⟨(i2 _ (f1.1 (a j)).1).resolve_right (al1 j),
      (c.id_Im_le (f1.1 (a j)).1 hV' (f1.1 (a j)).2.1 (al1 j)).trans hIm.le, hw j⟩
  have hW : ∀ W ∈ LevelFlags₂ π x N, W ≤ V → ∃! j : Fin al, ∃ b ∈ V, W = cj b (Im p N (X (a j))) := by
    intro W hW hWV
    obtain ⟨X', x1, x2, x3, x4⟩ := (i4 V' hV' (by rw [hIm]; exact hV)).2 W hW (hWV.trans hIm.ge)
    obtain ⟨j, ⟨s, hs, e⟩, hj⟩ := u X' x1 x2 (by rw [x3]; exact (o1 W (Or.inr hW)).2.1.ne')
    refine ⟨j, ⟨s, sV hs, by rw [← x3, e, stabiliserImage_conj hs.1]⟩, ?_⟩
    rintro j' ⟨b, hb, e'⟩
    obtain ⟨o, h2, t, ht, rfl⟩ := id_mem_Im.1 (hIm.ge hb)
    rw [cj_mul_left, ← stabiliserImage_conj ht.1, cj_eq_self_of_mem (proPResidual_le_stabiliserImage N _ h2)] at e'
    obtain ⟨o2, h3, e2⟩ := x4 _ (c.conj_mem_levelFlags_of_pair ht.1 (f1.1 (a j')).1)
      (by rw [← mem_normaliser_iff_conj_eq.1 ht.2]; exact cj_le_cj_iff.2 (f1.1 _).2.1) e'.symm
    exact hj j' ⟨o2⁻¹ * t, mul_mem (inv_mem ⟨proPResidual_le₂ N h3.1, h3.2⟩) ht, by rw [cj_mul_left, e2, cj_inv_cj₂]⟩
  have hR : HasCharacterRank p (Op p N) V (2 * γ + al - 1) := by rw [← eq, ← hIm]; exact f6
  obtain ⟨bf, r1, r2⟩ := tw_push H (Y := fun j : Fin al => Im p N (X (a j)))
    (z := fun j : Fin al => ⟨z (a j), sV (z (a j)).2⟩) hY hW hG hR
  exact tower_comparison_core hT hp H (Subgroup.isOpen_mono (Subgroup.map_mono inf_le_right) hS.op) H'.isClosed_vertex_stabiliser
    (Subgroup.isOpen_mono (Subgroup.map_mono inf_le_right) hS'.op) hn hIm hac hac'.1 hac'.2.1 i r2 b1
    fun t γ' ht l => by rw [r1]; exact b2 ⟨t, H.marked_vertex_le_level t.2⟩ (q0 t) γ' rfl ht l

end
end AbsoluteGrothendieck.ClosedGroupLevels.TowerComparison₃
