import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.ConjugationNaturality

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (IsInducedByConj conjCyc_iff_exists_conj_eq cyc_conj_eq_of_cyc_eq mem_cusp_iff_exists_procyclic_le Cyc_conj_eq_cj hasFiniteNormaliserOrbit_map)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}

theorem exists_continuous_hom_lift_conjNormal {e : E} {L : Lv x N} {L2 : Lv x N2} (hO : IsOpen (N : Set π.ker)) (h : ProfiniteSurfaceGroupLocal.Up p N L.q)
    (h2 : ProfiniteSurfaceGroupLocal.Up p N2 L2.q) (hN : N2 = cE π e N) : ∃ a : L.F1 →* L2.F1, Continuous a ∧
      ∀ (u : N) (u' : N2), (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → L2.q u' = a (L.q u) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hO).isCompact
  let φ : N →* N2 := ((MulAut.conjNormal e : MulAut π.ker).toMonoidHom.comp N.subtype).codRestrict N2
    fun u => hN ▸ (conjNormal_mem_cE_iff π e).2 u.2
  have hφ : Continuous φ := ((continuous_conjNormal_ker₂ π e).comp continuous_subtype_val).subtype_mk _
  obtain ⟨a, ha⟩ := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_lift L.q h.2.1 (L2.q.comp φ) fun u hu => (mem_proPResidual_iff_map_eq_one h2 (φ u)).1 (by
    rw [show Op p N2 = cE π e (Op p N) by rw [hN, cE_Op_comm]]; exact (conjNormal_mem_cE_iff π e).2 ((mem_proPResidual_iff_map_eq_one h u).2 hu))
  refine ⟨a, ?_, fun u u' hu => by rw [ha, show u' = φ u from Subtype.ext hu]; rfl⟩
  rw [(h.1.isClosedMap.isQuotientMap h.1 h.2.1).continuous_iff, show a ∘ L.q = L2.q ∘ φ from funext ha]
  exact h2.1.comp hφ

theorem exists_mulEquiv_lift_conjNormal {e : E} {L : Lv x N} {L2 : Lv x N2} (hO : IsOpen (N : Set π.ker)) (h : ProfiniteSurfaceGroupLocal.Up p N L.q)
    (h2 : ProfiniteSurfaceGroupLocal.Up p N2 L2.q) (hN : N2 = cE π e N) : ∃ κ : L.F1 ≃* L2.F1, IsInducedByConj e L L2 κ := by
  have hN' : N = cE π e⁻¹ N2 := by rw [hN, cE_inv_cE]
  obtain ⟨a, ha, h3⟩ := exists_continuous_hom_lift_conjNormal hO h h2 hN
  obtain ⟨b, -, h4⟩ := exists_continuous_hom_lift_conjNormal (hN ▸ isOpen_cE π e hO) h2 h hN'
  refine ⟨⟨⟨a, b, fun z => ?_, fun z => ?_⟩, a.map_mul⟩, hN, ha, h3⟩
  · obtain ⟨u, rfl⟩ := h.2.1 z
    rw [← h3 u ⟨_, hN ▸ (conjNormal_mem_cE_iff π e).2 u.2⟩ rfl, ← h4 _ u (by simp)]
  · obtain ⟨u, rfl⟩ := h2.2.1 z
    rw [← h4 u ⟨_, hN' ▸ (conjNormal_mem_cE_iff π e⁻¹).2 u.2⟩ rfl, ← h3 _ u (by simp)]

variable {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1]
abbrev onePointLevel (q : N →* F1) : Lv (NodalSurfaceGroup.nl π.ker) N where
  F1 := F1
  q := q
  g1 := 0
  n1 := 0
  α1 := Fin.elim0
  β1 := Fin.elim0
  y := Fin.elim0
  cb := Fin.elim0
  tb := Fin.elim0
  k := 0
  G := { r := 0, D := fun _ => ⊤, vx := fun _ => 0, y := fun _ => 1, hy := fun _ => trivial, t := Fin.elim0,
         gv := fun _ => 0, nv := fun _ => 0, α := fun _ => Fin.elim0, β := fun _ => Fin.elim0, z := fun _ => Fin.elim0,
         ev := fun _ => Equiv.equivOfIsEmpty _ _ }

theorem exists_node_of_conj_level (hO : IsOpen (N : Set π.ker)) (h : HasFiniteProcyclicOrbit π N) {e : E} (hN : N2 = cE π e N) {q : N2 →* F1}
    (hq : ProfiniteSurfaceGroupLocal.Up p N2 q) : ∃ z : F1, MaxCyc z ∧ HasFiniteNormaliserOrbit π q z := by
  obtain ⟨F0, _, _, _, _, _, _, q0, z, h1, h2, h3⟩ := h
  obtain ⟨κ, hκ⟩ := exists_mulEquiv_lift_conjNormal (L := onePointLevel q0) (L2 := onePointLevel q) hO h1 hq hN
  exact ⟨κ z, as_max κ hκ.2.1 h2, hasFiniteNormaliserOrbit_map hκ h3⟩

theorem exists_node_of_hasFiniteProcyclicOrbit (hO : IsOpen (N : Set π.ker)) (h : HasFiniteProcyclicOrbit π N) {q : N →* F1} (hq : ProfiniteSurfaceGroupLocal.Up p N q) :
    ∃ z : F1, MaxCyc z ∧ HasFiniteNormaliserOrbit π q z := exists_node_of_conj_level hO h (cE_one_left π N).symm hq

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [CompactSpace π.ker] in
theorem exists_edge_at_vertex₂ {L : Lv x N} (h : LIs π L) (v : Fin (L.G.r + 1)) :
    ∃ (e : Fin L.k) (s : Bool), L.G.vx (Sum.inl (e, s)) = v := by
  obtain ⟨⟨e, s⟩ | j, hb⟩ := L.G.ev v ⟨0, (h.2.2.2.2.2.2.1.1.1 v).2.1.1⟩
  · exact ⟨e, s, hb⟩
  · exact (j.cast h.2.2.2.2.2.1.1).elim0

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [CompactSpace π.ker] in
theorem nd_of_lIs {L : Lv x N} (h : LIs π L) : HasFiniteProcyclicOrbit π N := by
  obtain ⟨e, -⟩ := exists_edge_at_vertex₂ h 0
  obtain ⟨h3, h4⟩ := h.2.2.2.2.2.2.1.2.1.1 e
  exact ⟨L.F1, _, _, L.i3, L.i4, L.i5, L.i6, L.q, _, h.2.1, h3,
    (h.2.2.2.2.2.2.2.2 _ h3 h4).2 ⟨e, UniformWeights₂.conjCyc_refl₂ _⟩⟩
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
