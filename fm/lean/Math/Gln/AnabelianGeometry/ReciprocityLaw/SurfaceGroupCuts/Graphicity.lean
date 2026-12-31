import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.InvariantCut
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.GraphsOfGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv AbsoluteGrothendieck.NodalCurveGraphOfGroups
  AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up ListsCuspDoubleCosets Img PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)

namespace Graphic
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {n k : ℕ} {x : Fin n → G} {A : CuspidalGraphOfGroups G k n}
  {N : Subgroup G} {φ : G ≃* G}

variable (p N) in
abbrev trace (D : Subgroup G) : Subgroup G := (D ⊓ N) ⊔ Op p N

theorem exists_level (hp : p ≠ 2) (hk : 0 < k) (hS : HasHyperbolicVertexGroups A x) (hP : PresAll A) (hv : ∀ v, 1 ≤ A.nv v)
    (ho : IsOpen (N : Set G)) (hN : N.Normal) :
    ∃ L : LevelTreeComparison.Lv x N, Up p N L.q ∧ ProP p L.F1 ∧ ListsCuspDoubleCosets x N L.cb L.tb ∧ Img x L.q L.cb L.tb L.y ∧
      (MarkSys p L.α1 L.β1 L.y ∨ ClosedGroupLevels.IsClosedProPSurfacePresentation p L.α1 L.β1 L.y) ∧ L.G.Good p L.y L.g1 ∧
      (∀ W, W ∈ L.vt ↔ ∃ v f, W = trace p N (cj f (A.D v))) ∧
      ∀ C, C ∈ L.ed ↔ ∃ e f, C = trace p N (cj f (Cyc (A.c e))) := by
  obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_up p G N ho).1
  obtain ⟨k', n', S, B, pv, fv, pb, fb, hC, hS', hP'⟩ := graphOfGroups_covering_holds G _ n A x N hS hP hv ho hN
  obtain ⟨g, α, β, y, C, d, hF, hM, hA, hD, hy⟩ : ∃ (g : ℕ) (α β : Fin g → F) (y : Fin n' → F)
      (C : NodalDataConverse.Grd F S) (d : MarkedGraphOfGroups.GraphFlag k' n' → N), ProP p F ∧ (MarkSys p α β y ∨ ClosedGroupLevels.IsClosedProPSurfacePresentation p α β y) ∧
      C.gr.Good p y g ∧ (∀ w, C.D w = (B.D w).map q) ∧ ∀ b, C.y b = q (d b * B.y b * (d b)⁻¹) := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · obtain ⟨g, α, β, y, C, d, hF, hM, hA, -, hD, hy, -⟩ :=
        ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Cpl p ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Con hp G N F q k' n' S B _ ho hq h (ClosedProfiniteNodalTheorem.covering_edges_pos hC hk) hS' hP'
      exact ⟨g, α, β, y, C, d, hF, .inr hM, hA, fun w => (hD w).1, fun b => (hy b).2⟩
    · obtain ⟨g, α, β, y, C, d, hF, hM, hA, -, hD, hy, -⟩ :=
        nodalCurveGraphOfGroups_Cpl p nodalCurveGraphOfGroups_Con hp G N F q k' n' S B _ ho hq h hS' hP'
      exact ⟨g, α, β, y, C, d, hF, .inl hM, hA, fun w => (hD w).1, fun b => (hy b).2⟩
  choose s hs using fun j => isConj_iff.1 (hA.2.2.2.2.2.2 j)
  choose t ht using fun j => hq.2.1 (s j)
  obtain ⟨cb, tb, hL, hcusp⟩ := exists_lst_cusp_elements_conj hC hS.2.2 fun j => t j * d (.inr j)
  have hI : Img x q cb tb y := fun j u hu => by
    have : u = t j * (d (.inr j) * B.y (.inr j) * (d (.inr j))⁻¹) * (t j)⁻¹ :=
      Subtype.ext (by rw [hu, hcusp]; simp [mul_assoc])
    rw [this, map_mul, map_mul, map_inv, ← hy, ht]
    exact hs j
  exact ⟨{ F1 := F, q, g1 := g, n1 := n', α1 := α, β1 := β, y, cb, tb, k := k', G := C.gr },
    hq, hF, hL, hI, hM, hA, covering_vertex_edge_images_iff ho hC hq hD hy⟩

theorem level_edge {L : LevelTreeComparison.Lv x N} (hq : Up p N L.q)
    (hL : ∀ C, C ∈ L.ed ↔ ∃ e f, C = trace p N (cj f (Cyc (A.c e)))) {κ : L.F1 ≃* L.F1}
    (hκ : st_K φ L L κ) (h : ∀ i, ∃ j, ConjCyc (A.c j) (φ (A.c i))) (i) :
    ∃ j, ConjCyc (L.G.c j) (κ (L.G.c i)) := by
  obtain ⟨e, f, he⟩ := (hL _).1 ⟨i, 1, rfl⟩
  obtain ⟨l, hl⟩ := h e
  obtain ⟨f', hl⟩ := conjCyc_iff_exists_conj_eq.1 hl
  obtain ⟨j, s, hj⟩ := (hL _).2 ⟨l, φ f * f', rfl⟩
  have : trace p N (cj (φ f * f') (Cyc (A.c l))) =
      (trace p N (cj f (Cyc (A.c e)))).map φ.toMonoidHom := by
    rw [Subgroup.map_sup, Subgroup.map_inf _ _ _ φ.injective, st_map_Op hκ.1, ← hκ.2.1, map_cj_mulEquiv,
      procyclic_map_of_continuous _ hκ.1, cj_mul_left, ← hl]
    rfl
  rw [this, ← he, ← st_K_pre hκ, levelPreimage_inj L hq.2.1, cj_one_left, procyclic_map_of_continuous _ hκ.2.2.1] at hj
  exact ⟨j, conjCyc_iff_exists_conj_eq.2 ⟨s, hj⟩⟩

omit [TotallyDisconnectedSpace G] in
theorem conjCyc_of_symm (hφ : Continuous φ) {a b : G} (h : ConjCyc a (φ.symm b)) : ConjCyc b (φ a) :=
  conjCyc_symm₂ (by simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : G →* G) hφ h)

theorem level_vertex (hp : p ≠ 2) (hk : 0 < k) (hS : HasHyperbolicVertexGroups A x) (hP : PresAll A) (hv : ∀ v, 1 ≤ A.nv v)
    (ho : IsOpen (N : Set G)) (hN : N.Normal) (hφ : Continuous φ) (hφN : N = N.map φ.toMonoidHom)
    {σ : Equiv.Perm (Fin n)} {u : ProfiniteInt₂ˣ} (hu : MkA (x ∘ σ) x φ u)
    (he : ∀ i, ∃ j, ConjCyc (A.c j) (φ (A.c i))) (he' : ∀ i, ∃ j, ConjCyc (A.c j) (φ.symm (A.c i)))
    (v) : ∃ w f, (trace p N (cj 1 (A.D v))).map φ.toMonoidHom = trace p N (cj f (A.D w)) := by
  obtain ⟨L, hq, hF, hL, hI, hM, hA, vertices, edges⟩ := exists_level hp hk hS hP hv ho hN
  obtain ⟨κ, hκ⟩ := st_kap (L := L) (L2 := L) hφ ho ho hq hq hφN
  have image := level_edge hq edges hκ he
  have preimage (i) :=
    (level_edge hq edges (st_K_symm hκ) he' i).imp fun _ => conjCyc_of_symm hκ.2.2.1
  obtain ⟨v', f, hf⟩ := (vertices _).2 ⟨v, 1, rfl⟩
  suffices ∃ w d, (L.G.D v').map κ.toMonoidHom = cj d (L.G.D w) by
    obtain ⟨w, d, hd⟩ := this
    exact (vertices _).1 ⟨w, κ f * d, by rw [hf, ← st_K_pre hκ, map_cj_mulEquiv, hd, cj_mul_left]⟩
  rcases hM with hM | hM
  ·
    let L' : LevelTreeComparison.Lv (x ∘ σ) N := { L with cb := σ.symm ∘ L.cb }
    obtain ⟨s, hs, legs⟩ := st_sig (L := L') (L2 := L) (κ := κ) hp hu ho ho hq.1 hF hF
      (fun b z h => hI b z (by simpa [L'] using h)) hM hL hI hκ
    obtain ⟨b, rfl⟩ := exists_flag_at_vertex₂ hA.1 v'
    obtain ⟨_, d, -, hd, -⟩ := exists_flag_map_vertexGroup_eq_conj (MarkedGraphOfGroups.graphPresentation_holds p) (MarkedGraphOfGroups.graphOfGroupsFunctoriality_holds p) hp κ _
      (.ofBijective s hs.bijective_of_finite) hF hF hM hA hA hκ.2.2.1 legs image preimage b
    exact ⟨_, d, hd⟩
  · exact ClosedProfiniteNodalTheorem.exists_vertexGroup_map_eq_conj_of_edges_conj hp hF hM hM hA hA hκ.2.2.1 image preimage v'

theorem exists_vertex_of_traces (hp : p ≠ 2) (hk : 0 < k) (hS : HasHyperbolicVertexGroups A x) (hP : PresAll A)
    (hv : ∀ v, 1 ≤ A.nv v) {D : Subgroup G}
    (h : ∀ M : OpenNormalSubgroup G, ∃ N ≤ M, ∃ w f,
      (trace p N.toSubgroup (cj 1 D)).map φ.toMonoidHom = trace p N.toSubgroup (cj f (A.D w))) :
    ∃ w f, ∀ d ∈ D, f⁻¹ * φ d * f ∈ A.D w := by
  suffices ∃ w f, ∀ d ∈ φ '' D, f⁻¹ * d * f ∈ A.D w by simpa using this
  refine st_cpt A.D (fun w => (hS.1 w).1) _ fun M => ?_
  obtain ⟨N, hM, w, f, hf⟩ := h M
  have hN := N.isNormal'
  refine ⟨w, f, Set.forall_mem_image.2 fun d hd => st_sup (M := N.toSubgroup) hM ?_⟩
  have normalizes := st_gen hN hN hf hd
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact (ClosedProfiniteNodalTheorem.st_nz ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Con graphOfGroups_covering_holds (ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Cpl p) hp hn hk hS hP hv N.isOpen hN _).1 w
      normalizes
  · exact (st_nz nodalCurveGraphOfGroups_Con graphOfGroups_covering_holds (nodalCurveGraphOfGroups_Cpl p) hp hn hS hP hv N.isOpen hN _).1 w normalizes

theorem exponent_eq {g : ℕ} {a b : Fin g → G} {c : Fin n → G} (hc : PreAll a b c)
    (hx : ∀ j, IsConj (x j) (c j)) (σ : Equiv.Perm (Fin n)) {u : Fin n → ProfiniteInt₂}
    (hu : ∀ j, ∃ f, PwA (x j) (u j) (f⁻¹ * φ (x (σ j)) * f)) (i j : Fin n) : u i = u j := by
  refine profiniteInt_ext_toZMod fun m => ?_
  have conj (χ : G →* Multiplicative (ZMod m)) (s) : χ (x s) = χ (c s) :=
    isConj_iff_eq.1 (χ.map_isConj (hx s))
  have relation (χ : G →* Multiplicative (ZMod m)) : ∑ s, (χ (x s)).toAdd = 0 := by
    simpa [ProPTreeDecomposition.DoubleActionExtension.map_surface_relator₂, ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum, conj] using congr((χ $(hc.1)).toAdd)
  let w : Fin n → ZMod m := Pi.single i 1 - Pi.single j 1
  obtain ⟨χ, ⟨hχ, -, -, hw⟩, -⟩ := hc.2 (Multiplicative (ZMod m)) 1 1 (fun s => .ofAdd (w s))
    (Multiplicative.toAdd.injective (by simp [ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum, w]))
  have value (s) : (χ (φ (x (σ s)))).toAdd = profiniteIntToZMod m (u s) * w s := by
    obtain ⟨f, hf⟩ := hu s
    simpa [conj, hw, ex_cast] using
      congrArg Multiplicative.toAdd (map_profinitePow_eq_pow_residue χ hχ hf m (Multiplicative.toAdd.injective (by simp)))
  simpa [value, w, mul_sub, Pi.single_apply, sub_eq_zero] using
    (Equiv.sum_comp σ _).trans (relation (χ.comp φ.toMonoidHom))

variable {Γ : Cut G} (B : Γ.Graph)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem conjCyc_flag (b) : ConjCyc (Γ.loop (B.flag b)) (B.groups.y b) :=
  ⟨_, congrArg _ (B.loop_flag b)⟩

omit [TotallyDisconnectedSpace G] in
theorem conjCyc_of_loops (hφ : Continuous φ) (b b')
    (h : ConjCyc (Γ.loop (B.flag b')) (φ (Γ.loop (B.flag b)))) :
    ConjCyc (B.groups.y b') (φ (B.groups.y b)) :=
  conjCyc_trans (conjCyc_trans (conjCyc_symm₂ (conjCyc_flag B b')) h)
    (ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : G →* G) hφ (conjCyc_flag B b))

theorem exists_exponent (hΓ : Γ.IsRigid)
    (h : ∀ j, ∃ i, ConjCyc (B.groups.y (.inr j)) (φ (B.groups.y (.inr i)))) :
    ∃ (σ : Equiv.Perm (Fin B.n)) (u : ProfiniteInt₂ˣ),
      MkA ((fun j => B.groups.y (.inr j)) ∘ σ) (fun j => B.groups.y (.inr j)) φ u := by
  rcases Nat.eq_zero_or_pos B.n with hn | hn
  · exact ⟨1, 1, fun j => (j.pos.ne' hn).elim⟩
  choose σ h using h
  have injective : Function.Injective σ := fun i j e => by
    have loop (s) := conjCyc_trans (conjCyc_flag B (.inr s)) (h s)
    obtain ⟨d, hd⟩ := conjCyc_trans (loop j) (conjCyc_symm₂ (e ▸ loop i))
    obtain ⟨y, hy, h1, -⟩ := hΓ.exists_proP (B.flag (.inr i)) 2 Nat.prime_two
    exact B.leg.injective (Sum.inr.inj (hΓ.malnormal _ _ d y hy h1 (hd.le hy)).1)
  have power (j) : ∃ (u : ProfiniteInt₂ˣ) (f : G),
      PwA (B.groups.y (.inr j)) u (f⁻¹ * φ (B.groups.y (.inr (σ j))) * f) := by
    obtain ⟨f, hf⟩ := h j
    obtain ⟨u, hu⟩ := ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_unit_pow_of_procyclic_eq hf
    exact ⟨u, f, by simpa [mul_assoc] using profinitePow_conj f⁻¹ hu⟩
  choose u hu using power
  obtain ⟨g, a, b, c, hc, -, hx⟩ := B.exists_presentation hn
  let τ := Equiv.ofBijective σ injective.bijective_of_finite
  exact ⟨τ, u ⟨0, hn⟩, fun j => exponent_eq hc hx τ hu j ⟨0, hn⟩ ▸ hu j⟩

theorem isKeptBy (hφ : Continuous φ) (h : ∀ b, ∃ b', MarkedGraphOfGroups.flagsCorrespond B.groups.gr B.groups.gr φ b b') :
    Γ.IsKeptBy φ := by
  refine B.flag.surjective.forall.2 fun b => ?_
  obtain ⟨b', f, hD, hC⟩ := h b
  simp only [MarkedGraphOfGroups.mapsOntoConjugate, B.group_flag, B.loop_flag] at hD hC
  generalize B.conjugator (B.flag b) = s, B.conjugator (B.flag b') = t at hC
  refine ⟨B.flag b', (t : G)⁻¹ * f⁻¹ * φ s, fun z => ⟨?_, ?_⟩⟩
  · rw [← mul_mem_cancel_left s.2, ← mul_mem_cancel_right (inv_mem s.2), hD,
      ← mul_mem_cancel_left (inv_mem t.2), ← mul_mem_cancel_right t.2]
    simp [mul_assoc]
  · let ψ := MulAut.conj ((t : G)⁻¹ * f⁻¹ * φ s) * φ
    have hψ : Continuous ψ := (IsTopologicalGroup.continuous_conj _).comp hφ
    have : Cyc (ψ (Γ.loop (B.flag b))) = Cyc (Γ.loop (B.flag b')) := by
      simpa [ψ, mul_assoc] using cyc_conj_eq_of_cyc_eq (t : G)⁻¹ hC
    exact (map_mem_procyclicClosure_iff ψ.toMonoidHom (hψ.isClosedEmbedding ψ.injective).isInducing).symm.trans
      (SetLike.ext_iff.1 this _)

end Graphic

open Graphic in
theorem graphicity : MochizukiGraphicityCriterion := by
  intro G E _ _ _ _ _ _ _ Γ κ ⟨e₀⟩ hΓ hκ basis hedge hleg
  obtain ⟨B⟩ := Γ.nonempty_graph
  have hk := (B.edge.symm e₀).pos
  obtain ⟨hR, hv⟩ := B.rigid (.inl (⟨0, hk⟩, false))
  have inverse (e) : κ e⁻¹ = (κ e).symm := map_inv κ e
  have edge (e i s) : ∃ j, ConjCyc (B.groups.gr.c j) (κ e (B.groups.y (.inl (i, s)))) := by
    obtain ⟨j, h⟩ := B.edge.surjective.exists.1 (hedge e (B.edge i))
    have side := st_cc_edge B.strA
    refine ⟨j, conjCyc_trans (side j false) <|
      conjCyc_trans (conjCyc_of_loops B (hκ e) (.inl (i, false)) (.inl (j, false)) h) ?_⟩
    exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ e : G →* G) (hκ e)
      (conjCyc_trans (conjCyc_symm₂ (side i false)) (side i s))
  have leg (e i) : ∃ j, ConjCyc (B.groups.y (.inr j)) (κ e (B.groups.y (.inr i))) :=
    (B.leg.surjective.exists.1 (hleg e (B.leg i))).imp fun j =>
      conjCyc_of_loops B (hκ e) (.inr i) (.inr j)
  have vertex (e v) : ∃ w f, ∀ d ∈ B.groups.D v, f⁻¹ * κ e d * f ∈ B.groups.D w := by
    obtain ⟨σ, u, hu⟩ := exists_exponent B hΓ fun j =>
      (inverse e ▸ leg e⁻¹ j).imp fun _ => conjCyc_of_symm (hκ e)
    refine exists_vertex_of_traces (p := 3) (by decide) hk B.strA B.presAll hv fun M => ?_
    obtain ⟨N, hM, hN⟩ := basis M
    have kept : N.toSubgroup = N.toSubgroup.map (κ e).toMonoidHom :=
      le_antisymm (fun y hy => ⟨_, hN e⁻¹ y hy, by simp⟩) (Subgroup.map_le_iff_le_comap.2 (hN e))
    exact ⟨N, hM, level_vertex (by decide) hk B.strA B.presAll hv N.isOpen N.isNormal' (hκ e) kept hu
      (edge e · true) (inverse e ▸ edge e⁻¹ · true) v⟩
  refine fun e => isKeptBy B (hκ e) fun b => ?_
  obtain ⟨w, f, hf⟩ := st_V_ex (G := B.groups.gr) (G' := B.groups.gr) hR.1 (vertex e)
    (inverse e ▸ vertex e⁻¹) (B.shape.vx b)
  rcases b with ⟨i, s⟩ | i
  · obtain ⟨j, hj⟩ := edge e i s
    obtain ⟨_, h⟩ := st_R_edge (G := B.groups.gr) B.strA hR hf hj
    exact ⟨_, h⟩
  · obtain ⟨j, hj⟩ := leg e i
    exact ⟨_, st_R_leg (G := B.groups.gr) B.strA hR hf hj⟩

theorem keptCut (rigidity : Rigidity) (contraction : Contraction) : KeptCut :=
  keptCut_of rigidity contraction graphicity

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
