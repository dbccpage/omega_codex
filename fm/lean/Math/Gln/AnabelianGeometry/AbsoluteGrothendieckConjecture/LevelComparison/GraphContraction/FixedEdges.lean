import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.TwoFixedVertices

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k : ℕ} {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}

theorem isClosed_preimage_of_isLocallyConstant {X Y : Type} [TopologicalSpace X] {f : X → Y} (h : IsLocallyConstant f) (s : Set Y) :
    IsClosed (f ⁻¹' s) := ⟨h sᶜ⟩

theorem exists_fixed_edge_jump (hP : ProP p F) (hT : isProfiniteTreeModP p c V o t) (Γ : Subgroup F) (v v' : V)
    (hfix : ∀ g ∈ Γ, g • v = v ∧ g • v' = v') (A : locallyConstantModP p V) (hA : ∀ g ∈ Γ, ∀ x, A (g • x) = A x)
    (hne : A v ≠ A v') : ∃ e, A (t e) ≠ A (o e) ∧ ∀ g ∈ Γ, g • e = e := by
  have := tr_E_orb c
  have := bi_cs c
  have := bi_t2E c
  have := bi_cpE c
  let φ := edgeJumps p hT.1 hT.2.1 A
  let K : Subgroup F → Set (procyclicCosetSpace c) := fun W => φ ⁻¹' {0}ᶜ ∩ ⋂ g : Γ, {x | ∃ w ∈ W, w • id x = (g : F) • x}
  obtain ⟨e, he⟩ := tr_lim K (fun W _ hWo => (isClosed_preimage_of_isLocallyConstant φ.isLocallyConstant _).inter (isClosed_iInter fun g =>
      tr_closed W (Subgroup.isClosed_of_isOpen W hWo) id _ continuous_id (continuous_const_smul _)))
    (fun W _ hWo => by
      obtain ⟨e, he, hek⟩ := tr_fp p hP W hWo Γ (tr_ev p hT v v')
        (fun g hg f => tr_ev_inv p hT v v' g (hfix g hg).1 (hfix g hg).2 f) φ
        (fun g hg e => by simp only [φ, edgeJumps_apply, hT.2.2.2.1 g e, hT.2.2.1 g e, hA g hg])
        (by rw [tr_ev_spec p hT v v' φ A (fun e => rfl)]; exact sub_ne_zero.2 hne)
      exact ⟨e, he, Set.mem_iInter.2 fun g => hek g g.2⟩)
    (fun W W' h e he => ⟨he.1, Set.mem_iInter.2 fun g => by
      obtain ⟨w, hw, e1⟩ := Set.mem_iInter.1 he.2 g
      exact ⟨w, h hw, e1⟩⟩)
  refine ⟨e, sub_ne_zero.1 (he ⊤ inferInstance (by rw [Subgroup.coe_top]; exact isOpen_univ)).1, fun g hg =>
    tr_sep e (g • e) fun W hW hWo => Set.mem_iInter.1 (he W hW hWo).2 ⟨g, hg⟩⟩

def treeEdgeEnd (o t : procyclicCosetSpace c → V) (x : Bool × procyclicCosetSpace c) : V := cond x.1 (t x.2) (o x.2)

theorem exists_open_fixed_edges_close_of_ends_close (hT : isProfiniteTreeModP p c V o t) (d : F)
    (h1 : ∀ x y : Bool × procyclicCosetSpace c, d • x.2 = x.2 → d • y.2 = y.2 → treeEdgeEnd o t x = treeEdgeEnd o t y → x.2 = y.2)
    (W0 : Subgroup F) [W0.Normal] (h0 : IsOpen (W0 : Set F)) : ∃ W : Subgroup F, W.Normal ∧ IsOpen (W : Set F) ∧
      ∀ x y : Bool × procyclicCosetSpace c, d • x.2 = x.2 → d • y.2 = y.2 → tr_q W (treeEdgeEnd o t x) = tr_q W (treeEdgeEnd o t y) →
        tr_q W0 x.2 = tr_q W0 y.2 := by
  have := finite_vertex_orbits_of_tree p c o t hT
  have := tr_E_orb c
  have := bi_cs c
  have := bi_t2E c
  have := bi_cpE c
  by_contra hno
  push Not at hno
  have hen : Continuous (treeEdgeEnd o t) := continuous_prod_of_discrete_left.2 fun b => by
    cases b
    · exact hT.1
    · exact hT.2.1
  let K : Subgroup F → Set ((Bool × procyclicCosetSpace c) × (Bool × procyclicCosetSpace c)) := fun W => {z | d • z.1.2 = z.1.2} ∩
    ({z | d • z.2.2 = z.2.2} ∩ ((fun z => (tr_q W (treeEdgeEnd o t z.1), tr_q W (treeEdgeEnd o t z.2))) ⁻¹' {a | a.1 = a.2} ∩
      (fun z => (tr_q W0 z.1.2, tr_q W0 z.2.2)) ⁻¹' {a | a.1 ≠ a.2}))
  obtain ⟨z, hz⟩ := tr_lim K (fun W _ hWo => (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_preimage_of_isLocallyConstant
        (((tr_q_lc W hWo).comp_continuous (hen.comp continuous_fst)).prodMk
          ((tr_q_lc W hWo).comp_continuous (hen.comp continuous_snd))) _).inter (isClosed_preimage_of_isLocallyConstant
        (((tr_q_lc W0 h0).comp_continuous (continuous_snd.comp continuous_fst)).prodMk
          ((tr_q_lc W0 h0).comp_continuous (continuous_snd.comp continuous_snd))) _))))
    (fun W hW hWo => by
      obtain ⟨x, y, a1, a2, a3, a4⟩ := hno W hW hWo
      exact ⟨(x, y), a1, a2, a3, a4⟩)
    (fun W W' h z hz => ⟨hz.1, hz.2.1, by
      obtain ⟨w, hw, e1⟩ := (tr_q_eq W _ _).1 hz.2.2.1
      exact (tr_q_eq W' _ _).2 ⟨w, h hw, e1⟩, hz.2.2.2⟩)
  have ht := hz ⊤ inferInstance (by rw [Subgroup.coe_top]; exact isOpen_univ)
  have h2 := h1 z.1 z.2 ht.1 ht.2.1 (tr_sep (F := F) _ _ fun W hW hWo => (tr_q_eq W _ _).1 (hz W hW hWo).2.2.1)
  exact ht.2.2.2 (congrArg (tr_q W0) h2)

theorem fixed_edge_unique (hP : ProP p F) (hT : isProfiniteTreeModP p c V o t) (d : F)
    (h1 : ∀ x y : Bool × procyclicCosetSpace c, d • x.2 = x.2 → d • y.2 = y.2 → treeEdgeEnd o t x = treeEdgeEnd o t y → x.2 = y.2)
    (z z' : procyclicCosetSpace c) (hz : d • z = z) (hz' : d • z' = z') : z = z' := by
  classical
  have := finite_vertex_orbits_of_tree p c o t hT
  have := bi_cs c
  have := bi_t2E c
  by_contra hne
  obtain ⟨W0, _, h0, hW0⟩ := tr_sep_ne (F := F) z z' hne
  obtain ⟨W, _, hWo, hW⟩ := exists_open_fixed_edges_close_of_ends_close p hT d h1 W0 h0
  have hfx : ∀ x : Bool × procyclicCosetSpace c, d • x.2 = x.2 → ∀ g ∈ Subgroup.zpowers d, g • treeEdgeEnd o t x = treeEdgeEnd o t x := by
    rintro ⟨b, e⟩ he g hg
    have h3 : g • e = e := (Subgroup.zpowers_le (H := stabilizer F e)).2 he hg
    cases b
    · exact (hT.2.2.1 g e).symm.trans (congrArg o h3)
    · exact (hT.2.2.2.1 g e).symm.trans (congrArg t h3)
  let S : tr_Q V W → Prop := fun q => ∃ x : Bool × procyclicCosetSpace c, d • x.2 = x.2 ∧ tr_q W0 x.2 = tr_q W0 z ∧
    tr_q W (treeEdgeEnd o t x) = q
  let A : locallyConstantModP p V := ⟨fun v => if S (tr_q W v) then 1 else 0,
    (tr_q_lc W hWo).comp fun q => if S q then (1 : ZMod p) else 0⟩
  have hS : ∀ x : Bool × procyclicCosetSpace c, d • x.2 = x.2 → (S (tr_q W (treeEdgeEnd o t x)) ↔ tr_q W0 x.2 = tr_q W0 z) :=
    fun x hx => ⟨fun ⟨y, a1, a2, a3⟩ => (hW y x a1 hx a3).symm.trans a2, fun h => ⟨x, hx, h, rfl⟩⟩
  have hSg : ∀ g ∈ Subgroup.zpowers d, ∀ v : V, S (tr_q W v) → S (tr_q W (g • v)) := by
    rintro g hg v ⟨x, a1, a2, a3⟩
    exact ⟨x, a1, a2, by rw [← tr_q_smul, ← a3, tr_q_smul, hfx x a1 g hg]⟩
  obtain ⟨e, he, hfe⟩ := exists_fixed_edge_jump p hP hT (Subgroup.zpowers d) (treeEdgeEnd o t (true, z)) (treeEdgeEnd o t (true, z'))
    (fun g hg => ⟨hfx _ hz g hg, hfx _ hz' g hg⟩) A (fun g hg v => if_congr ⟨fun h => by
      have h4 := hSg g⁻¹ (inv_mem hg) _ h
      rwa [inv_smul_smul] at h4, hSg g hg v⟩ rfl rfl) (by
      show (if S _ then (1 : ZMod p) else 0) ≠ if S _ then 1 else 0
      rw [if_pos ((hS (true, z) hz).2 rfl), if_neg fun h => by
        obtain ⟨w, hw, e1⟩ := (tr_q_eq W0 _ _).1 ((hS (true, z') hz').1 h)
        exact hW0 w hw e1]
      exact one_ne_zero)
  have h5 := hfe d (Subgroup.mem_zpowers d)
  exact he (if_congr ((hS (true, e) h5).trans (hS (false, e) h5).symm) rfl rfl)

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd
