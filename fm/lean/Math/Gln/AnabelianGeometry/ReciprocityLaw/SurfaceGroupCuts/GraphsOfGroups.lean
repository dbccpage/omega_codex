import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalData

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups GraphFlag)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll Gens)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Cuts
variable {g n : ℕ} {a b a' b' : Fin g → G} {c c' : Fin n → G}

omit [IsTopologicalGroup G] in
theorem isSurfacePresentation_iff_preAll : IsSurfacePresentation a b c ↔ PreAll a b c := by
  simp only [IsSurfacePresentation, PreAll, funext_iff, Function.comp_apply]
  rfl

theorem isSurfacePresentation_of_generators (h : IsSurfacePresentation a b c) (h' : Gens a' b' c') :
    IsSurfacePresentation a' b' c' := by
  refine ⟨h'.1, fun Q _ _ => ?_⟩
  have ext (f f' : G →* Q) (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f')
      (ha : f ∘ a' = f' ∘ a') (hb : f ∘ b' = f' ∘ b') (hc : f ∘ c' = f' ∘ c') : f = f' := by
    have : ⊤ ≤ f.eqLocus f' := by
      rw [← h'.2]
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
        ⟨(hf.prodMk hf') {q | q.1 ≠ q.2}⟩
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      exacts [congrFun ha i, congrFun hb i, congrFun hc i]
    exact MonoidHom.ext fun x => this (Subgroup.mem_top x)
  let T := {t : (Fin g → Q) × (Fin g → Q) × (Fin n → Q) // surfaceWord t.1 t.2.1 t.2.2 = 1}
  choose f hf ha hb hc using fun t : T => (h.2 Q _ _ _ t.2).exists
  let F (t : T) : T := ⟨(f t ∘ a', f t ∘ b', f t ∘ c'), by
    have := congrArg (f t) h'.1
    rwa [AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension.map_surface_relator₂, map_one] at this⟩
  have hF : Function.Injective F := fun s t e => by
    have := ext _ _ (hf s) (hf t) congr($e.1.1) congr($e.1.2.1) congr($e.1.2.2)
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · rw [← ha, this, ha]
    · rw [← hb, this, hb]
    · rw [← hc, this, hc]
  intro x y z hxyz
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.1 hF ⟨(x, y, z), hxyz⟩
  cases ht
  exact ⟨f t, ⟨hf t, rfl, rfl, rfl⟩, fun f' k => ext _ _ k.1 (hf t) k.2.1 k.2.2.1 k.2.2.2⟩

theorem exists_presentation_of_procyclicClosure_eq [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (h : IsSurfacePresentation a b c) {y : Fin n → G} (hy : procyclicClosure y = procyclicClosure c) :
    ∃ (a' b' : Fin g → G) (c' : Fin n → G), IsSurfacePresentation a' b' c' ∧
      ∀ i, ∃ d, y i = d * c' i * d⁻¹ := by
  obtain ⟨a', b', c', d, hG, hd⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_gens_conj_of_cyc_eq AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.surface_system_cusps_pow_unit_holds
    (AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels.as_gens (isSurfacePresentation_iff_preAll.1 h)) hy
  exact ⟨a', b', c', isSurfacePresentation_of_generators h hG,
    fun i => ⟨(d i)⁻¹, by rw [hd]; group⟩⟩

end Cuts

namespace Cut

@[simps] def ofGraph [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {k n : ℕ} (A : CuspidalGraphOfGroups G k n)
    {x : Fin n → G} (hS : HasHyperbolicVertexGroups A x) (hP : PresAll A) : Cut G where
  Vertex := Fin (A.r + 1)
  Edge := Fin k
  Leg := Fin n
  root := 0
  vertex := A.vx
  group := A.D
  isClosed v := (hS.1 v).1
  loop := A.y
  loop_mem := A.hy
  piece v := by
    obtain ⟨hD, h3, hp, hy⟩ := hS.1 v
    have : CompactSpace (A.D v) := isCompact_iff_compactSpace.1 hD.isCompact
    obtain ⟨a, b, c, h, hd⟩ :=
      Cuts.exists_presentation_of_procyclicClosure_eq (Cuts.isSurfacePresentation_iff_preAll.2 hp) hy
    exact ⟨_, _, a, b, c, A.ev v, h3, h, fun i =>
      (hd i).elim fun d e => ⟨d, d.2, congrArg Subtype.val e⟩⟩
  path := A.t
  glue := hS.2.1
  universal := hP

def conjugateLoops (Γ : Cut G) (d : ∀ f, Γ.group (Γ.vertex f)) : Cut G where
  __ := Γ
  loop f := d f * Γ.loop f * (d f : G)⁻¹
  loop_mem f := (d f * ⟨_, Γ.loop_mem f⟩ * (d f)⁻¹).2
  piece v := by
    obtain ⟨g, n, a, b, c, flag, h3, h, hd⟩ := Γ.piece v
    refine ⟨g, n, a, b, c, flag, h3, h, fun i => ?_⟩
    obtain ⟨t, ht, e⟩ := hd i
    exact ⟨d (flag i) * t, mul_mem ((congrArg Γ.group (flag i).2).le (d _).2) ht, by rw [e]; group⟩
  path e := d (.inl (e, true)) * Γ.path e * (d (.inl (e, false)) : G)⁻¹
  glue e := by
    rw [eq_inv_of_mul_eq_one_right (Γ.glue e)]
    group
  universal Q _ _ φ s hφ hs := by
    refine (existsUnique_congr fun F => ?_).1 (Γ.universal Q φ
      (fun e => (φ _ (d (.inl (e, true))))⁻¹ * s e * φ _ (d (.inl (e, false)))) hφ fun e => ?_)
    · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h =>
        forall_congr' fun e => ?_
      rw [map_mul, map_mul, map_inv, h, h, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq]
      exact Eq.congr_right (by group)
    · have h : s e * φ _ (d (.inl (e, false)) * ⟨_, Γ.loop_mem _⟩ * (d _)⁻¹) * (s e)⁻¹ *
          φ _ (d (.inl (e, true)) * ⟨_, Γ.loop_mem _⟩ * (d _)⁻¹) = 1 := hs e
      rw [← conj_eq_one_iff (a := φ _ (d (.inl (e, true)))), ← h]
      simp only [map_mul, map_inv]
      group

structure Graph (Γ : Cut G) where
  (k n : ℕ)
  shape : AbsoluteGrothendieck.NodalDataConverse.NodalGraphShape k n
  groups : AbsoluteGrothendieck.NodalDataConverse.Grd G shape
  vertex : Fin (shape.r + 1) ≃ Γ.Vertex
  edge : Fin k ≃ Γ.Edge
  leg : Fin n ≃ Γ.Leg
  conjugator : ∀ f, Γ.group (Γ.vertex f)
  vertex_eq : ∀ b, vertex (shape.vx b) = Γ.vertex (b.map (Prod.map edge id) leg)
  group_eq : ∀ v, groups.D v = Γ.group (vertex v)
  loop_eq : ∀ b, groups.y b = (Γ.conjugateLoops conjugator).loop (b.map (Prod.map edge id) leg)
  path_eq : ∀ e, groups.t e = (Γ.conjugateLoops conjugator).path (edge e)
  boundary_eq : ∀ v, AbsoluteGrothendieck.ProfiniteNodalTheorem.yG groups.gr v = groups.z v
  strA : HasHyperbolicVertexGroups groups.gr fun j => groups.y (.inr j)
  presAll : PresAll groups.gr

theorem nonempty_graph (Γ : Cut G) : Nonempty Γ.Graph := by
  classical
  choose g m a b c flag h3 hp t ht hloop using Γ.piece
  let d (f) : Γ.group (Γ.vertex f) := ⟨_, ht _ ((flag _).symm ⟨f, rfl⟩)⟩⁻¹
  let y (f) : G := d f * Γ.loop f * (d f : G)⁻¹
  have hy (v) (f : {f // Γ.vertex f = v}) : y f = c v ((flag v).symm f) := by
    obtain ⟨f, rfl⟩ := f
    have := hloop _ ((flag _).symm ⟨f, rfl⟩)
    rw [Equiv.apply_symm_apply] at this
    simp [y, d, this, mul_assoc]
  obtain ⟨r, ν, hν⟩ : ∃ (r : ℕ) (ν : Fin (r + 1) ≃ Γ.Vertex), ν 0 = Γ.root := by
    obtain ⟨_ | r, ⟨ν⟩⟩ := Finite.exists_equiv_fin Γ.Vertex
    · exact (ν Γ.root).elim0
    · exact ⟨r, ν.symm.setValue 0 Γ.root, Equiv.setValue_eq _ _ _⟩
  obtain ⟨k, ⟨ε⟩⟩ : ∃ k, Nonempty (Fin k ≃ Γ.Edge) := ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨n, ⟨l⟩⟩ : ∃ n, Nonempty (Fin n ≃ Γ.Leg) := ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  let β : GraphFlag k n ≃ _ := (ε.prodCongr (.refl Bool)).sumCongr l
  let S : AbsoluteGrothendieck.NodalDataConverse.NodalGraphShape k n := ⟨r, fun f => ν.symm (Γ.vertex (β f)), fun v => g (ν v), fun v => m (ν v),
    fun v => (flag (ν v)).trans (β.subtypeEquiv fun _ => ν.symm_apply_eq).symm⟩
  let A : AbsoluteGrothendieck.NodalDataConverse.Grd G S := ⟨fun v => Γ.group (ν v), fun f => y (β f),
    fun f => (congrArg Γ.group (ν.apply_symm_apply _)).ge ((Γ.conjugateLoops d).loop_mem _),
    fun e => (Γ.conjugateLoops d).path (ε e), fun v => a (ν v), fun v => b (ν v), fun v => c (ν v)⟩
  have hz (v) : AbsoluteGrothendieck.ProfiniteNodalTheorem.yG A.gr v = A.z v := funext fun j => Subtype.ext <|
    (congrArg y (β.apply_symm_apply (flag (ν v) j))).trans
      ((hy _ _).trans (by rw [Equiv.symm_apply_apply]))
  refine ⟨k, n, S, A, ν, ε, l, d, fun _ => ν.apply_symm_apply _, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, hz, ⟨fun v => ⟨Γ.isClosed _, h3 _, Cuts.isSurfacePresentation_iff_preAll.1 (hp _),
      congrArg _ (hz v)⟩, fun e => (Γ.conjugateLoops d).glue (ε e), fun _ => .refl _⟩, ?_⟩
  intro Q _ _ φ s hφ hs
  obtain ⟨φ, rfl⟩ : ∃ φ' : ∀ v, Γ.group v →* Q, (fun v => φ' (ν v)) = φ :=
    ⟨ν.piCongrLeft _ φ, funext (ν.piCongrLeft_apply_apply (fun v => Γ.group v →* Q) φ)⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Γ.Edge → Q, s' ∘ ε = s := ⟨s ∘ ε.symm, by ext; simp⟩
  have same {v w} (h : v = w) {x hv hw} : φ v ⟨x, hv⟩ = φ w ⟨x, hw⟩ := by subst h; rfl
  have := (Γ.conjugateLoops d).universal Q φ s (ν.surjective.forall.2 hφ)
    (ε.surjective.forall.2 fun e => Eq.trans (congrArg₂ (s (ε e) * · * (s (ε e))⁻¹ * ·)
      (same (ν.apply_symm_apply _).symm) (same (ν.apply_symm_apply _).symm)) (hs e))
  refine (((Equiv.refl (G →* Q)).prodCongr (ν.arrowCongr (.refl Q))).existsUnique_congr
    fun F => ?_).2 this
  refine and_congr Iff.rfl (and_congr ?_ (and_congr (ν.forall_congr fun v => ?_)
    (ε.forall_congr fun e => by rfl)))
  · change F.2 0 = 1 ↔ F.2 (ν.symm Γ.root) = 1
    rw [← hν, ν.symm_apply_apply]
  · change _ ↔ ∀ x : Γ.group (ν v), F.1 x = F.2 (ν.symm (ν v)) * φ _ x * (F.2 (ν.symm (ν v)))⁻¹
    rw [ν.symm_apply_apply]

namespace Graph
variable {Γ : Cut G} (A : Γ.Graph)

def flag : GraphFlag A.k A.n ≃ Γ.Edge × Bool ⊕ Γ.Leg := (A.edge.prodCongr (.refl Bool)).sumCongr A.leg

theorem group_flag (b : GraphFlag A.k A.n) : A.groups.D (A.shape.vx b) = Γ.group (Γ.vertex (A.flag b)) := by
  rw [A.group_eq, A.vertex_eq]
  rfl

theorem loop_flag (b : GraphFlag A.k A.n) :
    A.groups.y b = A.conjugator (A.flag b) * Γ.loop (A.flag b) * (A.conjugator (A.flag b) : G)⁻¹ :=
  A.loop_eq b

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

open AbsoluteGrothendieck.NodalCurveGraphOfGroups AbsoluteGrothendieck.ClosedProfiniteNodalTheorem in
theorem rigid (b : GraphFlag A.k A.n) : IsRigidProfiniteGraph A.groups.gr ∧ ∀ v, 1 ≤ A.shape.nv v := by
  rcases Nat.eq_zero_or_pos A.n with h | h
  · have hk : 0 < A.k := b.elim (·.1.pos) fun j => (j.pos.ne' h).elim
    exact (graphOfProfiniteGroups_rigid_holds 3 (cusp_groups_holds 3) closedProfiniteNodalTheorem_Con graphOfGroups_covering_holds (closedProfiniteNodalTheorem_Cpl 3) (by decide) G _ _ _ _ h hk
      A.strA A.presAll).imp_right (·.2)
  · exact (profinite_graph_rigidity_holds 3 (cusp_groups_holds 3) nodalCurveGraphOfGroups_Con graphOfGroups_covering_holds (nodalCurveGraphOfGroups_Cpl 3) (by decide) G _ _ _ _ h
      A.strA A.presAll).imp_right (·.2)

open AbsoluteGrothendieck.NodalCurveGraphOfGroups in
theorem exists_presentation (hn : 0 < A.n) : ∃ (g : ℕ) (a b : Fin g → G) (c : Fin A.n → G),
    PreAll a b c ∧ A.groups.gr.Cnt g ∧ ∀ j, IsConj (A.groups.y (.inr j)) (c j) := by
  have _ (v) : CompactSpace (A.groups.D v) := isCompact_iff_compactSpace.1 (A.strA.1 v).1.isCompact
  exact nodalCurveGraphOfGroups_Type _ _ A.shape (fun v => A.groups.D v)
    (fun v f => ⟨A.groups.y f, (congrArg A.groups.D f.2).le (A.groups.hy f)⟩) A.groups.α A.groups.β G
    (fun v => (A.groups.D v).subtype) A.groups.t (nodalCurveGraphOfGroups_Con G _ _ _ _ _ hn A.strA A.presAll).1
    (fun v => (congrArg (PreAll _ _) (A.boundary_eq v)).mpr (A.strA.1 v).2.2.1)
    ⟨fun _ => continuous_subtype_val, A.strA.2.1, A.presAll⟩

end Graph
end Cut
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
