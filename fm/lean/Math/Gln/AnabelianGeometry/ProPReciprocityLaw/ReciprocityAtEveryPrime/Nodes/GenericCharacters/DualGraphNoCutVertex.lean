import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter

variable {p : ℕ} [Fact p.Prime] {P A : Type} [Group P]

theorem CutVertex.exists_forall_eq {X : Type} [Finite X] [MulAction P X] {Γ : SimpleGraph X} (connected : Γ.Preconnected)
    (smul : ∀ (γ : P) a b, Γ.Adj a b → Γ.Adj (γ • a) (γ • b)) (moves : ∀ a b, Γ.Adj a b → ∃ γ : P, γ • b = b ∧ γ • a ≠ a)
    {x : X} {f : X → A} (hf : ∀ a b, Γ.Adj a b → a ≠ x → b ≠ x → f a = f b) : ∃ c, ∀ y ≠ x, f y = c := by
  obtain ⟨_, ⟨γ, rfl⟩, farthest⟩ :=
    (MulAction.orbit P x).exists_max_image (Γ.dist · x) (Set.toFinite _) ⟨x, MulAction.mem_orbit_self x⟩
  have short {y z : X} (w : Γ.Walk y z) (le : w.length ≤ Γ.dist (γ • x) z) (ne : γ⁻¹ • y ≠ x) :
      f (γ⁻¹ • y) = f (γ⁻¹ • z) := by
    induction w with
    | nil => rfl
    | @cons _ b _ adj w ih =>
      have : γ⁻¹ • b ≠ x := fun e => (Γ.dist_le w).not_gt (Nat.lt_of_succ_le (by simpa [← e] using le))
      exact (hf _ _ (smul _ _ _ adj) ne this).trans (ih (Nat.le_of_succ_le le) this)
  refine ⟨f (γ⁻¹ • x), fun y => ?_⟩
  induction (Γ.reachable_iff_reflTransGen x y).1 (connected x y) with
  | refl => exact absurd rfl
  | @tail a b _ adj ih =>
    intro hb
    obtain ha | rfl := ne_or_eq a x
    · exact (hf a b adj ha hb).symm.trans (ih ha)
    obtain ⟨δ, fix, ne⟩ := moves a b adj
    obtain ⟨w, hw⟩ := (connected (γ • δ • a) a).exists_walk_length_eq_dist
    rw [← hf _ b (fix ▸ smul δ _ _ adj) ne hb]
    simpa using short w (hw.trans_le (farthest _ ⟨γ * δ, mul_smul ..⟩)) (by simpa)

theorem CutVertex.mem_orbit_iff {V H : Subgroup P} [V.Normal] {a b : P} :
    (a : P ⧸ V) ∈ MulAction.orbit H (b : P ⧸ V) ↔ a * b⁻¹ ∈ V ⊔ H := by
  rw [Subgroup.mem_sup_of_normal_left]
  refine ⟨fun ⟨x, e⟩ => ⟨a / (x * b), QuotientGroup.eq_iff_div_mem.1 e.symm, x, x.2, by simp [div_eq_mul_inv, mul_assoc]⟩,
    fun ⟨y, hy, x, hx, e⟩ => ⟨⟨x, hx⟩, ((QuotientGroup.eq_iff_div_mem (y := x * b)).2 ?_).symm⟩⟩
  simpa [div_eq_mul_inv, ← mul_assoc, ← e]

namespace GraphOfGroups
variable [TopologicalSpace P] [IsTopologicalGroup P] (G : GraphOfGroups p P) (V : OpenNormalSubgroup P)

def IsBasePiece (v w : G.Vertex) (ξ : P ⧸ V.toSubgroup) : Prop := w = v ∧ ξ ∈ MulAction.orbit (G.group v) (1 : P ⧸ V.toSubgroup)

structure IsDeepAt (v : G.Vertex) : Prop where
  ne_top : V.toSubgroup ⊔ G.group v ≠ ⊤
  no_loop : ∀ e ξ, G.IsBasePiece V v (G.vertex (e, false)) ξ → ¬G.IsBasePiece V v (G.vertex (e, true)) (G.letter e • ξ)
  no_cut : ∀ {A : Type} (f : G.Vertex → P ⧸ V.toSubgroup → A), (∀ w (x : G.group w) ξ, f w (x • ξ) = f w ξ) →
    (∀ e ξ, ¬G.IsBasePiece V v (G.vertex (e, false)) ξ → ¬G.IsBasePiece V v (G.vertex (e, true)) (G.letter e • ξ) →
      f (G.vertex (e, false)) ξ = f (G.vertex (e, true)) (G.letter e • ξ)) →
    ∃ a, ∀ w ξ, ¬G.IsBasePiece V v w ξ → f w ξ = a

namespace DualGraph

def component (w : G.Vertex) (γ : P) : Σ w, P ⧸ V.toSubgroup ⊔ G.group w := ⟨w, γ⟩

def dualGraph : SimpleGraph (Σ w, P ⧸ V.toSubgroup ⊔ G.group w) := .fromRel fun a b => ∃ e γ,
  a = component G V (G.vertex (e, true)) γ ∧ b = component G V (G.vertex (e, false)) (γ * G.letter e)

theorem smul_component (δ : P) (w γ) : δ • component G V w γ = component G V w (δ * γ) := rfl

theorem component_eq_iff {v w γ δ} : component G V w γ = component G V v δ ↔
    w = v ∧ δ⁻¹ * γ ∈ V.toSubgroup ⊔ G.group v := by
  refine Sigma.ext_iff.trans (and_congr_right ?_)
  rintro (rfl : w = v)
  exact heq_iff_eq.trans (eq_comm.trans QuotientGroup.eq)

theorem isOpen_sup_group (w : G.Vertex) : IsOpen ((V.toSubgroup ⊔ G.group w : Subgroup P) : Set P) :=
  Subgroup.isOpen_mono le_sup_left V.isOpen

theorem adj_smul (δ : P) (a b) (h : (dualGraph G V).Adj a b) : (dualGraph G V).Adj (δ • a) (δ • b) := by
  refine ⟨(MulAction.injective δ).ne h.1, h.2.imp ?_ ?_⟩
  all_goals exact fun ⟨e, γ, ha, hb⟩ => ⟨e, δ * γ, by simp [ha, hb, smul_component, mul_assoc]⟩

theorem preconnected : (dualGraph G V).Preconnected := by
  classical
  rintro ⟨v, ⟨γ⟩⟩ ⟨w, ⟨δ⟩⟩
  let c := (dualGraph G V).connectedComponentMk
  let f (C) : ZMod p := if c (component G V v γ) = C then 1 else 0
  have := G.connected (fun w δ => f (c (component G V w δ))) (fun w => ?_) (fun w δ x hx => ?_) (fun e δ => ?_) w v δ γ
  · exact SimpleGraph.ConnectedComponent.exact (show c (component G V v γ) = c (component G V w δ) by simpa [f] using this)
  · have := QuotientGroup.discreteTopology (isOpen_sup_group G V w)
    exact (IsLocallyConstant.of_discrete fun q => f (c ⟨w, q⟩)).comp_continuous QuotientGroup.continuous_mk
  · exact congrArg (f ∘ c) ((component_eq_iff G V).2 ⟨rfl, Subgroup.mem_sup_right (by simpa)⟩)
  · exact congrArg f ((eq_or_ne _ _).elim (congrArg c) fun ne =>
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨ne, .inr ⟨e, δ, rfl, rfl⟩⟩)

variable [CompactSpace P] [TotallyDisconnectedSpace P]

theorem eventually_notMem {w : G.Vertex} {x : P} (hx : x ∉ G.group w) :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, x ∉ V.toSubgroup ⊔ G.group w := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((G.isClosed w).isOpen_compl.preimage (f := (·⁻¹ * x)) (by fun_prop)) (by simpa)
  filter_upwards [eventually_le_atBot N] with V le mem
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 mem
  exact hN (le hy) (by simpa)

theorem eventually_moves {v w : G.Vertex} {s : P} (ne : ¬(v = w ∧ s ∈ G.group w)) :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, ∀ γ, ∃ δ : P,
      δ • component G V v γ = component G V v γ ∧ δ • component G V w (γ * s) ≠ component G V w (γ * s) := by
  obtain ⟨x, hx, out⟩ := not_forall₂.1 (mt (G.rigid v w s) ne)
  filter_upwards [eventually_notMem G out] with V out γ
  exact ⟨γ * x * γ⁻¹, by simpa [smul_component, component_eq_iff, mul_assoc, Subgroup.mem_sup_right hx] using out⟩

end DualGraph

theorem exists_notMem_group (v : G.Vertex) : ∃ x, x ∉ G.group v := by
  by_contra! h
  have eq (w) : w = v := (G.rigid w v 1 fun _ _ => h _).1
  obtain ⟨e⟩ := G.nonemptyEdge
  exact G.letter_notMem e ((eq _).trans (eq _).symm) ((congrArg G.group (eq _)).ge (h _))

open DualGraph in
theorem eventually_isDeepAt [CompactSpace P] [TotallyDisconnectedSpace P] :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, ∀ v, G.IsDeepAt V v := by
  choose x hx using G.exists_notMem_group
  have forth (e) := eventually_moves G (v := G.vertex (e, true)) (w := G.vertex (e, false)) (s := G.letter e)
    fun h => G.letter_notMem e h.1.symm (h.1 ▸ h.2)
  have back (e) := eventually_moves G (s := (G.letter e)⁻¹) fun h => G.letter_notMem e h.1 (inv_mem_iff.1 h.2)
  filter_upwards [eventually_all.2 fun v => eventually_notMem G (hx v), eventually_all.2 forth, eventually_all.2 back]
    with V proper forth back v
  have base {w} {γ : P} : G.IsBasePiece V v w γ ↔ component G V w γ⁻¹ = component G V v 1 := by
    rw [IsBasePiece, ← QuotientGroup.mk_one, CutVertex.mem_orbit_iff]
    simp [component_eq_iff]
  refine ⟨fun h => proper v (h.ge trivial), fun e => QuotientGroup.forall_mk.2 fun γ h h' => ?_, fun f invariant edge => ?_⟩
  · simpa [← mul_inv_rev, base.1 h, (base (γ := G.letter e * γ)).1 h'] using back e γ⁻¹
  have (w : G.Vertex) := Subgroup.quotient_finite_of_isOpen _ (isOpen_sup_group G V w)
  obtain ⟨F, hF⟩ : ∃ F : _ → _, ∀ w (γ : P), f w γ = F (component G V w γ⁻¹) := ⟨fun a => f a.1 (a.2.out⁻¹ : P), fun w γ => by
    obtain ⟨x, hx⟩ := CutVertex.mem_orbit_iff.2 <|
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := V.toSubgroup ⊔ G.group w) (γ⁻¹ : P)))
    exact (invariant w x _).symm.trans (congrArg _ hx)⟩
  replace edge (e γ) := edge e ((γ * G.letter e)⁻¹ : P)
  simp only [QuotientGroup.forall_mk, MulAction.Quotient.smul_mk, smul_eq_mul, hF, base, mul_inv_rev, mul_inv_cancel_left,
    inv_inv] at edge ⊢
  refine (CutVertex.exists_forall_eq (preconnected G V) (adj_smul G V) ?_ (x := component G V v 1) (f := F) ?_).imp
    fun _ h _ _ => h _
  all_goals rintro _ _ ⟨-, ⟨e, γ, rfl, rfl⟩ | ⟨e, γ, rfl, rfl⟩⟩
  exacts [by simpa using back e (γ * G.letter e), forth e γ, fun a b => (edge e γ b a).symm, edge e γ]

end GraphOfGroups
end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
