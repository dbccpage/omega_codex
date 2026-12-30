import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.Flows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.VertexMapExtension

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
open Filter AbsoluteGrothendieck.MarkedGraphOfGroups

variable {F : Type} [Group F] {k : ℕ} (G : CuspidalGraphOfGroups F k 0) (V : Subgroup F)

def transport : GraphFlag k 0 → F
  | .inl (e, true) => (G.t e)⁻¹
  | .inl (e, false) => G.t e
  | .inr _ => 1

def vertexSetoid : Setoid (Fin (G.r + 1) × (F ⧸ V)) where
  r a b := a.1 = b.1 ∧ ∃ d ∈ G.D a.1, d • a.2 = b.2
  iseqv := ⟨fun _ => ⟨rfl, 1, one_mem _, one_smul _ _⟩,
    fun ⟨h, d, hd, eq⟩ => ⟨h.symm, d⁻¹, h ▸ inv_mem hd, inv_smul_eq_iff.2 eq.symm⟩,
    fun ⟨h, d, hd, eq⟩ ⟨h', d', hd', eq'⟩ => ⟨h.trans h', d' * d, mul_mem (h ▸ hd') hd, by rw [mul_smul, eq, eq']⟩⟩

def vertex (w : Fin (G.r + 1)) (x : F ⧸ V) : Quotient (vertexSetoid G V) := ⟦(w, x)⟧

def origin (d : GraphFlag k 0 × (F ⧸ V)) : Quotient (vertexSetoid G V) := vertex G V (G.vx d.1) d.2

def reverse (d : GraphFlag k 0 × (F ⧸ V)) : GraphFlag k 0 × (F ⧸ V) := (AbsoluteGrothendieck.MarkedGraphOfGroups.flip d.1, transport G d.1 • d.2)

variable {G V}

theorem vertex_eq_iff {v w : Fin (G.r + 1)} {x y : F ⧸ V} :
    vertex G V v x = vertex G V w y ↔ v = w ∧ ∃ d ∈ G.D v, d • x = y := Quotient.eq

theorem vertex_smul₂ {w : Fin (G.r + 1)} {d : F} (hd : d ∈ G.D w) (x : F ⧸ V) :
    vertex G V w (d • x) = vertex G V w x := (vertex_eq_iff.2 ⟨rfl, d, hd, rfl⟩).symm

theorem reverse_involutive : Function.Involutive (reverse G V) := by
  rintro ⟨⟨e, _ | _⟩ | j, x⟩ <;> simp [reverse, transport, AbsoluteGrothendieck.MarkedGraphOfGroups.flip]

variable [TopologicalSpace F] [IsTopologicalGroup F] {p genus : ℕ} [Fact p.Prime] {legs : Fin 0 → F}

theorem dualGraph_connected (connected : G.Conn p) (hV : IsOpen (V : Set F)) (S : Set (Quotient (vertexSetoid G V)))
    (closed : ∀ d, origin G V d ∈ S → origin G V (reverse G V d) ∈ S) : ∀ a ∈ S, ∀ b, b ∈ S := by
  have := QuotientGroup.discreteTopology hV
  have const := ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.locally_constant_eq_of_graph_connected connected (fun w f => vertex G V w ↑f⁻¹ ∈ S)
    (fun w => (IsLocallyConstant.of_discrete (vertex G V w · ∈ S)).comp_continuous
      (QuotientGroup.continuous_mk.comp continuous_inv))
    (fun w f d hd => by rw [mul_inv_rev]; exact congrArg (· ∈ S) (vertex_smul₂ (inv_mem hd) ↑f⁻¹)) fun e f => by
      have back := closed (reverse G V (.inl (e, true), ↑f⁻¹))
      rw [reverse_involutive] at back
      rw [mul_inv_rev]
      exact propext ⟨back, closed (.inl (e, true), ↑f⁻¹)⟩
  rintro ⟨v, ⟨f⟩⟩ mem ⟨w, ⟨g⟩⟩
  have := const v w f⁻¹ g⁻¹
  rw [inv_inv, inv_inv] at this
  exact this.mp mem

theorem exists_notMem_neighbour (rigid : G.Rig) (b : GraphFlag k 0) :
    ∃ d ∈ G.D (G.vx b), transport G b * d * (transport G b)⁻¹ ∉ G.D (G.vx (AbsoluteGrothendieck.MarkedGraphOfGroups.flip b)) := by
  by_contra! le
  obtain ⟨eq, mem⟩ := rigid.1 _ _ (transport G b)⁻¹ (by simpa using le)
  rcases b with ⟨e, _ | _⟩ | j
  · exact rigid.2.2.1 e eq (inv_mem_iff.1 mem)
  · exact rigid.2.2.1 e eq.symm (inv_mem_iff.1 (inv_mem_iff.1 (eq ▸ mem :)))
  · exact j.elim0

variable [CompactSpace F] [TotallyDisconnectedSpace F]

theorem eventually_subset {U : Set F} (hU : IsOpen U) (one : 1 ∈ U) :
    ∀ᶠ V : OpenNormalSubgroup F in atBot, ∀ y ∈ V.toSubgroup, y ∈ U := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU one
  exact (eventually_le_atBot N).mono fun V le y hy => hN (le hy)

theorem graph_lemma1 (good : G.Good p legs genus) (rigid : G.Rig) :
    ∀ᶠ V : OpenNormalSubgroup F in atBot, GraphDef1 (origin G V.toSubgroup) (reverse G V.toSubgroup) := by
  choose d mem notMem using exists_notMem_neighbour rigid
  filter_upwards [eventually_all.2 fun b => eventually_subset
    ((good.1.1 (G.vx (AbsoluteGrothendieck.MarkedGraphOfGroups.flip b))).1.isOpen_compl.preimage
      (continuous_const_mul (transport G b * d b * (transport G b)⁻¹))) (by simpa using notMem b)] with V deep
  refine ⟨reverse_involutive, dualGraph_connected good.2.2.1 V.isOpen', fun ⟨b, x⟩ => ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, x * γ = d b • x := ⟨x⁻¹ * d b • x, mul_inv_cancel_left _ _⟩
  have commute (g : F) (y : F ⧸ V.toSubgroup) : g • (y * γ) = g • y * γ := by
    rw [ProPGrothendieck.SO.FiniteOrbits₃.smul_quotient_eq_mul, ProPGrothendieck.SO.FiniteOrbits₃.smul_quotient_eq_mul, mul_assoc]
  refine ⟨Quotient.congr (.prodCongr (.refl _) (.mulRight γ)) fun a a' => ?_, .prodCongr (.refl _) (.mulRight γ),
    fun _ => rfl, fun e => Prod.ext rfl (commute _ _), (congrArg (vertex G _ _) hγ).trans (vertex_smul₂ (mem b) x),
    fun eq => ?_⟩
  · exact and_congr_right' (exists_congr fun g => and_congr_right'
      (show g • a.2 = a'.2 ↔ g • (a.2 * γ) = a'.2 * γ by rw [commute, mul_left_inj]))
  obtain ⟨-, g, hg, eq : g • transport G b • x = transport G b • x * γ⟩ := Quotient.exact eq.symm
  rw [← commute, hγ, smul_smul, smul_smul, ProPGrothendieck.SO.FiniteOrbits₃.smul_quotient_eq_mul, ProPGrothendieck.SO.FiniteOrbits₃.smul_quotient_eq_mul, mul_left_inj] at eq
  have : (↑(transport G b * d b * (transport G b)⁻¹) : F ⧸ V.toSubgroup) = g := by
    rw [QuotientGroup.mk_mul, ← eq, ← QuotientGroup.mk_mul, mul_inv_cancel_right]
  exact deep b _ (QuotientGroup.eq.1 this) (Set.mem_of_eq_of_mem (mul_inv_cancel_left _ _) hg)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
