import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.Extension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.MayerVietoris
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part24

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace

namespace Graph
variable {p k genus : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : CuspidalGraphOfGroups Y.Q k 0} {legs : Fin 0 → Y.Q}
  (good : G.Good p legs genus)
include good

theorem exists_character {V A : Subgroup Y.Q} [V.Normal] (hV : IsOpen (V : Set Y.Q))
    (flexible : GraphDef1 (origin G V) (reverse G V)) (hA : A ∈ LayerVertexGroups G V) (le : A ≤ V) (s : Character p A)
    (hs : IsOpen (s.ker : Set A)) : ∃ t : Character p V, IsOpen (t.ker : Set V) ∧ t.comp (Subgroup.inclusion le) = s := by
  have : ProPGrothendieck.MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨n, card⟩ := ProPGrothendieck.SO.V.pro_sub (ProPGrothendieck.SO.C.proP_surfaceGroup Y) A s.ker hs inferInstance
  rw [Subgroup.index_ker] at card
  have : Finite s.range := Nat.finite_of_card_ne_zero (card ▸ NeZero.ne _)
  obtain ⟨v, g, rfl⟩ := hA
  obtain ⟨ψ, hψ, restrict⟩ := exists_extension good (ProPGrothendieck.SO.C.proP_surfaceGroup Y) hV flexible (.of_card card) s.rangeRestrict
    (isLocallyConstant_of_isOpen_ker (by rwa [MonoidHom.ker_rangeRestrict]))
  exact ⟨s.range.subtype.comp ψ, (hψ.comp Subtype.val).isOpen_fiber 1,
    MonoidHom.ext fun y => congrArg Subtype.val (restrict y)⟩

theorem eventually_edges : ∀ᶠ V : OpenNormalSubgroup Y.Q in atBot, ∃ n : ℕ,
    (∀ q g : Y.Q, g * q ^ n * g⁻¹ ∈ V.toSubgroup) ∧
      ∀ᶠ t in generic p V.toSubgroup, ∀ e g (z : V.toSubgroup), z.1 = g * G.c e ^ n * g⁻¹ → t z ≠ 1 := by
  have : ProPGrothendieck.MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨O, -, l, hl, injective⟩ := V.n0_holds p Y k G.c ⊤
  filter_upwards [eventually_subset O.isOpen O.one_mem] with V (le : V.toSubgroup ≤ O.toSubgroup)
  obtain ⟨n, S, power, hS, divides⟩ := mv_S (G := G) (O := V.toSubgroup) V.isOpen'
    (fun d => ProPGrothendieck.MotivicMarkedExtensions.W.eq_one_of_isOfFinOrder_torsionFree (ProPGrothendieck.MotivicMarkedExtensions.W.closedSurfaceGroupNoCusps Y) (by have := Y.sf.1; omega) d) fun e => (good.2.1.1 e).1.1
  have generic : ∀ y ∈ S, ∀ᶠ t in generic p V.toSubgroup, t y ≠ 1 := fun y hy => by
    obtain ⟨ne, e, g, edge⟩ := hS y hy
    exact mem_inf_of_right (mem_iInf_of_mem y (mem_iInf_of_mem
      ⟨⟨l.comp (Subgroup.inclusion le), hl.comp (continuous_subtype_val.subtype_mk _)⟩,
        fun eq => ne (Subgroup.inclusion_injective le (injective e g _ edge eq))⟩ (mem_principal_self _)))
  refine ⟨n, power, (S.eventually_all.2 generic).mono fun t ht e g z eq one => ?_⟩
  have := divides e g z eq _ ((Units.coeHom _).comp t)
  rw [MonoidHom.comp_apply, one, map_one, sub_self, zero_dvd_iff] at this
  exact Finset.prod_ne_zero_iff.2 (fun y hy => sub_ne_zero.2 (mt Units.val_eq_one.1 (ht y hy))) this

end Graph

theorem eventually_isDecomposition : ProPGrothendieck.SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y _ G => ∀ᶠ V : OpenNormalSubgroup Y.Q in atBot,
    ∃ (n : ℕ) (A : Fin (n + 2) → Subgroup Y.Q), (∀ i, A i ∈ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.LayerVertexGroups G V.toSubgroup) ∧
      IsDecomposition p V.toSubgroup A := by
  intro p _ Y k G positive good rigid
  obtain ⟨N, hN⟩ := deep_layers_rank_no_loop p Y k G positive good rigid
  filter_upwards [Graph.eventually_subset N.isOpen N.one_mem, Graph.graph_lemma1 good rigid,
    Graph.eventually_edges good] with V deep flexible ⟨m, power, edges⟩
  obtain ⟨B, hB, -⟩ := (hN V.toOpenSubgroup deep).2 ⟨0, positive⟩
  obtain ⟨n, A, first, apart, all⟩ := (S.j0_holds p Y k G positive good rigid V.toSubgroup V.isOpen').2
    (V.toSubgroup ⊓ G.D (G.vt ⟨0, positive⟩)) ⟨G.vt ⟨0, positive⟩, 1, congrArg _ (by ext; simp)⟩
  obtain _ | n := n
  · obtain ⟨i, q, hq, eq⟩ := all B hB.1
    exact (hB.2 q hq (by rw [eq, Subsingleton.elim (α := Fin 1) i 0, first])).elim
  have mem (i) : A i ∈ LayerVertexGroups G V.toSubgroup := (exists_ne i).elim fun j ne => (apart j i ne.symm).1
  have le (i) : A i ≤ V.toSubgroup := by
    obtain ⟨v, g, eq⟩ := mem i
    exact eq.trans_le inf_le_left
  refine ⟨n, A, mem, le, fun i => Graph.exists_character good V.isOpen' flexible (mem i) (le i), ?_⟩
  filter_upwards [edges, mem_inf_of_left (mem_principal_self _)] with t edges ht h
  refine existsUnique_of_exists_of_unique ?_ fun f f' hf hf' => Subtype.ext (sub_eq_zero.1 ?_)
  · choose f hf same zero using fun i =>
      Graph.exists_extension_by_zero₂ good V.isOpen' ht power edges (ProPGrothendieck.SO.C.proP_surfaceGroup Y) rigid (mem i) (le i) (h i).2
    exact ⟨⟨∑ i, f i, sum_mem fun i _ => hf i⟩, fun i => funext fun y => (Finset.sum_apply _ _ _).trans
      ((Fintype.sum_eq_single i fun j ne => zero j _ (apart j i ne.symm) _ y.2).trans (same i y))⟩
  refine Graph.eq_zero_of_vertices good V.isOpen' ht power edges positive (sub_mem f.2 f'.2) fun B hB y hy => ?_
  obtain ⟨i, q, hq, rfl⟩ := all B hB
  obtain ⟨z, hz, eq⟩ := hy
  obtain rfl : ⟨q, hq⟩ * Subgroup.inclusion (le i) ⟨z, hz⟩ * ⟨q, hq⟩⁻¹ = y := Subtype.ext eq
  rw [(sub_mem f.2 f'.2).2]
  exact mul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun ((hf i).trans (hf' i).symm) ⟨z, hz⟩))

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
