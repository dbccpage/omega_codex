import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Topology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [ProPGrothendieck.MeasureValuedCocycles.Pf Q] {k n : ℕ} (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups Q k n)
omit [Fact p.Prime] [ProPGrothendieck.MeasureValuedCocycles.Pf Q] in
theorem vertex_function_const_of_edge_eq (h : G.Conn p) (β : Fin (G.r + 1) → ZMod p) (hβ : ∀ e, β (G.vo e) = β (G.vt e)) (v v' : Fin (G.r + 1)) : β v = β v' :=
  h (fun v _ => β v) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun e _ => hβ e) v v' 1 1
omit [ProPGrothendieck.MeasureValuedCocycles.Pf Q] in
theorem vertices_le_edges_of_connected (h : G.Conn p) : G.r ≤ k := by
  let pr : Fin (G.r + 1) → ((Fin (G.r + 1) → ZMod p) →ₗ[ZMod p] ZMod p) := fun v => LinearMap.proj v
  let L : (Fin (G.r + 1) → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) × ZMod p :=
    (LinearMap.pi fun e => pr (G.vo e) - pr (G.vt e)).prod (pr 0)
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    have h1 : ∀ e, β (G.vo e) = β (G.vt e) := fun e => sub_eq_zero.1 (congrFun (congrArg Prod.fst hβ) e)
    have h0 : β 0 = 0 := congrArg Prod.snd hβ
    funext v
    rw [vertex_function_const_of_edge_eq G h β h1 v 0, h0]; rfl
  have h2 := LinearMap.finrank_le_finrank_of_injective hL
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h2
  omega
def halfEdgeDegree (v : Fin (G.r + 1)) : ℕ := Fintype.card {b : Fin k × Bool // G.vx (.inl b) = v}
omit [TopologicalSpace Q] [ProPGrothendieck.MeasureValuedCocycles.Pf Q] in
theorem sum_halfEdgeDegree : ∑ v, halfEdgeDegree G v = 2 * k := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv fun b : Fin k × Bool => G.vx (.inl b))
  rw [Fintype.card_sigma] at h
  simpa [halfEdgeDegree, mul_comm] using h
omit [ProPGrothendieck.MeasureValuedCocycles.Pf Q] in
theorem halfEdgeDegree_pos_of_connected (h : G.Conn p) (hr : 0 < G.r) (v : Fin (G.r + 1)) : 0 < halfEdgeDegree G v := by
  by_contra h0
  have he : IsEmpty {b : Fin k × Bool // G.vx (.inl b) = v} := Fintype.card_eq_zero_iff.1 (by unfold halfEdgeDegree at h0; omega)
  have hne : ∀ b, G.vx (.inl b) ≠ v := fun b hb => he.false ⟨b, hb⟩
  have : Nontrivial (Fin (G.r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨v', hv'⟩ := exists_ne v
  have h1 := vertex_function_const_of_edge_eq G h (Pi.single v 1) (fun e => by
    simp only [AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups.vo, AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups.vt]
    rw [Pi.single_eq_of_ne (hne _), Pi.single_eq_of_ne (hne _)]) v v'
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hv'] at h1
  exact one_ne_zero h1
omit [ProPGrothendieck.MeasureValuedCocycles.Pf Q] in
theorem exists_two_leaves_of_tree (h : G.Conn p) (hr : 0 < G.r) (hk : k = G.r) : ∃ v v', v ≠ v' ∧ halfEdgeDegree G v = 1 ∧ halfEdgeDegree G v' = 1 := by
  classical
  have h1 : ∑ _v : Fin (G.r + 1), 2 ≤ ∑ v, (halfEdgeDegree G v + if halfEdgeDegree G v = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro v _
    have := halfEdgeDegree_pos_of_connected G h hr v
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, sum_halfEdgeDegree, ← Finset.card_filter] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h2 : 1 < (Finset.univ.filter fun v => halfEdgeDegree G v = 1).card := by omega
  obtain ⟨v, hv, v', hv', hne⟩ := Finset.one_lt_card.1 h2
  exact ⟨v, v', hne, (Finset.mem_filter.1 hv).2, (Finset.mem_filter.1 hv').2⟩
theorem vertexGroup_eq_top_of_no_edge (h : G.Conn p) (hk : k = 0) (hr : G.r = 0) (hc : IsClosed (G.D 0 : Set Q)) : G.D 0 = ⊤ := by
  classical
  subst hk
  have : Subsingleton (Fin (G.r + 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
  rw [eq_top_iff]
  intro f _
  by_contra hf
  have ho : IsOpen {u : Q | u⁻¹ * f ∉ G.D 0} :=
    (hc.preimage (by fun_prop : Continuous fun u : Q => u⁻¹ * f)).isOpen_compl
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (by simpa using hf)
  let S : Set Q := {g | ∃ d ∈ G.D 0, g * d ∈ U}
  have hloc : IsLocallyConstant (fun g => if g ∈ S then (1 : ZMod p) else 0) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    refine ⟨{a | a * g⁻¹ ∈ U}, U.isOpen.preimage (by fun_prop : Continuous fun a : Q => a * g⁻¹), by simp [one_mem], ?_⟩
    intro a ha
    have hiff : a ∈ S ↔ g ∈ S :=
      ⟨fun ⟨d, hd, hm⟩ => ⟨d, hd, by have := mul_mem (inv_mem ha) hm; simpa [mul_assoc] using this⟩,
        fun ⟨d, hd, hm⟩ => ⟨d, hd, by have := mul_mem ha hm; simpa [mul_assoc] using this⟩⟩
    simp only [hiff]
  have h1 := h (fun _ g => if g ∈ S then 1 else 0) (fun _ => hloc) (fun v g d hd => by
    obtain rfl := Subsingleton.elim v 0
    have hiff : g * d ∈ S ↔ g ∈ S :=
      ⟨fun ⟨d', hd', hm⟩ => ⟨d * d', mul_mem hd hd', by rwa [← mul_assoc]⟩,
        fun ⟨d', hd', hm⟩ => ⟨d⁻¹ * d', mul_mem (inv_mem hd) hd', by simpa [mul_assoc] using hm⟩⟩
    simp only [hiff]) (fun e => e.elim0) 0 0 f 1
  have h11 : (1 : Q) ∈ S := ⟨1, one_mem _, by simp [one_mem]⟩
  simp only [h11, if_true] at h1
  have hfS : f ∈ S := by
    by_contra hn
    simp only [hn, if_false] at h1
    exact zero_ne_one h1
  obtain ⟨d, hd, hm⟩ := hfS
  exact hU hm (by simpa [mul_assoc] using inv_mem hd)
end
theorem nodalCurveReduction_holds₅ : GenusZeroGraphDichotomy := by
  intro p _ Q _ _ _ k n x G hG
  obtain ⟨hS, -, hC, hN, -, -⟩ := hG
  have hle := vertices_le_edges_of_connected G hC
  have hN' : (∑ v, G.gv v) + k = 0 + G.r := hN
  have hsum : ∑ v, G.gv v = 0 := by omega
  have hk : k = G.r := by omega
  have hg : ∀ v, G.gv v = 0 := fun v => (Finset.sum_eq_zero_iff.1 hsum) v (Finset.mem_univ v)
  refine ⟨hg, ?_⟩
  rcases Nat.eq_zero_or_pos G.r with hr | hr
  · exact Or.inl ⟨by omega, hr, vertexGroup_eq_top_of_no_edge G hC (by omega) hr (hS.1 0).1⟩
  · right
    obtain ⟨v, v', hne, hv, hv'⟩ := exists_two_leaves_of_tree G hC hr hk
    obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.1 hv
    have h3 : 3 ≤ G.nv v' := by
      have h4 := (hS.1 v').2.1.2.1
      rw [hg v'] at h4
      omega
    have hc : G.nv v' = halfEdgeDegree G v' + Fintype.card {j : Fin n // G.vx (.inr j) = v'} := by
      have h5 := Fintype.card_congr ((G.ev v').trans Equiv.subtypeSum)
      rw [Fintype.card_fin, Fintype.card_sum] at h5
      exact h5
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩, hii⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card {j : Fin n // G.vx (.inr j) = v'})
    exact ⟨v, b.1, i, i', fun b' => ⟨fun h => congrArg Subtype.val (hb ⟨b', h⟩), fun h => h ▸ b.2⟩,
      fun h => hii (Subtype.ext h), hi ▸ hne.symm, hi' ▸ hne.symm⟩
end ProPGrothendieck.MotivicMarkedExtensions
