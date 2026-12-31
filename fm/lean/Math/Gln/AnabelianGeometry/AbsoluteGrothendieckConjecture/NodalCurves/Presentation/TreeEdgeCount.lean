import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.VertexMultiplierUnits

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {n k : ℕ}

def edgeDifferenceMap (G : CuspidalGraphOfGroups F k n) : (Fin (G.r + 1) → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun m e := m (G.vo e) - m (G.vt e)
  map_add' a b := funext fun e => by simp only [Pi.add_apply]; ring
  map_smul' c a := funext fun e => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem edgeDifferenceMap_apply (G : CuspidalGraphOfGroups F k n) (m : Fin (G.r + 1) → ℚ) (e : Fin k) :
    edgeDifferenceMap G m e = m (G.vo e) - m (G.vt e) := rfl

theorem le_finrank_range_edgeDifferenceMap (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) : G.r ≤ finrank ℚ (LinearMap.range (edgeDifferenceMap G)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (edgeDifferenceMap G)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have h2 : LinearMap.ker (edgeDifferenceMap G) ≤ Submodule.span ℚ {(1 : Fin (G.r + 1) → ℚ)} := by
    intro m hm
    refine Submodule.mem_span_singleton.2 ⟨m 0, funext fun v => ?_⟩
    have := ps_conn_prop G hC (fun v => m 0 = m v) (fun e => by
      have : m (G.vo e) = m (G.vt e) := sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 hm) e)
      rw [this]) 0 v rfl
    simpa using this
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_singleton one_ne_zero] at h3
  omega

theorem connected_graph_le_card_edges (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) : G.r ≤ k := by
  have h := Submodule.finrank_le (LinearMap.range (edgeDifferenceMap G))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact (le_finrank_range_edgeDifferenceMap G hC).trans h

theorem edgeDifferenceMap_surjective (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) (hk : k ≤ G.r) : Function.Surjective (edgeDifferenceMap G) := by
  have h := Submodule.finrank_le (LinearMap.range (edgeDifferenceMap G))
  have h2 := le_finrank_range_edgeDifferenceMap G hC
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (le_antisymm h ?_))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

theorem ps_in_lt (G : CuspidalGraphOfGroups F k n) (hs : Function.Surjective (edgeDifferenceMap G)) (C : Fin (G.r + 1) → Prop)
    [DecidablePred C] (v : Fin (G.r + 1)) (hv : C v) :
    Fintype.card {e : Fin k // C (G.vo e) ∧ C (G.vt e)} + 1 ≤ Fintype.card {w : Fin (G.r + 1) // C w} := by
  classical
  let d : ({w : Fin (G.r + 1) // C w} → ℚ) →ₗ[ℚ] ({e : Fin k // C (G.vo e) ∧ C (G.vt e)} → ℚ) :=
    { toFun := fun m e => m ⟨G.vo e.1, e.2.1⟩ - m ⟨G.vt e.1, e.2.2⟩
      map_add' := fun a b => funext fun e => by simp only [Pi.add_apply]; ring
      map_smul' := fun c a => funext fun e => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hd : LinearMap.range d = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a => ?_
    obtain ⟨m, hm⟩ := hs fun e => if h : C (G.vo e) ∧ C (G.vt e) then a ⟨e, h⟩ else 0
    refine ⟨fun w => m w.1, funext fun e => ?_⟩
    have := congrFun hm e.1
    rw [dif_pos e.2] at this
    exact this
  have h1 := LinearMap.finrank_range_add_finrank_ker d
  rw [hd, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : finrank ℚ (LinearMap.ker d) ≠ 0 := by
    intro h0
    have h3 : (fun _ => 1 : {w : Fin (G.r + 1) // C w} → ℚ) ∈ LinearMap.ker d :=
      LinearMap.mem_ker.2 (funext fun e => sub_self (1 : ℚ))
    rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at h3
    exact one_ne_zero (congrFun h3 ⟨v, hv⟩)
  omega

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
