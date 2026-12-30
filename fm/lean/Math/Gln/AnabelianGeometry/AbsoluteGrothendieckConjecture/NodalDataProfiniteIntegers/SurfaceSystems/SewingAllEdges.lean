import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SewingOneEdge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape)
variable {G : Type} [Group G] {k n : ℕ} {S : NodalGraphShape k n} {τ : graphSystem₂ S G}

theorem isSewnAlong_univ_of_isSewnAlong (hS : S.IsStableConnectedWithLeg) (h : graphSystemRelations τ) (m : ℕ) : ∀ (A : Finset (Fin (S.r + 1))) (B : Finset (Fin k)),
    Bᶜ.card = m → isSewnAlong τ A B → isSewnAlong τ Finset.univ Finset.univ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A B hm hI
  by_cases hx : ∃ e ∉ B, ∃ d : Bool, S.vx (Sum.inl (e, d)) ∈ A
  · obtain ⟨e, he, d, hd⟩ := hx
    have lt : (insert e B)ᶜ.card < m := by
      rw [← hm, Finset.compl_insert]
      exact Finset.card_erase_lt_of_mem (Finset.mem_compl.2 he)
    by_cases h2 : S.vx (Sum.inl (e, !d)) ∈ A
    · refine ih _ lt _ _ rfl (isSewnAlong_insert_inner_edge h hI he ?_ ?_) <;> cases d <;> assumption
    · exact ih _ lt _ _ rfl (isSewnAlong_insert_vertex h hI he d hd h2)
  · push Not at hx
    obtain ⟨r, H, g, l, h1, h2, h3, h4⟩ := id hI
    have hA : ∀ v, v ∈ A := hS.2.2 (A : Set _) h2 fun e => by
      by_cases he : e ∈ B
      · exact iff_of_true (h3 e he).1 (h3 e he).2.1
      · exact iff_of_false (hx e he false) (hx e he true)
    have hB : ∀ e, e ∈ B := fun e => by_contra fun he => hx e he true (hA _)
    rwa [Finset.eq_univ_of_forall hA, Finset.eq_univ_of_forall hB] at hI

theorem exists_surface_generators_of_graphSystem (hS : S.IsStableConnectedWithLeg) (h : graphSystemRelations τ) : ∃ (g : ℕ) (α β : Fin g → G) (x : Fin n → G) (r : Fin (S.r + 1) → G),
    rel α β x = 1 ∧ (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r ∧ r 0 = 1 ∧
    (∀ j : Fin n, IsConj (τ.ξ (Sum.inr j)) (x j)) ∧ ∀ K : Subgroup G, (∀ i, α i ∈ K) → (∀ i, β i ∈ K) →
      (∀ j, x j ∈ K) → (∀ v, containsVertexElements τ r K v) ∧ ∀ e, conjEdgeElement τ r e ∈ K := by
  obtain ⟨r, H, g, l, h1, -, h3, h4, h5, h6, h7, h8⟩ := isSewnAlong_univ_of_isSewnAlong hS h _ _ _ rfl (isSewnAlong_singleton_empty h)
  have p : l.Perm (List.ofFn fun j : Fin n => Sum.inr j) := by
    refine (List.perm_ext_iff_of_nodup h6 (List.nodup_ofFn.2 Sum.inr_injective)).2 fun b => ?_
    rw [h7, List.mem_ofFn]
    rcases b with ⟨e, d⟩ | j
    · exact iff_of_false (fun a => a.2 e (Finset.mem_univ _) d rfl) (by simp)
    · simp
  obtain ⟨ab, Y, k1, k2, k3, k4⟩ := isSurfaceSystem_perm h8 (p.map _)
  rw [List.map_ofFn] at k3
  obtain ⟨y, rfl⟩ := CurveGroupType.QuadraticWordNormalForm₂.nf_ofFn Y n (by simpa using k3.length_eq)
  obtain ⟨f, rfl⟩ := CurveGroupType.QuadraticWordNormalForm₂.nf_ofFn ab g k1
  rw [commutatorListProd, List.map_ofFn] at k2
  simp only [List.forall_mem_ofFn_iff] at k4
  refine ⟨g, fun i => (f i).1, fun i => (f i).2, y, r, k2, by simp at h5; omega, h1, fun j => ?_,
    fun K a b c => ?_⟩
  · have := (List.forall₂_iff_get.1 k3).2 j (by simpa using j.2) (by simpa using j.2)
    simp only [List.get_ofFn, Fin.cast_mk, Fin.eta, Function.comp_apply] at this
    obtain ⟨c, -, e⟩ := this
    exact isConj_iff.2 ⟨c * r (S.vl j), by rw [e, conjFlagElement]; group⟩
  · have hK := (k4 K).2 ⟨fun i => ⟨a i, b i⟩, c⟩
    exact ⟨fun v => containsVertexElements_mono (h4 v (Finset.mem_univ _)) hK rfl, fun e => hK (h3 e (Finset.mem_univ _)).2.2⟩

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
