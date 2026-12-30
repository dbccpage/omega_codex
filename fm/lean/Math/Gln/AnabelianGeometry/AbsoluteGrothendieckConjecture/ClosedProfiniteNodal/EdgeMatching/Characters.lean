import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.Count
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.TreeRelations

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
noncomputable section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}
  {j0 : Fin n} {b0 : Fin (G.r + 1) → GraphFlag k n} {ht : Fin (G.r + 1) → ℕ}

theorem card_edges_off_tree_add_le (hR : Root G j0 b0 ht) : Nat.card {e : Fin k // ¬ IsTreeEdge G b0 e} + (G.r + 1) ≤ k + 1 := by
  let f : {e : Fin k // ¬ IsTreeEdge G b0 e} ⊕ Fin (G.r + 1) → Option (Fin k) :=
    Sum.elim (fun e => some e.1) (fun v => (flagEdgeOrLeg (b0 v)).getLeft?)
  have h1 : ∀ (v : Fin (G.r + 1)) (e : Fin k), (flagEdgeOrLeg (b0 v)).getLeft? = some e → IsTreeEdge G b0 e := by
    intro v e h
    rcases hv : b0 v with ⟨e1, s⟩ | j
    · rw [hv] at h
      obtain rfl : e1 = e := Option.some.inj h
      exact ⟨v, s, hv⟩
    · rw [hv] at h
      cases h
  have hf : Function.Injective f := by
    rintro (⟨e, he⟩ | v) (⟨e1, he1⟩ | w) h
    · obtain rfl : e = e1 := Option.some.inj h
      rfl
    · exact absurd (h1 w e (Eq.symm h)) he
    · exact absurd (h1 v e1 h) he1
    · refine congrArg Sum.inr (b0_inj hR ?_)
      have h2 : (flagEdgeOrLeg (b0 v)).getLeft? = (flagEdgeOrLeg (b0 w)).getLeft? := h
      rcases hv : b0 v with ⟨e, s⟩ | j <;> rcases hw : b0 w with ⟨e1, s1⟩ | j1 <;> rw [hv, hw] at h2
      · obtain rfl : e = e1 := Option.some.inj h2
        rfl
      · cases h2
      · cases h2
      · rw [leg_eq_rootLeg_of_parentFlag_eq hR hv, leg_eq_rootLeg_of_parentFlag_eq hR hw]
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_sum] using this

theorem rel_nl_eq_one_of_commGroup {P : Type} [CommGroup P] {g : ℕ} (a b : Fin g → P) : rel a b (nl P) = 1 := by
  unfold rel
  rw [List.prod_ofFn, List.prod_ofFn, Finset.prod_eq_one, Finset.prod_eq_one, mul_one]
  · exact fun j _ => j.elim0
  · intro i _
    rw [mul_comm (a i), mul_inv_cancel_right, mul_inv_cancel]

theorem map_leg_generator_eq_one (hW : HasCompatibleGeneratingSystems G fun _ : Fin n => (1 : F)) {P : Type} [Group P] (ψ : F →* P) (hψ : IsLocallyConstant ψ)
    (j : Fin n) : ψ (zb G (Sum.inr j)) = 1 := by
  obtain ⟨s, hs⟩ := hW.2.2 j
  refine map_eq_one_of_mem_procyclic ψ hψ (a := s * 1 * s⁻¹) (by simp) ?_
  rw [← hs, good_cyc (matching_at_vertex_of_wk hW)]
  exact self_mem_procyclic₂ _

theorem exists_character_eq_on_edges_off_tree {p : ℕ} [Fact p.Prime] {g : ℕ} {α β : Fin g → F} (hP : PreAll α β (nl F))
    (hW : HasCompatibleGeneratingSystems G fun _ : Fin n => (1 : F)) (hC : G.Conn p) (hN : G.Cnt g) (hR : Root G j0 b0 ht)
    {P : Type} [CommGroup P] [Finite P] {c : Fin k → ℕ} (hc : ∀ i : Fin k, (c i).Coprime (Nat.card P))
    (hE : EdgeExponentCondition G P c) (ξ0 : Fin k → P) : ∃ χ : F →* P, IsLocallyConstant χ ∧
      ∀ e : Fin k, ¬ IsTreeEdge G b0 e → χ (zb G (Sum.inl (e, false))) = ξ0 e := by
  choose t ht1 using fun a : (Fin g → P) × (Fin g → P) => (hP.2 P a.1 a.2 (nl P) (rel_nl_eq_one_of_commGroup a.1 a.2)).exists
  choose A A1 Ξ S hT hI using fun y : ((Fin g → P) × (Fin g → P)) × (Fin G.r → P) =>
    exists_tuple_inducing_hom hW hE (t y.1) (ht1 y.1).1 (Fin.cons 1 y.2)
  have hv : ∀ (y : ((Fin g → P) × (Fin g → P)) × (Fin G.r → P)) (b : GraphFlag k n), t y.1 (zb G b) = Ξ y b :=
    fun y b => ((hI y).2.1 b).trans (mul_inv_cancel_comm _ _)
  let Θ : ((Fin g → P) × (Fin g → P)) × (Fin G.r → P) →
      (∀ v, Fin (G.gv v) → P) × (∀ v, Fin (G.gv v) → P) × (Fin k → P) × ({e : Fin k // ¬ IsTreeEdge G b0 e} → P) :=
    fun y => (A y, A1 y, S y, fun e => Ξ y (Sum.inl (e.1, false)))
  have hinj : Function.Injective Θ := by
    intro y y1 h
    simp only [Θ, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3, e4⟩ := h
    have T1 := hT y1
    have I1 := hI y1
    rw [← e1, ← e2, ← e3] at T1 I1
    have hf : ∀ b : GraphFlag k n, Free G j0 b0 b → Ξ y b = Ξ y1 b := by
      rintro b (⟨j, -, rfl⟩ | ⟨e, he, rfl⟩)
      · rw [← hv, ← hv, map_leg_generator_eq_one hW _ (ht1 _).1, map_leg_generator_eq_one hW _ (ht1 _).1]
      · exact congrFun e4 ⟨e, he⟩
    rw [← system_eq_of_eq_on_freeFlags hR hc (hT y) T1 hf] at I1
    have hu := inducingPair_unique_of_normalised hW hC (t y.1, Fin.cons 1 y.2) (t y1.1, Fin.cons 1 y1.2) (ht1 _).1 (ht1 _).1 rfl rfl (hI y) I1
    have u1 : t y.1 = t y1.1 := congrArg Prod.fst hu
    have u2 : (Fin.cons 1 y.2 : Fin (G.r + 1) → P) = Fin.cons 1 y1.2 := congrArg Prod.snd hu
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => congrFun u2 i.succ)
    · rw [← (ht1 y.1).2.1 i, u1, (ht1 y1.1).2.1 i]
    · rw [← (ht1 y.1).2.2.1 i, u1, (ht1 y1.1).2.2.1 i]
  have hcard : Nat.card ((Fin (2 * g + 1 - 1) → P) × (Fin G.r → P)) =
      Nat.card (((Fin g → P) × (Fin g → P)) × (Fin G.r → P)) := by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add]
    congr 1
    omega
  have hs := (hinj.bijective_of_nat_card_le
    ((card_graphSystems_le_card_surfaceData (P := P) G.gv hN (card_edges_off_tree_add_le hR) Nat.one_pos).trans hcard.le)).2
  obtain ⟨y, hy⟩ := hs (1, 1, 1, fun e => ξ0 e.1)
  simp only [Θ, Prod.mk.injEq] at hy
  exact ⟨t y.1, (ht1 _).1, fun e he => (hv y _).trans (congrFun hy.2.2.2 ⟨e, he⟩)⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
