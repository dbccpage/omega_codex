import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.LeglessVertexSet

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups Legs)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem st_zero {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n k : ℕ} {x : Fin n → F}
    {G : CuspidalGraphOfGroups F k n} (I : CuspidalGraphOfGroups.Iso G G) (hS : HasHyperbolicVertexGroups G x) (hC : G.Conn p) (hN : G.Cnt 0) (hL : Legs I) :
    I.σ = Equiv.refl _ ∧ I.τ = Equiv.refl _ := by
  classical
  have hk := connected_graph_le_card_edges G hC
  unfold CuspidalGraphOfGroups.Cnt at hN
  have hs := edgeDifferenceMap_surjective G hC (by omega)
  have h3 : ∀ v, 3 ≤ G.nv v := fun v => by
    have h1 := (hS.1 v).2.1
    have h2 : G.gv v ≤ ∑ w, G.gv w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  have hleg : ∀ j, I.σ (G.vx (Sum.inr j)) = G.vx (Sum.inr j) := fun j => by rw [← I.hvx, hL j]
  have hf : ∀ e, I.τ (Sum.inl (e, false)) = Sum.inl (e, false) := by
    intro e
    obtain ⟨S, hSd⟩ := hs (Pi.single e 1)
    have hD : ∀ c : GraphFlag k n, S (G.vx c) - S (G.vx (flip c)) =
        (if c = Sum.inl (e, false) then 1 else 0) - (if c = Sum.inl (e, true) then 1 else 0) := by
      rintro (⟨e', _ | _⟩ | j)
      · have h : S (G.vo e') - S (G.vt e') = _ := congrFun hSd e'
        refine h.trans ?_
        simp [Pi.single_apply]
      · have h : S (G.vo e') - S (G.vt e') = _ := congrFun hSd e'
        show S (G.vt e') - S (G.vo e') = _
        rw [← neg_sub, h]
        simp [Pi.single_apply]
      · simp [MarkedGraphOfGroups.flip]
    have hT : ∀ c : GraphFlag k n, S (I.σ (G.vx c)) - S (I.σ (G.vx (flip c))) =
        (if I.τ c = Sum.inl (e, false) then 1 else 0) - (if I.τ c = Sum.inl (e, true) then 1 else 0) :=
      fun c => by rw [← I.hvx, ← I.hvx, I.hfl, hD]
    obtain ⟨e', s', he'⟩ : ∃ (e' : Fin k) (s' : Bool), I.τ (Sum.inl (e', s')) = Sum.inl (e, false) := by
      obtain ⟨⟨e', s'⟩ | j, h⟩ := I.τ.surjective (Sum.inl (e, false))
      · exact ⟨e', s', h⟩
      · rw [hL j] at h; cases h
    have he'' : I.τ (Sum.inl (e', !s')) = Sum.inl (e, true) := by
      have := I.hfl (Sum.inl (e', s'))
      rw [he'] at this
      exact this
    have hm := ps_empty G hs h3 (fun v => S (I.σ v) - S v ≠ 0) e e'
      (fun j => by rw [hleg j, sub_self]; exact fun h => h rfl) (fun a a1 a2 => by
        have h1 := hD (Sum.inl (a, false))
        have h2 := hT (Sum.inl (a, false))
        rw [← he', ← he''] at h2
        simp only [I.τ.injective.eq_iff, Sum.inl.injEq, Prod.mk.injEq, a1, a2, false_and, if_false,
          sub_self] at h1 h2
        have h4 : S (G.vo a) = S (G.vt a) := sub_eq_zero.1 h1
        have h5 : S (I.σ (G.vo a)) = S (I.σ (G.vt a)) := sub_eq_zero.1 h2
        rw [h4, h5])
    have hm' : ∀ v, S (I.σ v) = S v := fun v => sub_eq_zero.1 (not_not.1 (hm v))
    have h1 := hT (Sum.inl (e, false))
    rw [hm', hm', hD] at h1
    by_contra hne
    rw [if_neg hne, if_pos rfl, if_neg (by simp)] at h1
    split_ifs at h1 <;> norm_num at h1
  have hτ : ∀ b, I.τ b = b := by
    rintro (⟨e, _ | _⟩ | j)
    · exact hf e
    · have := I.hfl (Sum.inl (e, false))
      rw [hf e] at this
      exact this
    · exact hL j
  refine ⟨Equiv.ext fun v => ?_, Equiv.ext hτ⟩
  obtain ⟨b, hb⟩ := G.ev v ⟨0, by have := h3 v; omega⟩
  rw [← hb, ← I.hvx, hτ]
  rfl

theorem graphRigidityAndAction_of_stab_of_crv (hS : Stab_Cut p) (hC : Crv_Cut p) : GraphVertexProperties p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G ε hH hN hε
  have H : IsAffineMarkedExtension p π α β x := ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1⟩
  obtain ⟨hR, -, hA, -⟩ := hS hp Γ E π g n α β x k G H hN
  refine ⟨hR, fun e => (hA e).imp fun I h => ⟨h.1, h.2.1⟩, hC hS hp Γ E π g n α β x k G ε H hN hε, ?_⟩
  rintro rfl
  refine top_le_iff.1 fun e _ => ?_
  obtain ⟨I, hL, -, h⟩ := hA e
  exact h.2 (st_zero I hN.1 hN.2.1 hN.2.2.1 hL).2

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
