import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.FamilyNormalForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.QuadraticWords

namespace AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
variable {G : Type} [Group G] {α : Type}

theorem nf_one (e : α → G) (n : ℕ) : ∀ (A : Finset α) (W : List (α × Bool)), W.length < n → nf_Q A W →
    nf_N (Subgroup.closure (e '' (A : Set α))) A.card [ev e W] := by
  classical
  induction n with
  | zero => intro A W h; omega
  | succ n ih =>
    intro A W hl hQ
    cases W with
    | nil =>
      have := nf_nil (Subgroup.closure (e '' (A : Set α))) (A.toList.map e) fun K => by simp [nf_le, -Subgroup.closure_le]
      rw [nf_ev_nil]
      simpa using this
    | cons a W =>
      have ha : nf_i a ∈ W := (List.mem_cons.1 (hQ.2.1 a (by simp))).resolve_left (nf_ne a)
      obtain ⟨Q0, T0, hW⟩ := List.append_of_mem ha
      rcases nf_shape hQ.1 hQ.2.1 _ [] Q0 T0 a (Nat.lt_succ_self _) (by simp [hW]) with
        ⟨P, T, x, h⟩ | ⟨S, P, Q, T, U, x, y, h⟩
      · rw [h] at hl hQ ⊢
        obtain ⟨hx, hQ'⟩ := nf_Q_erase (x := x) (W' := P ++ T) hQ
          (List.perm_iff_count.2 fun t => by simp only [List.count_append, List.count_cons]; omega)
        have k := nf_free (ih _ _ (by simp at hl ⊢; omega) hQ') (nf_le_erase e A x hx)
        rw [Finset.card_erase_add_one hx] at k
        simpa [nf_ev_app, nf_ev_cons, letterValue_letterInverse] using k
      · rw [h] at hl hQ ⊢
        obtain ⟨hx, hQ1⟩ := nf_Q_erase (x := x) (W' := y :: nf_i y :: (P ++ U ++ S ++ T ++ Q)) hQ
          (List.perm_iff_count.2 fun t => by simp only [List.count_append, List.count_cons]; omega)
        obtain ⟨hy, hQ2⟩ := nf_Q_erase hQ1 (List.Perm.refl _)
        have k := ih _ _ (by simp at hl ⊢; omega) hQ2
        have hm := hQ2.2.2
        simp only [List.forall_mem_append] at hm
        obtain ⟨⟨⟨⟨mP, -⟩, mS⟩, mT⟩, mQ⟩ := hm
        simp only [nf_ev_app] at k
        have k2 := normalForm_add_handle (a := nf_l e x) (b := nf_l e y) (H := Subgroup.closure (e '' (A : Set α))) k
          (nf_ev_mem e _ _ mS) (nf_ev_mem e _ _ mP) (nf_ev_mem e _ _ mQ) (nf_ev_mem e _ _ mT)
          fun K => by rw [nf_le_erase e A x hx, nf_le_erase e _ y hy]
        have c1 := Finset.card_erase_add_one hx
        have c2 := Finset.card_erase_add_one hy
        rw [show ((A.erase x.1).erase y.1).card + 2 = A.card by omega] at k2
        simpa only [nf_ev_app, nf_ev_cons, letterValue_letterInverse, mul_assoc] using k2

end AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
