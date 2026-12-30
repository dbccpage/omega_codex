import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Nondegeneracy

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V]
variable {h m : ℕ} (u : Fin h → V) (y : Fin (m + 1) → V)
  (hx : a3_Free p (Sum.elim u fun e : Fin m => y e.castSucc))
  (hsum : ∀ l, IsHom p (⊤ : Subgroup V) l → ∑ e, l (y e) = 0)
  (l : Fin h ⊕ Fin m → V → ZMod p) (hlH : ∀ i, l i ∈ locallyConstantHomsZMod p V)
  (hlx : ∀ i j, l i ((Sum.elim u fun e : Fin m => y e.castSucc) j) = if i = j then 1 else 0)
  (T : Fin h ⊕ Fin m → Fin h ⊕ Fin m → V → ZMod p) (hTlc : ∀ i j, IsLocallyConstant (T i j))
  (hTm : ∀ i j a b, T i j (a * b) = T i j a + T i j b + l i a * l j b)
  (hTx : ∀ i j k, T i j ((Sum.elim u fun e : Fin m => y e.castSucc) k) = 0)
  (hAb : a3_AbP p) (hAlt : alternatingMatrixNormalForm p)
  (hnd : ∀ l ∈ locallyConstantHomsZMod p V, (∀ e, l (y e) = 0) →
        (∀ l' ∈ locallyConstantHomsZMod p V, (∀ e, l' (y e) = 0) → HasHeisenbergMapKilling p y l l') → l = 0)

include hx hsum hAb hAlt hlH hlx hTlc hTm hTx hnd in
theorem a3_pick : ∃ (g : ℕ) (a b : Fin g → V) (s : Fin (m + 1) → V), g + g = h ∧
    s (Fin.last m) = 1 ∧ (∀ i j, T i j (rel a b fun e => s e * y e * (s e)⁻¹) = 0) ∧
    ∀ f ∈ locallyConstantHomsZMod p V, (∀ k, f (a k) = 0) → (∀ k, f (b k) = 0) →
      (∀ e : Fin m, f (y e.castSucc) = 0) → f = 0 := by
  classical
  set x : Fin h ⊕ Fin m → V := Sum.elim u fun e : Fin m => y e.castSucc with hxdef
  set w := (List.ofFn y).prod with hw
  have hdiag := a3_c_diag p u y hx hsum l hlH hlx T hTlc hTm hTx hAb
  have hanti := a3_c_anti p u y hx hsum l hlH T hTlc hTm hAb
  have hnd' := eq_zero_of_sum_mul_cuspProd_eq_zero p u y hx hsum l hlH hlx T hTlc hTm hTx hAb hnd
  rw [← hw] at hdiag hanti hnd'
  have hnd2 : ∀ a : Fin h → ZMod p, (∀ j, ∑ i, a i * -T (Sum.inl i) (Sum.inl j) w = 0) → a = 0 := by
    intro a ha
    apply hnd' a
    intro j
    have := ha j
    simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at this
    exact this
  obtain ⟨g, A, B, hg, hAB⟩ := hAlt h (fun i j => - T (Sum.inl i) (Sum.inl j) w)
    (fun i => by rw [hdiag, neg_zero]) (fun i j => by rw [hanti (Sum.inl i)]) hnd2
  have hreal := a3_real p x l (fun i => (hlH i).2) hlx
  choose a ha using fun k => hreal (Sum.elim (A k) fun _ => 0)
  choose b hb using fun k => hreal (Sum.elim (B k) fun _ => 0)
  choose s' hs' using fun e : Fin m => hreal (Sum.elim (fun i => - T (Sum.inl i) (Sum.inr e) w)
    fun e' => if e' < e then - T (Sum.inr e') (Sum.inr e) w else 0)
  have hy : ∀ i (e : Fin m), l i (y e.castSucc) = if i = Sum.inr e then 1 else 0 :=
    fun i e => hlx i (Sum.inr e)
  refine ⟨g, a, b, Fin.snoc (α := fun _ => V) s' 1, hg, Fin.snoc_last (α := fun _ => V) _ _, ?_, ?_⟩
  · intro i j
    have hR : ∀ (φ : Fin m → ZMod p) (j : Fin h ⊕ Fin m),
        ∑ e, φ e * (if j = Sum.inr e then 1 else 0) = Sum.elim (fun _ => 0) φ j := by
      intro φ j
      rcases j with j | e1 <;> simp
    have hL : ∀ (φ : Fin m → ZMod p) (j : Fin h ⊕ Fin m),
        ∑ e, (if j = Sum.inr e then 1 else 0) * φ e = Sum.elim (fun _ => 0) φ j := by
      intro φ j
      rcases j with j | e1 <;> simp
    rw [a3_T_rel (l i) (l j) (T i j) (hlH i).2 (hlH j).2 (hTm i j), Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, a3_add_one (l i) (hlH i).2,
      a3_add_one (l j) (hlH j).2, hy, ← hw]
    have hS : ∑ e : Fin m, ((l i (s' e) * if j = Sum.inr e then 1 else 0) -
        (if i = Sum.inr e then 1 else 0) * l j (s' e)) =
        Sum.elim (fun _ => 0) (fun e => l i (s' e)) j - Sum.elim (fun _ => 0) (fun e => l j (s' e)) i := by
      rw [Finset.sum_sub_distrib, hR (fun e => l i (s' e)) j, hL (fun e => l j (s' e)) i]
    rw [hS]
    simp only [ha, hb]
    rcases i with i | e0 <;> rcases j with j | e1
    · have := hAB i j
      simp only [Sum.elim_inl, ← this]
      ring
    · simp only [Sum.elim_inl, Sum.elim_inr, hs', mul_zero, zero_mul, sub_zero,
        Finset.sum_const_zero]
      ring
    · simp only [Sum.elim_inl, Sum.elim_inr, hs', mul_zero, zero_mul, sub_zero,
        Finset.sum_const_zero]
      rw [hanti (Sum.inr e0)]
      ring
    · simp only [Sum.elim_inr, hs', mul_zero, zero_mul, sub_zero, Finset.sum_const_zero]
      rcases lt_trichotomy e0 e1 with hlt | heq | hgt
      · rw [if_pos hlt, if_neg (not_lt.2 hlt.le)]
        ring
      · subst heq
        rw [if_neg (lt_irrefl _), hdiag]
        ring
      · rw [if_neg (not_lt.2 hgt.le), if_pos hgt, hanti (Sum.inr e0)]
        ring
  · intro f hf hfa hfb hfy
    have hfr : ∀ e, f (x (Sum.inr e)) = 0 := hfy
    have e1 : ∀ v, f v = ∑ i, f (x (Sum.inl i)) * l (Sum.inl i) v := by
      intro v
      rw [a3_expand p x hx l hlH hlx f hf v, Fintype.sum_sum_type]
      simp only [hfr, zero_mul, Finset.sum_const_zero, add_zero]
    have hA0 : ∀ k, ∑ i, f (x (Sum.inl i)) * A k i = 0 := by
      intro k
      have := e1 (a k)
      simp only [ha, Sum.elim_inl, hfa] at this
      exact this.symm
    have hB0 : ∀ k, ∑ i, f (x (Sum.inl i)) * B k i = 0 := by
      intro k
      have := e1 (b k)
      simp only [hb, Sum.elim_inl, hfb] at this
      exact this.symm
    have h0 := hnd2 (fun i => f (x (Sum.inl i))) (fun j => by
      simp only [hAB, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      calc _ = (∑ i, f (x (Sum.inl i)) * A k i) * B k j - (∑ i, f (x (Sum.inl i)) * B k i) * A k j := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = 0 := by rw [hA0, hB0]; ring)
    funext v
    rw [e1 v]
    apply Finset.sum_eq_zero
    intro i _
    rw [congrFun h0 i]
    simp
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
