import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.DualFamilyExpansion

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_lc_sum {X κ : Type} [TopologicalSpace X] (s : Finset κ) (F : κ → X → ZMod p)
    (hF : ∀ k, IsLocallyConstant (F k)) : IsLocallyConstant fun v => ∑ k ∈ s, F k v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const (0 : ZMod p)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hF j).add ih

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
  (hAb : a3_AbP p)
  (hnd : ∀ l ∈ locallyConstantHomsZMod p V, (∀ e, l (y e) = 0) →
        (∀ l' ∈ locallyConstantHomsZMod p V, (∀ e, l' (y e) = 0) → HasHeisenbergMapKilling p y l l') → l = 0)

include hx hsum hAb hlH hlx hTlc hTm hTx hnd in
theorem eq_zero_of_sum_mul_cuspProd_eq_zero (a : Fin h → ZMod p)
    (ha : ∀ j, ∑ i, a i * T (Sum.inl i) (Sum.inl j) (List.ofFn y).prod = 0) : a = 0 := by
  classical
  set x : Fin h ⊕ Fin m → V := Sum.elim u fun e : Fin m => y e.castSucc with hxdef
  set w := (List.ofFn y).prod with hw
  let f : V → ZMod p := fun v => ∑ i, a i * l (Sum.inl i) v
  have hfH : f ∈ locallyConstantHomsZMod p V := by
    have : (∑ i, a i • l (Sum.inl i)) ∈ locallyConstantHomsZMod p V :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hlH _)
    convert this using 1
    ext v
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfx : ∀ i, f (x (Sum.inl i)) = a i := by
    intro i
    simp only [f, hlx, Sum.inl.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hfy : ∀ e : Fin m, f (y e.castSucc) = 0 := by
    intro e
    apply Finset.sum_eq_zero
    intro i _
    have : l (Sum.inl i) (y e.castSucc) = 0 := (hlx (Sum.inl i) (Sum.inr e)).trans (if_neg (by simp))
    rw [this, mul_zero]
  have hfall : ∀ e, f (y e) = 0 :=
    Fin.lastCases (a3_y_last p u y hx hsum hAb f hfH hfy) hfy
  have hf0 := hnd f hfH hfall (fun f' hf' hf'y => ?_)
  · funext i
    rw [← hfx i, hf0]
    rfl
  · let T' : V → ZMod p := fun v => ∑ i, ∑ j, a i * f' (x j) * T (Sum.inl i) j v
    have hT'm : ∀ c d, T' (c * d) = T' c + T' d + f c * f' d := by
      intro c d
      rw [a3_expand p x hx l hlH hlx f' hf' d]
      simp only [T', f, hTm, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hT'y : ∀ e : Fin m, T' (y e.castSucc) = 0 := by
      intro e
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have : T (Sum.inl i) j (y e.castSucc) = 0 := hTx _ _ (Sum.inr e)
      rw [this, mul_zero]
    have hw0 : T' w = 0 := by
      show ∑ i, ∑ j, a i * f' (x j) * T (Sum.inl i) j w = 0
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rcases j with j | e
      · calc _ = f' (x (Sum.inl j)) * ∑ i, a i * T (Sum.inl i) (Sum.inl j) w := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
          _ = 0 := by rw [ha j, mul_zero]
      · apply Finset.sum_eq_zero
        intro i _
        have : f' (x (Sum.inr e)) = 0 := hf'y _
        rw [this]
        ring
    have hw1 := a3_T_diff f f' T' hfH.2 hf'.2 hT'm y (fun _ => 1)
      (fun e => by rw [hfall, a3_add_one f hfH.2]) (fun e => by rw [hf'y, a3_add_one f' hf'.2])
    rw [← hw, hw0, List.ofFn_const, List.prod_replicate, one_pow, a3_T_one f f' T' hfH.2 hf'.2 hT'm,
      Fin.sum_univ_castSucc] at hw1
    simp only [hT'y, sub_zero, Finset.sum_const_zero, zero_add] at hw1
    refine ⟨T', ?_, hT'm, Fin.lastCases hw1.symm hT'y⟩
    apply a3_lc_sum
    intro i
    apply a3_lc_sum
    intro j
    exact (hTlc _ j).comp (fun t => a i * f' (x j) * t)
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
