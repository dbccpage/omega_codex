import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Lemmas

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V]

theorem a3_expand {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → V) (hx : a3_Free p x)
    (l : ι → V → ZMod p) (hlH : ∀ i, l i ∈ locallyConstantHomsZMod p V)
    (hlx : ∀ i j, l i (x j) = if i = j then 1 else 0) (f : V → ZMod p) (hf : f ∈ locallyConstantHomsZMod p V)
    (v : V) : f v = ∑ i, f (x i) * l i v := by
  have h1 : (∑ i, f (x i) • l i) ∈ locallyConstantHomsZMod p V :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hlH i)
  have h2 := a3_hom_uniq p x hx f _ hf h1 (fun j => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hlx, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true])
  have h3 := congrFun h2 v
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3

variable {h m : ℕ} (u : Fin h → V) (y : Fin (m + 1) → V)
  (hx : a3_Free p (Sum.elim u fun e : Fin m => y e.castSucc))
  (hsum : ∀ l, IsHom p (⊤ : Subgroup V) l → ∑ e, l (y e) = 0)
  (l : Fin h ⊕ Fin m → V → ZMod p) (hlH : ∀ i, l i ∈ locallyConstantHomsZMod p V)
  (hlx : ∀ i j, l i ((Sum.elim u fun e : Fin m => y e.castSucc) j) = if i = j then 1 else 0)
  (T : Fin h ⊕ Fin m → Fin h ⊕ Fin m → V → ZMod p) (hTlc : ∀ i j, IsLocallyConstant (T i j))
  (hTm : ∀ i j a b, T i j (a * b) = T i j a + T i j b + l i a * l j b)
  (hTx : ∀ i j k, T i j ((Sum.elim u fun e : Fin m => y e.castSucc) k) = 0)
  (hAb : a3_AbP p)

include hx hsum hAb in
theorem a3_w_H (f : V → ZMod p) (hf : f ∈ locallyConstantHomsZMod p V) : f (List.ofFn y).prod = 0 :=
  a3_ab_H p _ hx _ (fun l hl => by
    rw [a3_add_prod l (fun a b => hl.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _))]
    exact hsum l hl) hAb f hf

include hx hsum hAb in
theorem a3_y_last (f : V → ZMod p) (hf : f ∈ locallyConstantHomsZMod p V)
    (h0 : ∀ e : Fin m, f (y e.castSucc) = 0) : f (y (Fin.last m)) = 0 := by
  have := a3_w_H p u y hx hsum hAb f hf
  rw [a3_add_prod f hf.2, Fin.sum_univ_castSucc] at this
  simpa [h0] using this

include hx hsum hAb hlH hlx hTlc hTm hTx in
theorem a3_c_diag (i : Fin h ⊕ Fin m) : T i i (List.ofFn y).prod = 0 := by
  have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_finite p
  have h1 := a3_ab_comm p _ hx (List.ofFn y).prod (fun l hl => by
    rw [a3_add_prod l (fun a b => hl.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _))]
    exact hsum l hl) hAb (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_pgroup p)
    (a3_theta p (l i) (l i) (T i i) (hlH i).2 (hlH i).2 (hTm i i))
    (a3_theta_lc p _ _ _ _ _ _ (hlH i).1 (hlH i).1 (hTlc i i)) (fun j k => by
      simp only [a3_theta_apply, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_mul, hlx, hTx]
      ext <;> simp only <;> ring)
  rw [a3_theta_apply, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_one] at h1
  exact congrArg AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis.c h1

include hx hsum hAb hlH hTlc hTm in
theorem a3_c_anti (i j : Fin h ⊕ Fin m) :
    T i j (List.ofFn y).prod = - T j i (List.ofFn y).prod := by
  have hD : (fun v => T i j v + T j i v - l i v * l j v) ∈ locallyConstantHomsZMod p V := by
    refine ⟨((hTlc i j).add (hTlc j i)).sub ((hlH i).1.mul (hlH j).1), fun a b => ?_⟩
    simp only [hTm, (hlH i).2, (hlH j).2]
    ring
  have h1 := a3_w_H p u y hx hsum hAb _ hD
  have h2 := a3_w_H p u y hx hsum hAb _ (hlH i)
  simp only [h2, zero_mul, sub_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
