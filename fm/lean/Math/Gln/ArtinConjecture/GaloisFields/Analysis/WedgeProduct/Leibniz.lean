import Gln.ArtinConjecture.GaloisFields.Analysis.WedgeProduct.Basic
set_option autoImplicit false
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.WedgeExtDeriv

variable {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem extDeriv_eval {n : ℕ} (om : E → E [⋀^Fin n]→L[ℝ] F) (x : E) (v : Fin (n + 1) → E) :
    extDeriv om x v = ∑ i : Fin (n + 1), ((-1 : ℝ) ^ i.val) • fderiv ℝ om x (v i) (Fin.removeNth i v) := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Int.cast_smul_eq_zsmul ℝ]
  norm_num

variable (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ}

theorem left_eq (A : E →L[ℝ] E [⋀^Fin p]→L[ℝ] V) (a : E [⋀^Fin (p + 1)]→L[ℝ] V) (c : E [⋀^Fin r]→L[ℝ] W)
    (ha : ∀ v, a v = ∑ j : Fin (p + 1), ((-1 : ℝ) ^ j.val) • A (v j) (Fin.removeNth j v))
    (w : Fin (p + r + 1) → E) :
    ∑ i : Fin (p + r + 1), ((-1 : ℝ) ^ i.val) • ArtinGalois.StokesWedgeAlexanderWhitney.gw B (A (w i)) c (Fin.removeNth i w) =
      ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c (w ∘ Fin.cast (Nat.add_right_comm p 1 r)) := by
  let e : Fin (p + 1) ⊕ Fin r ≃ Fin (p + r + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_right_comm p 1 r))
  let H : (Fin (p + r + 1) → E) → F := fun v =>
    B (A (v 0) fun i => v (Fin.castAdd r i).succ) (c fun i => v (Fin.natAdd p i).succ)
  let π : Fin (p + 1) → Equiv.Perm (Fin (p + r + 1)) := fun j =>
    e.permCongr (Equiv.sumCongr (Fin.cycleRange j).symm (Equiv.refl _))
  have hπl : ∀ j i, π j (e (.inl i)) = e (.inl ((Fin.cycleRange j).symm i)) := fun j i => by simp [π]
  have hπr : ∀ j i, π j (e (.inr i)) = e (.inr i) := fun j i => by simp [π]
  have he0 : (0 : Fin (p + r + 1)) = e (.inl 0) := by ext; simp [e]
  have hel : ∀ i, (Fin.castAdd r i).succ = e (.inl i.succ) := fun i => by ext; simp [e]
  have her : ∀ i, (Fin.natAdd p i).succ = e (.inr i) := fun i => by ext; simp [e]; omega
  have hK : ∀ u : Fin (p + r + 1) → E, B (a fun i => u (e (.inl i))) (c fun i => u (e (.inr i))) =
      ∑ j : Fin (p + 1), ((-1 : ℝ) ^ j.val) • H (fun i => u (π j i)) := by
    intro u
    simp only [ha, map_sum, map_smul, sum_apply, smul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [H, he0, hel, her, hπl, hπr, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
    rfl
  have hs : ∀ j : Fin (p + 1), ((Equiv.Perm.sign (π j) : ℤ) : ℝ) = (-1 : ℝ) ^ j.val := fun j => by
    simp [π, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Fin.sign_cycleRange]
  have h1 := alt_equiv (finCongr (Nat.add_right_comm p 1 r))
    (fun u : Fin (p + 1 + r) → E => B (a fun i => u (Fin.castAdd r i)) (c fun i => u (Fin.natAdd (p + 1) i))) w
  have h2 : Alt (fun u => B (a fun i => u (e (.inl i))) (c fun i => u (e (.inr i)))) w =
      (p + 1 : ℝ) • Alt H w := by
    simp only [hK]
    rw [alt_sum (fun j : Fin (p + 1) => (-1 : ℝ) ^ j.val) (fun j u => H (fun i => u (π j i))) w]
    simp only [alt_perm, hs, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have h3 : ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c (w ∘ Fin.cast (Nat.add_right_comm p 1 r)) =
      (((p + 1).factorial * r.factorial : ℕ) : ℝ)⁻¹ • ((p + 1 : ℝ) • Alt H w) := by
    rw [wedge_eq_smul_alternatization, ← h2]
    exact congrArg _ h1
  rw [h3, alt_succ H w]
  simp only [wedge_eq_smul_alternatization, smul_smul, Finset.smul_sum, H, Fin.cons_zero, Fin.cons_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem right_eq (a : E [⋀^Fin p]→L[ℝ] V) (C : E →L[ℝ] E [⋀^Fin r]→L[ℝ] W) (c : E [⋀^Fin (r + 1)]→L[ℝ] W)
    (hc : ∀ v, c v = ∑ j : Fin (r + 1), ((-1 : ℝ) ^ j.val) • C (v j) (Fin.removeNth j v))
    (w : Fin (p + r + 1) → E) :
    ∑ i : Fin (p + r + 1), ((-1 : ℝ) ^ i.val) • ArtinGalois.StokesWedgeAlexanderWhitney.gw B a (C (w i)) (Fin.removeNth i w) =
      ((-1 : ℝ) ^ p) • ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c (w ∘ Fin.cast (Nat.add_assoc p r 1).symm) := by
  let e : Fin p ⊕ Fin (r + 1) ≃ Fin (p + r + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_assoc p r 1).symm)
  let H : (Fin (p + r + 1) → E) → F := fun v =>
    B (a fun i => v (Fin.castAdd r i).succ) (C (v 0) fun i => v (Fin.natAdd p i).succ)
  let P : Fin (p + r + 1) := ⟨p, by omega⟩
  let π : Fin (r + 1) → Equiv.Perm (Fin (p + r + 1)) := fun j =>
    e.permCongr (Equiv.sumCongr (Equiv.refl _) (Fin.cycleRange j).symm) * (Fin.cycleRange P).symm
  have he0 : P = e (.inr 0) := by ext; simp [e, P]
  have hel : ∀ i, P.succAbove (Fin.castAdd r i) = e (.inl i) := fun i => by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, P])]
    ext; simp [e]
  have her : ∀ i, P.succAbove (Fin.natAdd p i) = e (.inr i.succ) := fun i => by
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, P])]
    ext; simp [e]; omega
  have hπ0 : ∀ j, π j 0 = e (.inr j) := fun j => by
    simp [π, he0, Fin.cycleRange_symm_zero]
  have hπl : ∀ j i, π j (Fin.castAdd r i).succ = e (.inl i) := fun j i => by
    simp [π, Fin.cycleRange_symm_succ, hel]
  have hπr : ∀ j i, π j (Fin.natAdd p i).succ = e (.inr (j.succAbove i)) := fun j i => by
    simp [π, Fin.cycleRange_symm_succ, her]
  have hK : ∀ u : Fin (p + r + 1) → E, B (a fun i => u (e (.inl i))) (c fun i => u (e (.inr i))) =
      ∑ j : Fin (r + 1), ((-1 : ℝ) ^ j.val) • H (fun i => u (π j i)) := by
    intro u
    simp only [hc, map_sum, map_smul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [H, hπ0, hπl, hπr]
    rfl
  have hs : ∀ j : Fin (r + 1), ((Equiv.Perm.sign (π j) : ℤ) : ℝ) = (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ p := fun j => by
    simp [π, P, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Fin.sign_cycleRange]
  have h1 := alt_equiv (finCongr (Nat.add_assoc p r 1).symm)
    (fun u : Fin (p + (r + 1)) → E => B (a fun i => u (Fin.castAdd (r + 1) i)) (c fun i => u (Fin.natAdd p i))) w
  have h2 : Alt (fun u => B (a fun i => u (e (.inl i))) (c fun i => u (e (.inr i)))) w =
      ((-1 : ℝ) ^ p * (r + 1)) • Alt H w := by
    simp only [hK]
    rw [alt_sum (fun j : Fin (r + 1) => (-1 : ℝ) ^ j.val) (fun j u => H (fun i => u (π j i))) w]
    simp only [alt_perm, hs, smul_smul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]
  have h3 : ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c (w ∘ Fin.cast (Nat.add_assoc p r 1).symm) =
      ((p.factorial * (r + 1).factorial : ℕ) : ℝ)⁻¹ • (((-1 : ℝ) ^ p * (r + 1)) • Alt H w) := by
    rw [wedge_eq_smul_alternatization, ← h2]
    exact congrArg _ h1
  rw [h3, alt_succ H w]
  simp only [wedge_eq_smul_alternatization, smul_smul, Finset.smul_sum, H, Fin.cons_zero, Fin.cons_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rcases neg_one_pow_eq_or ℝ p with h | h <;> rw [h] <;> field_simp

theorem bil_contDiffOn {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Φ : X →L[ℝ] Y →L[ℝ] Z) {s : Set E}
    {α : E → X} {γ : E → Y} (hα : ContDiffOn ℝ ∞ α s) (hγ : ContDiffOn ℝ ∞ γ s) :
    ContDiffOn ℝ ∞ (fun x => Φ (α x) (γ x)) s :=
  (Φ.isBoundedBilinearMap.contDiff).comp_contDiffOn (hα.prodMk hγ)

theorem bil_fderiv {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Φ : X →L[ℝ] Y →L[ℝ] Z) {x : E}
    {α : E → X} {γ : E → Y} (ha : DifferentiableAt ℝ α x) (hg : DifferentiableAt ℝ γ x) (v : E) :
    fderiv ℝ (fun x => Φ (α x) (γ x)) x v = Φ (fderiv ℝ α x v) (γ x) + Φ (α x) (fderiv ℝ γ x v) := by
  rw [(Φ.hasFDerivAt_of_bilinear ha.hasFDerivAt hg.hasFDerivAt).fderiv]
  simp [add_comm]

end ArtinGaloisProofs.WedgeExtDeriv

set_option maxHeartbeats 800000 in
theorem ArtinGalois.StokesWedgeAlexanderWhitney.wedgeLeibnizRule_holds : ArtinGalois.StokesWedgeAlexanderWhitney.WedgeLeibnizRule := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.WedgeLeibnizRule
  intro E V W F _ _ _ _ _ _ _ _ _ B p r s hs α γ hα hγ
  refine ⟨fun x => ArtinGaloisProofs.WedgeExtDeriv.wedge B p r (α x) (γ x), ArtinGaloisProofs.WedgeExtDeriv.bil_contDiffOn _ hα hγ,
    fun x w => ArtinGaloisProofs.WedgeExtDeriv.wedge_apply B _ _ w, ?_⟩
  intro x hx w
  have ha : DifferentiableAt ℝ α x := (hα.differentiableOn (by simp)).differentiableAt (hs.mem_nhds hx)
  have hg : DifferentiableAt ℝ γ x := (hγ.differentiableOn (by simp)).differentiableAt (hs.mem_nhds hx)
  rw [ArtinGaloisProofs.WedgeExtDeriv.extDeriv_eval,
    ← ArtinGaloisProofs.WedgeExtDeriv.left_eq B (fderiv ℝ α x) _ (γ x) (ArtinGaloisProofs.WedgeExtDeriv.extDeriv_eval α x) w,
    ← ArtinGaloisProofs.WedgeExtDeriv.right_eq B (α x) (fderiv ℝ γ x) _ (ArtinGaloisProofs.WedgeExtDeriv.extDeriv_eval γ x) w,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ArtinGaloisProofs.WedgeExtDeriv.bil_fderiv (ArtinGaloisProofs.WedgeExtDeriv.wedge B p r) ha hg (w i), ← smul_add, ContinuousAlternatingMap.add_apply,
    ArtinGaloisProofs.WedgeExtDeriv.wedge_apply, ArtinGaloisProofs.WedgeExtDeriv.wedge_apply]
