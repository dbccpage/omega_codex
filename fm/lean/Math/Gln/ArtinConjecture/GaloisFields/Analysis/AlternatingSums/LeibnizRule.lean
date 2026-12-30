import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section
open scoped Topology
namespace ArtinGaloisProofs.t8inj

section Sum
variable {E M : Type} [AddCommGroup M]

def signedPermutationSum {ι : Type} [Fintype ι] [DecidableEq ι] (T : (ι → E) → M) (v : ι → E) : M :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • T (v ∘ σ)

theorem sgn_cyc {m : ℕ} (k : Fin (m + 1)) : ((Equiv.Perm.sign k.cycleRange.symm : ℤˣ) : ℤ) = (-1) ^ (k : ℕ) := by
  rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  simp

theorem alternatingSum_comp_perm {ι : Type} [Fintype ι] [DecidableEq ι] (T : (ι → E) → M) (τ : Equiv.Perm ι) (v : ι → E) :
    signedPermutationSum (fun w => T (w ∘ τ)) v = ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • signedPermutationSum T v := by
  unfold signedPermutationSum
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, map_mul, smul_smul, Units.val_mul, mul_left_comm, Int.units_coe_mul_self, mul_one]
  rfl

theorem alternatingSum_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (T : (ι → E) → M)
    (e : ι ≃ κ) (v : κ → E) : signedPermutationSum (fun w => T (w ∘ e)) v = signedPermutationSum T (v ∘ e) := by
  refine Fintype.sum_equiv e.symm.permCongr _ _ fun σ => ?_
  rw [Equiv.Perm.sign_permCongr]
  refine congrArg _ (congrArg T (funext fun a => ?_))
  simp [Equiv.permCongr_apply]

theorem alternatingSum_perm_arg {ι : Type} [Fintype ι] [DecidableEq ι] (T : (ι → E) → M) (τ : Equiv.Perm ι) (v : ι → E) :
    signedPermutationSum T (v ∘ τ) = ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • signedPermutationSum T v :=
  (alternatingSum_reindex T τ v).symm.trans (alternatingSum_comp_perm T τ v)

theorem alternatingSum_succ {m : ℕ} (T : (Fin (m + 1) → E) → M) (v : Fin (m + 1) → E) :
    signedPermutationSum T v = ∑ k : Fin (m + 1), ((-1 : ℤ) ^ (k : ℕ)) • signedPermutationSum (fun w => T (Fin.cons (v k) w)) (Fin.removeNth k v) := by
  simp only [signedPermutationSum, Finset.smul_sum, ← Finset.sum_product']
  symm
  refine Fintype.sum_bijective (fun q : Fin (m + 1) × Equiv.Perm (Fin m) =>
    q.1.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, q.2)) ?_ _ _ fun q => ?_
  · refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab => ?_, ?_⟩
    · have h0 := congrArg (fun π : Equiv.Perm (Fin (m + 1)) => π 0) hab
      simp [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_symm_zero] at h0
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h0
      subst h0
      have := Equiv.Perm.decomposeFin.symm.injective (mul_left_cancel hab)
      simpa using this
    · simp [Fintype.card_perm, Nat.factorial_succ]
  · rw [smul_smul, map_mul, Units.val_mul, sgn_cyc]
    congr 1
    · simp
    · refine congrArg T (funext fun a => Fin.cases ?_ (fun c => ?_) a)
      · simp [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_symm_zero]
      · simp [Equiv.Perm.decomposeFin_symm_apply_succ, Fin.cycleRange_symm_succ, Fin.removeNth]

theorem alternatingSum_add {ι : Type} [Fintype ι] [DecidableEq ι] (S T : (ι → E) → M) (v : ι → E) :
    signedPermutationSum (fun w => S w + T w) v = signedPermutationSum S v + signedPermutationSum T v := by
  simp [signedPermutationSum, smul_add, Finset.sum_add_distrib]

theorem alternatingSum_sum {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] (T : L → (ι → E) → M) (v : ι → E) :
    signedPermutationSum (fun w => ∑ l, T l w) v = ∑ l, signedPermutationSum (T l) v := by
  simp [signedPermutationSum, Finset.smul_sum]
  exact Finset.sum_comm

theorem alternatingSum_zsmul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℤ) (T : (ι → E) → M) (v : ι → E) :
    signedPermutationSum (fun w => c • T w) v = c • signedPermutationSum T v := by
  simp [signedPermutationSum, Finset.smul_sum, smul_comm c]

def extendPermLeft {a : ℕ} (τ : Equiv.Perm (Fin a)) (b : ℕ) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongr (τ.sumCongr (1 : Equiv.Perm (Fin b)))

def extendPermRight (a : ℕ) {b : ℕ} (τ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongr ((1 : Equiv.Perm (Fin a)).sumCongr τ)

theorem extendPermLeft_castAdd {a : ℕ} (τ : Equiv.Perm (Fin a)) (b : ℕ) (k : Fin a) :
    extendPermLeft τ b (Fin.castAdd b k) = Fin.castAdd b (τ k) := by
  simp [extendPermLeft, Equiv.permCongr_apply]
theorem extendPermLeft_natAdd {a : ℕ} (τ : Equiv.Perm (Fin a)) (b : ℕ) (k : Fin b) :
    extendPermLeft τ b (Fin.natAdd a k) = Fin.natAdd a k := by
  simp [extendPermLeft, Equiv.permCongr_apply]
theorem extendPermRight_castAdd (a : ℕ) {b : ℕ} (τ : Equiv.Perm (Fin b)) (k : Fin a) :
    extendPermRight a τ (Fin.castAdd b k) = Fin.castAdd b k := by
  simp [extendPermRight, Equiv.permCongr_apply]
theorem extendPermRight_natAdd (a : ℕ) {b : ℕ} (τ : Equiv.Perm (Fin b)) (k : Fin b) :
    extendPermRight a τ (Fin.natAdd a k) = Fin.natAdd a (τ k) := by
  simp [extendPermRight, Equiv.permCongr_apply]
theorem sign_extendPermLeft {a : ℕ} (τ : Equiv.Perm (Fin a)) (b : ℕ) : Equiv.Perm.sign (extendPermLeft τ b) = Equiv.Perm.sign τ := by
  simp [extendPermLeft, Equiv.Perm.sign_sumCongr]
theorem sign_extendPermRight (a : ℕ) {b : ℕ} (τ : Equiv.Perm (Fin b)) : Equiv.Perm.sign (extendPermRight a τ) = Equiv.Perm.sign τ := by
  simp [extendPermRight, Equiv.Perm.sign_sumCongr]

theorem sgn_cancel {m : ℕ} (k : Fin (m + 1)) (z : M) : ((-1 : ℤ) ^ (k : ℕ)) • ((-1 : ℤ) ^ (k : ℕ)) • z = z := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Sum

section Alt
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def pr {i j : ℕ} (P : F →L[ℝ] G →L[ℝ] ℂ) (α : E [⋀^Fin i]→L[ℝ] F) (β : E [⋀^Fin j]→L[ℝ] G) (w : Fin (i + j) → E) : ℂ :=
  P (α (w ∘ Fin.castAdd j)) (β (w ∘ Fin.natAdd i))

theorem block_left {i j : ℕ} (P : F →L[ℝ] G →L[ℝ] ℂ) (L : E →L[ℝ] E [⋀^Fin i]→L[ℝ] F) (β : E [⋀^Fin j]→L[ℝ] G)
    (v : Fin (i + 1 + j) → E) :
    signedPermutationSum (pr P (ContinuousAlternatingMap.alternatizeUncurryFin L) β) v = (i + 1) •
      signedPermutationSum (fun w : Fin (i + 1 + j) → E => P (L (w (Fin.castAdd j 0)) (w ∘ Fin.castAdd j ∘ Fin.succ))
        (β (w ∘ Fin.natAdd (i + 1)))) v := by
  set R := fun w : Fin (i + 1 + j) → E => P (L (w (Fin.castAdd j 0)) (w ∘ Fin.castAdd j ∘ Fin.succ))
        (β (w ∘ Fin.natAdd (i + 1))) with hR
  have e : pr P (ContinuousAlternatingMap.alternatizeUncurryFin L) β =
      fun w => ∑ l : Fin (i + 1), ((-1 : ℤ) ^ (l : ℕ)) • R (w ∘ extendPermLeft l.cycleRange.symm j) := by
    funext w
    rw [pr, ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, ContinuousLinearMap.smul_apply, hR]
    refine congrArg _ (congrArg₂ (fun a b => P a b) ?_ (congrArg β (funext fun k => ?_)))
    · congr 1
      · simp [extendPermLeft_castAdd, Fin.cycleRange_symm_zero]
      · funext k
        simp [extendPermLeft_castAdd, Fin.cycleRange_symm_succ, Fin.removeNth]
    · simp [extendPermLeft_natAdd]
  rw [e, alternatingSum_sum]
  simp_rw [alternatingSum_zsmul, alternatingSum_comp_perm, sign_extendPermLeft, sgn_cyc, sgn_cancel]
  simp

theorem block_right {i j : ℕ} (P : F →L[ℝ] G →L[ℝ] ℂ) (α : E [⋀^Fin i]→L[ℝ] F) (M : E →L[ℝ] E [⋀^Fin j]→L[ℝ] G)
    (v : Fin (i + (j + 1)) → E) :
    signedPermutationSum (pr P α (ContinuousAlternatingMap.alternatizeUncurryFin M)) v = (j + 1) •
      signedPermutationSum (fun w : Fin (i + (j + 1)) → E => P (α (w ∘ Fin.castAdd (j + 1)))
        (M (w (Fin.natAdd i 0)) (w ∘ Fin.natAdd i ∘ Fin.succ))) v := by
  set R := fun w : Fin (i + (j + 1)) → E => P (α (w ∘ Fin.castAdd (j + 1)))
        (M (w (Fin.natAdd i 0)) (w ∘ Fin.natAdd i ∘ Fin.succ)) with hR
  have e : pr P α (ContinuousAlternatingMap.alternatizeUncurryFin M) =
      fun w => ∑ l : Fin (j + 1), ((-1 : ℤ) ^ (l : ℕ)) • R (w ∘ extendPermRight i l.cycleRange.symm) := by
    funext w
    rw [pr, ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, hR]
    refine congrArg _ (congrArg₂ (fun a b => P a b) (congrArg α (funext fun k => ?_)) ?_)
    · simp [extendPermRight_castAdd]
    · congr 1
      · simp [extendPermRight_natAdd, Fin.cycleRange_symm_zero]
      · funext k
        simp [extendPermRight_natAdd, Fin.cycleRange_symm_succ, Fin.removeNth]
  rw [e, alternatingSum_sum]
  simp_rw [alternatingSum_zsmul, alternatingSum_comp_perm, sign_extendPermRight, sgn_cyc, sgn_cancel]
  simp

theorem signedPermutationSum_prod_zero_left {i j : ℕ} (P : F →L[ℝ] G →L[ℝ] ℂ) (β : E [⋀^Fin j]→L[ℝ] G) (v : Fin (i + j) → E) :
    signedPermutationSum (pr P (0 : E [⋀^Fin i]→L[ℝ] F) β) v = 0 := by
  simp [signedPermutationSum, pr]

theorem signedPermutationSum_prod_zero_right {i j : ℕ} (P : F →L[ℝ] G →L[ℝ] ℂ) (α : E [⋀^Fin i]→L[ℝ] F) (v : Fin (i + j) → E) :
    signedPermutationSum (pr P α (0 : E [⋀^Fin j]→L[ℝ] G)) v = 0 := by
  simp [signedPermutationSum, pr]

theorem fderiv_alternatingSum_product {i j : ℕ} (P : F →L[ℝ] G →L[ℝ] ℂ) {f : E → E [⋀^Fin i]→L[ℝ] F} {g : E → E [⋀^Fin j]→L[ℝ] G}
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : Fin (i + j) → E) (h : E) :
    fderiv ℝ (fun y => signedPermutationSum (pr P (f y) (g y)) v) x h =
      signedPermutationSum (fun w => pr P (fderiv ℝ f x h) (g x) w + pr P (f x) (fderiv ℝ g x h) w) v := by
  have hd : ∀ w : Fin (i + j) → E, HasFDerivAt (fun y => pr P (f y) (g y) w) _ x := fun w =>
    P.hasFDerivAt_of_bilinear
      ((ContinuousAlternatingMap.apply ℝ E F (w ∘ Fin.castAdd j)).hasFDerivAt.comp x hf.hasFDerivAt)
      ((ContinuousAlternatingMap.apply ℝ E G (w ∘ Fin.natAdd i)).hasFDerivAt.comp x hg.hasFDerivAt)
  simp only [signedPermutationSum]
  have hs : HasFDerivAt (fun y => ∑ σ : Equiv.Perm (Fin (i + j)),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • pr P (f y) (g y) (v ∘ σ)) _ x :=
    HasFDerivAt.fun_sum fun (σ : Equiv.Perm (Fin (i + j))) _ =>
      (hd (v ∘ σ)).fun_const_smul ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  rw [hs.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  simp [pr, add_comm]

theorem leibniz {i j : ℕ} (P : F →L[ℝ] G →L[ℝ] ℂ) {f : E → E [⋀^Fin i]→L[ℝ] F} {g : E → E [⋀^Fin j]→L[ℝ] G}
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : Fin (i + j + 1) → E) :
    (i + 1) * (j + 1) * (∑ k : Fin (i + j + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        fderiv ℝ (fun y => signedPermutationSum (pr P (f y) (g y)) (Fin.removeNth k v)) x (v k)) =
      (j + 1) * signedPermutationSum (pr P (extDeriv f x) (g x)) (v ∘ finCongr (by omega)) +
      (i + 1) * ((-1) ^ i * signedPermutationSum (pr P (f x) (extDeriv g x)) (v ∘ finCongr (by omega))) := by
  set L := fderiv ℝ f x
  set M := fderiv ℝ g x
  have hb1 := block_left P L (g x) (v ∘ finCongr (by omega : i + 1 + j = i + j + 1))
  have hb2 := block_right P (f x) M (v ∘ finCongr (by omega : i + (j + 1) = i + j + 1))
  rw [show extDeriv f x = ContinuousAlternatingMap.alternatizeUncurryFin L from rfl,
    show extDeriv g x = ContinuousAlternatingMap.alternatizeUncurryFin M from rfl, hb1, hb2]
  simp only [fderiv_alternatingSum_product P hf hg, alternatingSum_add, smul_add, Finset.sum_add_distrib]
  have a1 := alternatingSum_succ (fun w : Fin (i + j + 1) → E => pr P (L (w 0)) (g x) (Fin.tail w)) v
  have a2 := alternatingSum_succ (fun w : Fin (i + j + 1) → E => pr P (f x) (M (w 0)) (Fin.tail w)) v
  simp only [Fin.cons_zero, Fin.tail_cons] at a1 a2
  rw [← a1, ← a2]
  set e : Fin (i + 1 + j) ≃ Fin (i + j + 1) := finCongr (by omega) with he
  set c : Fin (i + (j + 1)) := ⟨i, by omega⟩ with hc
  set e2 : Fin (i + (j + 1)) ≃ Fin (i + j + 1) := finCongr (by omega) with he2
  have b1 : (fun w : Fin (i + j + 1) → E => pr P (L (w 0)) (g x) (Fin.tail w)) =
      fun w => (fun u : Fin (i + 1 + j) → E => P (L (u (Fin.castAdd j 0)) (u ∘ Fin.castAdd j ∘ Fin.succ))
        (g x (u ∘ Fin.natAdd (i + 1)))) (w ∘ e) := by
    funext w
    refine congrArg₂ (fun a b => P a b) ?_ (congrArg (g x) (funext fun k => congrArg w (Fin.ext ?_)))
    · refine congrArg₂ (fun a b => L a b) (congrArg w (Fin.ext ?_)) (funext fun k => congrArg w (Fin.ext ?_))
      · simp [he]
      · simp [he]
    · simp [he]; omega
  have b2 : (fun w : Fin (i + j + 1) → E => pr P (f x) (M (w 0)) (Fin.tail w)) =
      fun w => (fun u : Fin (i + (j + 1)) → E => P (f x (u ∘ Fin.castAdd (j + 1)))
        (M (u (Fin.natAdd i 0)) (u ∘ Fin.natAdd i ∘ Fin.succ))) (w ∘ (c.cycleRange.trans e2)) := by
    funext w
    refine congrArg₂ (fun a b => P a b) (congrArg (f x) (funext fun k => congrArg w (Fin.ext ?_)))
      (congrArg₂ (fun a b => M a b) (congrArg w (Fin.ext ?_)) (funext fun k => congrArg w (Fin.ext ?_)))
    · have h : Fin.castAdd (j + 1) k < c := by simp [hc, Fin.lt_def]
      simp [he2, Fin.coe_cycleRange_of_lt h]
    · have h : Fin.natAdd i (0 : Fin (j + 1)) = c := by ext; simp [hc]
      simp [he2, h, Fin.cycleRange_self]
    · have h : c < Fin.natAdd i k.succ := by simp [hc, Fin.lt_def]
      simp [he2, Fin.cycleRange_of_gt h]
      omega
  rw [b1, b2]
  rw [alternatingSum_reindex (fun u : Fin (i + 1 + j) → E => P (L (u (Fin.castAdd j 0)) (u ∘ Fin.castAdd j ∘ Fin.succ))
        (g x (u ∘ Fin.natAdd (i + 1)))) e v,
    alternatingSum_reindex (fun u : Fin (i + (j + 1)) → E => P (f x (u ∘ Fin.castAdd (j + 1)))
        (M (u (Fin.natAdd i 0)) (u ∘ Fin.natAdd i ∘ Fin.succ))) (c.cycleRange.trans e2) v]
  rw [Equiv.coe_trans, ← Function.comp_assoc, alternatingSum_perm_arg, Fin.sign_cycleRange]
  simp only [nsmul_eq_mul, zsmul_eq_mul]
  push_cast
  simp only [hc]
  ring

end Alt
end ArtinGaloisProofs.t8inj
