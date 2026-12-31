import Gln.ArtinConjecture.AllFieldsProofs.RankOne.LaplaceSumSmithForm.ShuffleSum
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LaplaceSumSmithForm
open ArtinAllFieldsProofs.RankOneLaplace

theorem swap_lt_of_ne_right {n : ℕ} (i j x y : Fin n) (hj : (j : ℕ) = i + 1) (hxy : x < y) (hx : x ≠ j) (hy : y ≠ j) :
    Equiv.swap i j x < Equiv.swap i j y := by
  rw [Fin.lt_def] at hxy ⊢
  have hx' : (x : ℕ) ≠ j := fun e => hx (Fin.ext e)
  have hy' : (y : ℕ) ≠ j := fun e => hy (Fin.ext e)
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

theorem swap_lt_of_ne_left {n : ℕ} (i j x y : Fin n) (hj : (j : ℕ) = i + 1) (hxy : x < y) (hx : x ≠ i) (hy : y ≠ i) :
    Equiv.swap i j x < Equiv.swap i j y := by
  rw [Fin.lt_def] at hxy ⊢
  have hx' : (x : ℕ) ≠ i := fun e => hx (Fin.ext e)
  have hy' : (y : ℕ) ≠ i := fun e => hy (Fin.ext e)
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

theorem lapSign_swap {h : ℕ} (I : Finset (Fin (2 * h))) (i j : Fin (2 * h)) (hj : (j : ℕ) = i + 1) (hi : i ∈ I)
    (hjI : j ∉ I) : lapSign (I.map (Equiv.swap i j).toEmbedding) = - lapSign I := by
  unfold lapSign
  have e : ∑ x ∈ I.map (Equiv.swap i j).toEmbedding, (x : ℕ) = ∑ x ∈ I, (x : ℕ) + 1 := by
    rw [Finset.sum_map, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
    simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    have : ∑ x ∈ I.erase i, ((Equiv.swap i j x : Fin (2 * h)) : ℕ) = ∑ x ∈ I.erase i, (x : ℕ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x ≠ i := Finset.ne_of_mem_erase hx
      have hx2 : x ≠ j := fun e => hjI (e ▸ Finset.mem_of_mem_erase hx)
      rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    rw [this]
    omega
  rw [e, show ∑ x ∈ I, (x : ℕ) + 1 + ∑ k ∈ Finset.range h, k = (∑ x ∈ I, (x : ℕ) + ∑ k ∈ Finset.range h, k) + 1 by ring,
    pow_succ]
  ring

section Lap
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {h : ℕ}

def swapSub (i j : Fin (2 * h)) (I : Sub h) : Sub h :=
  ⟨I.1.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map, I.2]⟩

theorem mem_swapSub (i j : Fin (2 * h)) (I : Sub h) (k : Fin (2 * h)) :
    k ∈ (swapSub i j I).1 ↔ Equiv.swap i j k ∈ I.1 := by
  simp [swapSub, Finset.mem_map_equiv, Equiv.symm_swap]

theorem swapSub_swapSub (i j : Fin (2 * h)) (I : Sub h) : swapSub i j (swapSub i j I) = I := by
  apply Subtype.ext
  ext k
  rw [mem_swapSub, mem_swapSub, Equiv.swap_apply_self]

variable (X : M [⋀^(Fin h × Unit)]→ₗ[A] A) (v : Fin (2 * h) → (Fin h → A) × M)

theorem laplaceTerm_eq_zero_of_both_mem (I : Sub h) {i j : Fin (2 * h)} (hij : i ≠ j) (hv : v i = v j) (hi : i ∈ I.1) (hj : j ∈ I.1) :
    laplaceTerm X v I = 0 := by
  obtain ⟨r, hr⟩ := exists_emb I hi
  obtain ⟨s, hs⟩ := exists_emb I hj
  have hrs : r ≠ s := by rintro rfl; exact hij (hr.symm.trans hs)
  have : (Matrix.of fun r c => (v (emb I r)).1 c).det = 0 :=
    Matrix.det_zero_of_row_eq hrs (by funext c; simp only [Matrix.of_apply, hr, hs, hv])
  simp only [laplaceTerm, this, mul_zero, zero_mul]

theorem laplaceTerm_eq_zero_of_both_notMem (I : Sub h) {i j : Fin (2 * h)} (hij : i ≠ j) (hv : v i = v j) (hi : i ∉ I.1) (hj : j ∉ I.1) :
    laplaceTerm X v I = 0 := by
  obtain ⟨r, hr⟩ := exists_complementEmbedding_eq I hi
  obtain ⟨s, hs⟩ := exists_complementEmbedding_eq I hj
  have hrs : (r, ()) ≠ (s, ()) := by
    intro e; apply hij; rw [← hr, ← hs]; exact congrArg (complementRowEmbedding I) (congrArg Prod.fst e)
  have : X (fun i => (v (complementRowEmbedding I i.1)).2) = 0 :=
    X.map_eq_zero_of_eq _ (i := (r, ())) (j := (s, ())) (by simp only [hr, hs, hv]) hrs
  simp only [laplaceTerm, this, mul_zero]

theorem laplaceTerm_swap_eq_neg (I : Sub h) {i j : Fin (2 * h)} (hj : (j : ℕ) = i + 1) (hv : v i = v j) (hi : i ∈ I.1)
    (hjI : j ∉ I.1) : laplaceTerm X v (swapSub i j I) = - laplaceTerm X v I := by
  have hσv : ∀ k, v (Equiv.swap i j k) = v k := by
    intro k
    rcases eq_or_ne k i with rfl | h1
    · rw [Equiv.swap_apply_left, hv]
    rcases eq_or_ne k j with rfl | h2
    · rw [Equiv.swap_apply_right, hv]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have e1 : emb (swapSub i j I) = Equiv.swap i j ∘ emb I := by
    symm
    apply Finset.orderEmbOfFin_unique
    · intro x
      rw [Function.comp_apply, mem_swapSub, Equiv.swap_apply_self]
      exact emb_mem I x
    · intro a b hab
      exact swap_lt_of_ne_right i j _ _ hj ((I.1.orderEmbOfFin I.2).strictMono hab)
        (fun e => hjI (e ▸ emb_mem I a)) (fun e => hjI (e ▸ emb_mem I b))
  have e2 : complementRowEmbedding (swapSub i j I) = Equiv.swap i j ∘ complementRowEmbedding I := by
    symm
    apply Finset.orderEmbOfFin_unique
    · intro x
      rw [Function.comp_apply, Finset.mem_compl, mem_swapSub, Equiv.swap_apply_self]
      exact complementEmbedding_not_mem I x
    · intro a b hab
      exact swap_lt_of_ne_left i j _ _ hj ((I.1ᶜ.orderEmbOfFin (card_compl_half I)).strictMono hab)
        (fun e => complementEmbedding_not_mem I a (e ▸ hi)) (fun e => complementEmbedding_not_mem I b (e ▸ hi))
  have d1 : (Matrix.of fun r c => (v (emb (swapSub i j I) r)).1 c) = Matrix.of fun r c => (v (emb I r)).1 c := by
    ext r c
    simp only [Matrix.of_apply]
    rw [congrFun e1 r, Function.comp_apply, hσv]
  have x1 : (fun i' : Fin h × Unit => (v (complementRowEmbedding (swapSub i j I) i'.1)).2) = fun i' => (v (complementRowEmbedding I i'.1)).2 := by
    funext i'
    rw [congrFun e2 i'.1, Function.comp_apply, hσv]
  have s1 : lapSign (swapSub i j I).1 = - lapSign I.1 := lapSign_swap I.1 i j hj hi hjI
  simp only [laplaceTerm, d1, x1, s1]
  push_cast
  ring

theorem laplaceShuffleSum_eq_zero_of_adjacent_eq (i j : Fin (2 * h)) (hj : (j : ℕ) = i + 1) (hv : v i = v j) : laplaceShuffleSum X v = 0 := by
  classical
  have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
  have mi : ∀ I : Sub h, i ∈ (swapSub i j I).1 ↔ j ∈ I.1 := by
    intro I; rw [mem_swapSub, Equiv.swap_apply_left]
  have mj : ∀ I : Sub h, j ∈ (swapSub i j I).1 ↔ i ∈ I.1 := by
    intro I; rw [mem_swapSub, Equiv.swap_apply_right]
  unfold laplaceShuffleSum
  refine Finset.sum_involution (fun I _ => swapSub i j I) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun I _ => swapSub_swapSub i j I)
  · intro I _
    by_cases hi : i ∈ I.1 <;> by_cases hjI : j ∈ I.1
    · rw [laplaceTerm_eq_zero_of_both_mem X v I hij hv hi hjI, laplaceTerm_eq_zero_of_both_mem X v _ hij hv ((mi I).mpr hjI) ((mj I).mpr hi), add_zero]
    · rw [laplaceTerm_swap_eq_neg X v I hj hv hi hjI]; ring
    · have := laplaceTerm_swap_eq_neg X v (swapSub i j I) hj hv ((mi I).mpr hjI) (fun e => hi ((mj I).mp e))
      rw [swapSub_swapSub] at this
      rw [this]; ring
    · rw [laplaceTerm_eq_zero_of_both_notMem X v I hij hv hi hjI,
        laplaceTerm_eq_zero_of_both_notMem X v _ hij hv (fun e => hjI ((mi I).mp e)) (fun e => hi ((mj I).mp e)), add_zero]
  · intro I _ hT heq
    apply hT
    by_cases hi : i ∈ I.1 <;> by_cases hjI : j ∈ I.1
    · exact laplaceTerm_eq_zero_of_both_mem X v I hij hv hi hjI
    · exact absurd (heq ▸ (mj I).mpr hi) hjI
    · exact absurd (heq ▸ (mi I).mpr hjI) hi
    · exact laplaceTerm_eq_zero_of_both_notMem X v I hij hv hi hjI

def genLAlt : AlternatingMap A ((Fin h → A) × M) A (Fin (2 * h)) :=
  { laplaceMultilinear X with
    map_eq_zero_of_eq' := fun v i j hv hij =>
      alt_of_adj (laplaceMultilinear X) (fun w i j hj hw => by rw [laplaceMultilinear_apply]; exact laplaceShuffleSum_eq_zero_of_adjacent_eq X w i j hj hw) v i j hv hij }

theorem genLAlt_apply : genLAlt X v = laplaceShuffleSum X v := laplaceMultilinear_apply X v

theorem laplaceShuffleSum_row_operation (P : Matrix (Fin (2 * h)) (Fin (2 * h)) A) :
    laplaceShuffleSum X (fun k => ∑ l, P k l • v l) = P.det * laplaceShuffleSum X v := by
  classical
  let ψ : (Fin (2 * h) → A) →ₗ[A] (Fin h → A) × M :=
    { toFun := fun w => ∑ l, w l • v l
      map_add' := fun w w' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s w => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hF := AlternatingMap.eq_smul_basis_det (Pi.basisFun A (Fin (2 * h))) ((genLAlt X).compLinearMap ψ)
  have e := congrArg (fun G => G (fun k => P k)) hF
  simp only [AlternatingMap.smul_apply, Pi.basisFun_det, smul_eq_mul, AlternatingMap.compLinearMap_apply] at e
  have eb : (fun k => ψ (Pi.basisFun A (Fin (2 * h)) k)) = v := by
    funext k
    simp [ψ, Pi.basisFun_apply, Pi.single_apply]
  have eP : (fun k => ψ (P k)) = fun k => ∑ l, P k l • v l := rfl
  rw [eb, eP, genLAlt_apply, genLAlt_apply] at e
  rw [e, mul_comm]
  rfl

end Lap
end ArtinAllFieldsProofs.LaplaceSumSmithForm
