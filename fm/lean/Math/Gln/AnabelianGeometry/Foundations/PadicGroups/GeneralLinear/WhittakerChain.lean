import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.IntegralMatrixReduction
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

variable {J : GL (Fin (k + 1)) K → (Fin (k + 1) → κ O) → Om} {ψb : AddChar (κ O) Om}
private theorem tr (F : Fr O π ψ) (B : Bar O π ψ ψb) (Y : IsUpperResidueFunction O J) (L : ∀ x, IsLeftWhittakerEquivariant ψ fun g => J g x) (i : Fin k)
    (a b y : Fin (k + 1) → κ O) (ha : ∀ r, i.castSucc < r → a r = 0) (hb : ∀ r ≤ i.castSucc, b r = 0) :
    J (pw π fun b => if i.succ ≤ b then 1 else 0) y =
      ψb (a i.castSucc * b i.succ) * J (pw π fun b => if i.succ ≤ b then 1 else 0) (y + (y ⬝ᵥ a) • b) := by
  let a' : Fin (k + 1) → O := fun r => if i.castSucc < r then 0 else pieriA_l (a r)
  let b' : Fin (k + 1) → O := fun r => if r ≤ i.castSucc then 0 else pieriA_l (b r)
  have ra : ∀ r, IsLocalRing.residue O (a' r) = a r := fun r => by
    simp only [a']; split_ifs with q; exacts [by rw [ha r q, map_zero], pieriA_lr _]
  have rb : ∀ r, IsLocalRing.residue O (b' r) = b r := fun r => by
    simp only [b']; split_ifs with q; exacts [by rw [hb r q, map_zero], pieriA_lr _]
  have z : ∀ r c, i.castSucc < r ∨ c ≤ i.castSucc → a' r * b' c = 0 := fun r c q => by
    rcases q with q | q <;> simp [a', b', q]
  have xx : vecMulVec a' b' * vecMulVec a' b' = 0 := by
    rw [vecMulVec_mul_vecMulVec, show b' ⬝ᵥ a' = 0 from Finset.sum_eq_zero fun r _ => by rw [mul_comm, z r r (lt_or_ge _ _)]]; simp
  let h : GL (Fin (k + 1)) O := ⟨1 + vecMulVec a' b', 1 - vecMulVec a' b', by simp [add_mul, mul_sub, xx], by simp [sub_mul, mul_add, xx]⟩
  have e1 : chainA_b h = 1 + vecMulVec a b := by
    ext r c
    simp only [h, map_apply, Matrix.add_apply, vecMulVec_apply, map_add, map_mul, ra, rb, one_apply]
    split_ifs <;> simp
  have e2 : ∀ r c, (chainA_m h).val r c = (if r = c then 1 else 0) + (a' r * b' c : O) := fun r c => by
    change (((1 : Matrix _ _ O) r c + a' r * b' c : O) : K) = _
    rw [one_apply]; split_ifs <;> simp
  set s : Fin (k + 1) → ℤ := fun b => if i.succ ≤ b then 1 else 0 with hs
  have := L (y ᵥ* chainA_b h) (pw π s * chainA_m h * pw π (-s)) (pw π s) fun r c q => by
    rw [uniformizerDiagonal_mul_mul_apply, e2, z r c (by omega)]
    split_ifs with w <;> simp [w]
  simp only at this
  rw [sd, Finset.sum_eq_single i _ (by simp), uniformizerDiagonal_mul_mul_apply, ← diagonalZpow_inv, inv_mul_cancel_right, Y.2, e1, vecMul_add, vecMul_one,
    vecMul_vecMulVec, e2] at this
  · rw [this, ← ra, ← rb, ← map_mul, B]
    simp [hs, Fin.castSucc_lt_succ.ne, div_eq_inv_mul]
  · intro j _ q
    rw [uniformizerDiagonal_mul_mul_apply, e2, z _ _ (by simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]
    simp [Fin.castSucc_lt_succ.ne]
theorem chain_holds : Chain := by
  intro K _ O π Om _ ψ k F
  refine ⟨fun W Y => chainA_ex F Y, fun ψb W J B I L i => ?_⟩
  have := F.1
  have := Fintype.ofFinite (κ O)
  have T := tr F B I.2.1 (isLeftWhittakerEquivariant_residueFunctionTransform I L) i
  have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rw [show (fun b => if i.castSucc ≤ b then 1 else 0) = (fun b => if i.succ ≤ b then (1 : ℤ) else 0) + Pi.single i.castSucc 1 by
    ext b
    simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega, diagonalZpow_add, ← chainA_e I]
  generalize J (pw π _) = j at T
  let p : (Fin (k + 1) → κ O) → Fin (k + 1) → κ O := fun y r => if r ≤ i.castSucc then y r else (Pi.single i.castSucc 1 : _ → κ O) r
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ p, Finset.sum_eq_single (Pi.single i.castSucc 1) _ (by simp),
    Finset.sum_congr rfl (g := fun _ => j (Pi.single i.castSucc 1)) fun y hy => ?_, Finset.sum_const, nsmul_eq_mul]
  · congr 1
    rw [show (Finset.univ.filter fun y => p y = Pi.single i.castSucc 1) = Fintype.piFinset fun r =>
      if i.castSucc < r then Finset.univ else {(Pi.single i.castSucc 1 : _ → κ O) r} by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff, p, ← not_lt, ite_not]
        refine forall_congr' fun r => ?_
        split_ifs <;> simp, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_singleton, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, Finset.filter_lt_eq_Ioi]
    simp
  · rw [T (Pi.single i.castSucc 1) (y - Pi.single i.castSucc 1) (Pi.single i.castSucc 1) (fun r q => Pi.single_eq_of_ne q.ne' _)
      fun r q => by simpa [p, q, sub_eq_zero] using congrFun (Finset.mem_filter.1 hy).2 r]
    simp [lt.ne']
  · intro c _ hc
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hc
    by_cases q : r ≤ i.castSucc
    swap
    · exact Finset.sum_eq_zero fun y hy => absurd (by rw [← (Finset.mem_filter.1 hy).2]; exact if_neg q) hr
    obtain ⟨x, hx, x1⟩ := F.2.2.2.2.2
    rw [← B ⟨x, hx⟩] at x1
    obtain ⟨t, ht⟩ : ∃ t, ((Pi.single i.castSucc 1 : _ → κ O) r - c r) * t = IsLocalRing.residue O ⟨x, hx⟩ :=
      ⟨_, mul_div_cancel₀ _ (sub_ne_zero.2 hr.symm)⟩
    refine (mul_left_eq_self₀.1 (Eq.symm ?_)).resolve_left x1
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.addRight ((c r * t) • Pi.single i.succ 1)) (fun y => ?_) fun y hy => ?_
    · have : p (y + (c r * t) • Pi.single i.succ 1) = p y := funext fun u => by
        simp only [p]
        split_ifs with w
        · simp [(w.trans_lt lt).ne]
        · rfl
      simp only [Finset.mem_filter, Finset.mem_univ, Equiv.coe_addRight, this]
    · have e : y r = c r := by rw [← (Finset.mem_filter.1 hy).2]; exact (if_pos q).symm
      rw [T (Pi.single r t) (Pi.single i.succ 1) y (fun u w => Pi.single_eq_of_ne (q.trans_lt w).ne' _)
        (fun u w => Pi.single_eq_of_ne (w.trans_lt lt).ne _), dotProduct_single, e, ← mul_assoc, ← mul_assoc,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← ht]
      congr 2
      simp only [Equiv.coe_addRight, Pi.add_apply, Pi.smul_apply, Pi.single_apply, if_true, smul_eq_mul, eq_comm (a := r)]
      split_ifs <;> ring
end PadicSections.G.FunctionFieldLanglands.Lo
