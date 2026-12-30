import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.ElementaryMatrices
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

theorem superdiagonal_oneAddSqZeroUnit_vecMulVec (x : Fin (k + 1) → K) (i : Fin k) (h) :
    sd (oneAddSqZeroUnit (vecMulVec x (Pi.single i.succ 1)) h) = x i.castSucc := by
  unfold sd
  rw [Finset.sum_eq_single i _ (by simp)]
  · simp [oneAddSqZeroUnit_val, vecMulVec_apply, one_apply, Fin.castSucc_lt_succ.ne]
  · intro j _ hj
    simp [oneAddSqZeroUnit_val, vecMulVec_apply, one_apply, Fin.castSucc_lt_succ.ne, hj]
theorem exists_Up_mul_of_Mir_of_ne_zero (f : AddChar K Om) (S : Fin (k + 1) → Fin (k + 1) → K → Prop) (H : GL (Fin (k + 1)) K → Prop)
    (hH : ∀ h, H h ↔ ∀ a b, S a b ((h.val - 1) a b)) (S0 : ∀ a b, S a b 0) (Hm : ∀ h h', H h → H h' → H (h * h'))
    (du : ∀ (i : Fin k) b x, b ≤ i.castSucc → (∀ c, S b i.succ c → f (x * c) = 1) → S i.castSucc b x)
    (un : ∀ a x, S a a (x - 1) → x ≠ 0) (W : GL (Fin (k + 1)) K → Om) (L : ∀ n g, Up n → W (n * g) = f (sd n) * W g)
    (R : ∀ g h, IsLocalMirabolic h → H h → W (g * h) = f (sd h) * W g) (p) (hp : IsLocalMirabolic p) (w : W p ≠ 0) :
    ∃ n h, Up n ∧ H h ∧ p = n * h := by
  have key : ∀ r : Fin (k + 1), ∀ p : GL (Fin (k + 1)) K, (∀ a b, r ≤ a → p.val a b = (1 : Matrix _ _ K) a b) → W p ≠ 0 →
      ∃ n h, Up n ∧ H h ∧ p = n * h := by
    intro r
    induction r using Fin.induction with
    | zero =>
      intro p h _
      exact ⟨1, 1, unipotentUpper_one, (hH _).2 (by simpa using S0), Units.ext (by ext a b; simpa using h a b (Fin.zero_le _))⟩
    | succ i ih =>
      intro p h w
      have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
      have ll : i.castSucc < Fin.last k := Fin.castSucc_lt_last i
      have s1 : ∀ b ≤ i.castSucc, S i.castSucc b ((p.val - 1) i.castSucc b) := fun b l => by
        refine du i b _ l fun c hc => ?_
        have nb : i.succ ≠ b := by omega
        have z : ∀ a, i.succ ≤ a → p.val a b = 0 := fun a q => by rw [h a b q, one_apply_ne (by omega)]
        let u := oneAddSqZeroUnit (vecMulVec (Pi.single b c) (Pi.single i.succ 1)) (vecMulVec_mul_self_eq_zero (by simp [nb]))
        let n := oneAddSqZeroUnit (vecMulVec (fun a => p.val a b * c) (Pi.single i.succ 1)) (vecMulVec_mul_self_eq_zero (by simp [z]))
        have e : p * u = n * p := Units.ext (by
          rw [Units.val_mul, Units.val_mul, oneAddSqZeroUnit_val, oneAddSqZeroUnit_val, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, mul_one, one_mul]
          congr 2
          · ext a; simp
          · ext a; simp [h, one_apply, Pi.single_apply, eq_comm])
        have e1 := R p u (fun d => by
          have : Fin.last k ≠ b := by omega
          simp [u, oneAddSqZeroUnit_val, vecMulVec_apply, this, one_apply, eq_comm]) ((hH _).2 fun a d => by
          simp only [u, oneAddSqZeroUnit_val, add_sub_cancel_left, vecMulVec_apply, Pi.single_apply]
          split_ifs with q1 q2 <;> simp [*])
        have e2 := L n p (unipotentUpper_oneAddSqZeroUnit _ _ fun a d q => by
          simp only [vecMulVec_apply, Pi.single_apply]
          split_ifs with q1
          · rw [z a (q1 ▸ q)]; simp
          · simp)
        rw [e, e2, mul_left_inj' w, superdiagonal_oneAddSqZeroUnit_vecMulVec, superdiagonal_oneAddSqZeroUnit_vecMulVec] at e1
        rw [Matrix.sub_apply, sub_mul, AddChar.map_sub_eq_div, e1, div_eq_one_iff_eq (f.val_isUnit _).ne_zero]
        simp [one_apply, Pi.single_apply]
      let y : Fin (k + 1) → K := fun b => if i.castSucc < b then p.val i.castSucc b else 0
      let n := oneAddSqZeroUnit (vecMulVec (Pi.single i.castSucc 1) y) (vecMulVec_mul_self_eq_zero (by simp [y]))
      have un' : Up n := unipotentUpper_oneAddSqZeroUnit _ _ fun a d q => by
        simp only [vecMulVec_apply, Pi.single_apply, y]
        split_ifs with q1 q2 <;> first | omega | simp
      let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := of fun a b =>
        if a = i.castSucc ∧ b ≤ i.castSucc then p.val a b else (1 : Matrix _ _ K) a b
      have hd : M.det ≠ 0 := by
        rw [det_of_lowerTriangular M fun a b l => by
          have : a < b := l
          simp only [M, of_apply]
          rw [if_neg (by omega), one_apply_ne this.ne]]
        refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
        simp only [M, of_apply]
        split_ifs with q
        · rw [q.1]; exact un i.castSucc _ (by simpa using s1 _ le_rfl)
        · simp
      let u := GeneralLinearGroup.mkOfDetNeZero M hd
      have uv : u.val = M := rfl
      have Hu : H u := (hH _).2 fun a b => by
        simp only [uv, M, Matrix.sub_apply, of_apply]
        split_ifs with q
        · rw [q.1]; exact s1 b q.2
        · simp [S0]
      have yp : y ᵥ* p.val = y := by
        conv_rhs => rw [← vecMul_one y]
        ext b
        unfold vecMul dotProduct
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [y]
        split_ifs with q
        · rw [h a b q]
        · simp
      have rw1 : ∀ a b, i.castSucc ≤ a → (n⁻¹ * p).val a b = u.val a b := fun a b l => by
        rw [Units.val_mul, oneAddSqZeroUnit_inv_val, sub_mul, one_mul, vecMulVec_mul, yp, uv]
        simp only [M, y, Matrix.sub_apply, of_apply, vecMulVec_apply]
        rcases l.eq_or_lt with rfl | l
        · rcases le_or_gt b i.castSucc with q | q
          · simp [q, q.not_gt]
          · simp [q, q.not_ge, q.ne]
        · simp [l.ne', h a b l]
      have e : p = n * (n⁻¹ * p * u⁻¹ * u) := by group
      obtain ⟨n', h', a1, a2, a3⟩ := ih (n⁻¹ * p * u⁻¹) (fun a b l => by
        rw [← u.mul_inv, Units.val_mul _ u⁻¹, mul_apply, mul_apply]
        simp only [rw1 _ _ l]) fun q => w (by
        rw [e, L _ _ un', R _ _ (fun d => by simp [uv, M, ll.ne', one_apply, eq_comm]) Hu, q]; simp)
      exact ⟨n * n', h' * u, unipotentUpper_mul un' a1, Hm _ _ a2 Hu, by rw [e, a3]; group⟩
  refine key (Fin.last k) p (fun a b l => ?_) w
  rw [Fin.last_le_iff.1 l, hp b, one_apply]; simp [eq_comm]
end PadicSections.G.FunctionFieldLanglands.Lo
