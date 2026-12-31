import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.JacobiTrudi

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacobiTrudiPieri

variable {S : Type} [CommRing S]

theorem sum_refl (K : ℕ) (f : ℕ → S) :
    ∑ r : Fin (K + 1), f (K - r.val) = ∑ i ∈ range (K + 1), f i := by
  rw [Fin.sum_univ_eq_sum_range (fun r => f (K - r)) (K + 1), ← Finset.sum_range_reflect f (K + 1)]
  rfl

theorem det_expand {n : ℕ} (A B : Matrix (Fin n) (Fin n) S) (x : S) :
    (A + x • B).det = ∑ s : Finset (Fin n), x ^ s.card *
      (Matrix.of fun a => if a ∈ s then B a else A a).det := by
  calc (A + x • B).det = (detRowAlternating : (Fin n → S) [⋀^Fin n]→ₗ[S] S).toMultilinearMap
        ((fun i => x • B i) + fun i => A i) := by rw [add_comm]; rfl
    _ = _ := by
      rw [MultilinearMap.map_add_univ]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h2 : s.piecewise (fun i => x • B i) (fun i => A i) =
          s.piecewise (fun i => (fun _ => x) i • (s.piecewise (fun i => B i) (fun i => A i)) i)
            (s.piecewise (fun i => B i) (fun i => A i)) := by
        funext i
        by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
      rw [h2, MultilinearMap.map_piecewise_smul, Finset.prod_const, smul_eq_mul]
      congr 1

def LowerShiftMatrix₂ (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) S :=
  Matrix.of fun r c => if r.val = c.val + 1 then 1 else 0
def vv (K : ℕ) (t : ℕ → S) : Fin (K + 1) → S := fun r => (-1) ^ (K - r.val) * t (K - r.val + 1)
def yy (K : ℕ) (x : S) : Fin (K + 1) → S := fun r => (-x) ^ (K - r.val)
def ee (K : ℕ) : Fin (K + 1) → S := fun c => if c = Fin.last K then 1 else 0
def CompanionMatrix₃ (K : ℕ) (t : ℕ → S) : Matrix (Fin (K + 1)) (Fin (K + 1)) S :=
  LowerShiftMatrix₂ K + vecMulVec (vv K t) (ee K)

theorem sum_shift (K : ℕ) (f : Fin (K + 1) → S) (c : Fin (K + 1)) :
    ∑ r, f r * (LowerShiftMatrix₂ K : Matrix _ _ S) r c = if h : c.val + 1 < K + 1 then f ⟨c.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨c.val + 1, h⟩ : Fin (K + 1))]
    · simp [LowerShiftMatrix₂]
    · intro b _ hb
      have : b.val ≠ c.val + 1 := fun e => hb (Fin.ext e)
      simp [LowerShiftMatrix₂, this]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : b.val ≠ c.val + 1 := by have := b.isLt; omega
    simp [LowerShiftMatrix₂, this]

theorem det_L (K : ℕ) (x : S) : (1 + x • (LowerShiftMatrix₂ K : Matrix _ _ S)).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [LowerShiftMatrix₂]
  · intro i j hij
    have h0 : i < j := hij
    have h1 : i ≠ j := ne_of_lt h0
    have h2 : i.val ≠ j.val + 1 := by have := Fin.lt_def.mp h0; omega
    simp [LowerShiftMatrix₂, h1, h2]

theorem yL (K : ℕ) (x : S) : yy K x ᵥ* (1 + x • (LowerShiftMatrix₂ K : Matrix _ _ S)) = ee K := by
  funext c
  have e1 : (yy K x ᵥ* (1 + x • (LowerShiftMatrix₂ K : Matrix _ _ S))) c
      = yy K x c + x * ∑ r, yy K x r * (LowerShiftMatrix₂ K : Matrix _ _ S) r c := by
    rw [Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul]
    simp [Matrix.vecMul, dotProduct]
  rw [e1, sum_shift]
  split_ifs with h
  · have hc : c ≠ Fin.last K := fun e => by rw [e] at h; simp at h
    have h3 : K - c.val = (K - (c.val + 1)) + 1 := by omega
    simp only [yy, ee, hc, if_false]
    rw [h3, pow_succ]; ring
  · have hc : c = Fin.last K := Fin.ext (by have := c.isLt; simp; omega)
    simp [yy, ee, hc]

theorem comp_det (K : ℕ) (x : S) (t : ℕ → S) (ht : t 0 = 1) :
    (1 + x • CompanionMatrix₃ K t).det = ∑ i ∈ range (K + 2), x ^ i * t i := by
  have e1 : 1 + x • CompanionMatrix₃ K t = (1 + x • (LowerShiftMatrix₂ K : Matrix _ _ S))
      + vecMulVec (x • vv K t) (ee K) := by
    ext r c
    simp [CompanionMatrix₃, vecMulVec_apply]; ring
  have hu : IsUnit (1 + x • (LowerShiftMatrix₂ K : Matrix _ _ S)).det := by rw [det_L]; exact isUnit_one
  rw [e1, vecMulVec_eq (ι := Unit), det_add_replicateCol_mul_replicateRow hu, det_L, one_mul, ← yL K x,
    Matrix.replicateRow_vecMul, Matrix.mul_nonsing_inv_cancel_right _ _ hu, det_unique]
  have e2 : ∀ r : Fin (K + 1), yy K x r * (x * vv K t r)
      = (fun i => x ^ (i + 1) * t (i + 1)) (K - r.val) := by
    intro r
    simp only [yy, vv]
    rw [neg_pow x, pow_succ]
    have : ((-1 : S) ^ (K - r.val)) * (-1) ^ (K - r.val) = 1 := by
      rw [← mul_pow]; simp
    linear_combination (x ^ (K - r.val) * x * t (K - r.val + 1)) * this
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun r _ => e2 r, sum_refl K (fun i => x ^ (i + 1) * t (i + 1)), Finset.sum_range_succ' _ (K + 1)]
  simp [ht, add_comm]

theorem shift_eq (K : ℕ) (t : ℕ → S) (h : ℤ → S) (n : Fin (K + 1) → ℤ) (ht : t 0 = 1)
    (hn : ∀ a, 0 < n a + K + 1)
    (rec : ∀ n : ℤ, 0 < n → ∑ i ∈ Finset.range (K + 1 + 1), (-1) ^ i * t i * h (n - (i : ℤ)) = 0) :
    (Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ) + 1))
      = (Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ))) * CompanionMatrix₃ K t := by
  ext a c
  change h (n a + (c.val : ℤ) + 1) = _
  have e1 : ((Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ))) * CompanionMatrix₃ K t) a c
      = ∑ r : Fin (K + 1), h (n a + (r.val : ℤ)) * (LowerShiftMatrix₂ K : Matrix _ _ S) r c
        + (∑ r : Fin (K + 1), h (n a + (r.val : ℤ)) * vv K t r) * ee K c := by
    simp [CompanionMatrix₃, Matrix.mul_apply, vecMulVec_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [e1, sum_shift]
  split_ifs with hc
  · have hc' : c ≠ Fin.last K := fun e => by rw [e] at hc; simp at hc
    simp [ee, hc', add_assoc]
  · have hc' : c = Fin.last K := Fin.ext (by have := c.isLt; simp; omega)
    have e2 : ∀ r : Fin (K + 1), h (n a + (r.val : ℤ)) * vv K t r
        = (fun i : ℕ => -((-1) ^ (i + 1) * t (i + 1) * h (n a + K + 1 - ((i + 1 : ℕ) : ℤ)))) (K - r.val) := by
      intro r
      have h1 : n a + K + 1 - ((K - r.val + 1 : ℕ) : ℤ) = n a + (r.val : ℤ) := by
        have := r.isLt
        push_cast [Nat.cast_sub (show r.val ≤ K by omega)]; ring
      simp only [vv]
      rw [h1, pow_succ]; ring
    have h3 := rec _ (hn a)
    rw [Finset.sum_range_succ'] at h3
    rw [Finset.sum_congr rfl fun r _ => e2 r, sum_refl K (fun i : ℕ => -((-1) ^ (i + 1) * t (i + 1) * h (n a + K + 1 - ((i + 1 : ℕ) : ℤ)))), Finset.sum_neg_distrib]
    simp only [ee, hc', if_true, Fin.val_last]
    simp only [pow_zero, ht, Nat.cast_zero, sub_zero, one_mul] at h3
    linear_combination h3

end GeneralLinearForms.Proofs₂.JacobiTrudiPieri
