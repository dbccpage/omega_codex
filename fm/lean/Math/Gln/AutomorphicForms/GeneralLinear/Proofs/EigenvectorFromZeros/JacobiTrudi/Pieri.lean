import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.JacobiTrudi.CompanionMatrix

open Matrix Finset Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacobiTrudiPieri

theorem det_C {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (Matrix.of fun a c => (C (M a c) : R[X])).det = C M.det :=
  (RingHom.map_det (C : R →+* R[X]) M).symm

theorem pieri_succ (K : ℕ) (R : Type) [CommRing R] (t : ℕ → R) (h : ℤ → R) (ht : t 0 = 1)
    (rec : ∀ n : ℤ, 0 < n → ∑ i ∈ Finset.range (K + 1 + 1), (-1) ^ i * t i * h (n - (i : ℤ)) = 0)
    (n : Fin (K + 1) → ℤ) (hn : ∀ a, 0 < n a + K + 1) (i : ℕ) (hi : i ≤ K + 1) :
    ∑ I ∈ powersetCard i (univ : Finset (Fin (K + 1))),
      (Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ) + if a ∈ I then 1 else 0)).det
      = t i * (Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ))).det := by
  set A : Matrix (Fin (K + 1)) (Fin (K + 1)) R[X] := Matrix.of fun a c => C (h (n a + (c.val : ℤ))) with hA
  set B : Matrix (Fin (K + 1)) (Fin (K + 1)) R[X] := Matrix.of fun a c => C (h (n a + (c.val : ℤ) + 1)) with hBd
  have hB : B = A * CompanionMatrix₃ K (fun i => C (t i)) := by
    refine shift_eq K (fun i => C (t i)) (fun m => C (h m)) n (by simp [ht]) hn fun m hm => ?_
    have := congrArg (C : R → R[X]) (rec m hm)
    simpa [map_sum] using this
  have key : (A + (X : R[X]) • B).det = A.det * ∑ j ∈ range (K + 2), X ^ j * C (t j) := by
    rw [hB, ← comp_det K X (fun i => C (t i)) (by simp [ht]), ← det_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul]
  rw [det_expand] at key
  have e1 : ∀ s : Finset (Fin (K + 1)), (Matrix.of fun a => if a ∈ s then B a else A a).det
      = C (Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ) + if a ∈ s then 1 else 0)).det := by
    intro s
    rw [← det_C]
    congr 1
    ext a c
    by_cases ha : a ∈ s <;> simp [ha, hA, hBd]
  have e0 : A.det = C (Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ))).det :=
    det_C (Matrix.of fun a c : Fin (K + 1) => h (n a + (c.val : ℤ)))
  rw [Finset.sum_congr rfl fun s _ => by rw [e1 s], e0] at key
  have k2 := congrArg (fun p : R[X] => p.coeff i) key
  simp only [finsetSum_coeff, coeff_C_mul, mul_comm (X ^ _ : R[X]) (C _), coeff_X_pow, mul_ite, mul_one, mul_zero] at k2
  rw [Finset.sum_ite_eq (range (K + 2)) i, if_pos (by simp; omega)] at k2
  rw [mul_comm, ← k2, Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.card = i
  · simp [hs]
  · simp [hs, Ne.symm hs]

theorem main : GeneralLinearForms.EigenvectorFromZeros.JacobiTrudiPieriRule := by
  intro J R _ t h ht _ _ rec μ hμ i hi
  cases J with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [ht]
  | succ K =>
    have := pieri_succ K R t h ht rec (fun a => μ a - (a.val : ℤ))
      (fun a => by have := hμ a; have := a.isLt; simp at *; omega) i hi
    rw [← this]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    ext a c
    simp only [Matrix.of_apply]
    congr 1
    ring

end GeneralLinearForms.Proofs₂.JacobiTrudiPieri
