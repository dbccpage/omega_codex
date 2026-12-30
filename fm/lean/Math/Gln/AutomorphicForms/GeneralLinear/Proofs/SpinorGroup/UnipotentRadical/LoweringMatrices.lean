import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.Membership

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

variable {d : Bool}

def Lw (k : ℕ) (M : SpinorMatrix R n) : Prop := ∀ I J : Finset (Fin n), I.card < J.card + k → M (ix n I) (ix n J) = 0

theorem Lw.mul {k l : ℕ} {M N : SpinorMatrix R n} (hM : Lw k M) (hN : Lw l N) : Lw (k + l) (M * N) := by
  intro I J h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun K _ => ?_
  obtain ⟨K', rfl⟩ := (ix n).surjective K
  by_cases h1 : I.card < K'.card + k
  · rw [hM _ _ h1, zero_mul]
  · rw [hN K' J (by omega), mul_zero]
theorem Lw.add {k : ℕ} {M N : SpinorMatrix R n} (hM : Lw k M) (hN : Lw k N) : Lw k (M + N) := by
  intro I J h; rw [Matrix.add_apply, hM _ _ h, hN _ _ h, add_zero]
theorem Lw.neg {k : ℕ} {M : SpinorMatrix R n} (hM : Lw k M) : Lw k (-M) := by
  intro I J h; rw [Matrix.neg_apply, hM _ _ h, neg_zero]
theorem Lw.smul {k : ℕ} {M : SpinorMatrix R n} (c : R) (hM : Lw k M) : Lw k (c • M) := by
  intro I J h; rw [Matrix.smul_apply, hM _ _ h, smul_zero]
theorem Lw.mono {k l : ℕ} {M : SpinorMatrix R n} (hM : Lw l M) (h : k ≤ l) : Lw k M :=
  fun I J h' => hM I J (by omega)
theorem Lw.sum {k : ℕ} {ι : Type} (s : Finset ι) (g : ι → SpinorMatrix R n) (h : ∀ i, Lw k (g i)) : Lw k (∑ i ∈ s, g i) := by
  intro I J h'
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i _ => h i I J h'
theorem lowering_zero (k : ℕ) : Lw k (0 : SpinorMatrix R n) := fun _ _ _ => rfl
theorem lowering_zero_pM : Lw 0 (pM R n) := by
  intro I J h
  refine Matrix.diagonal_apply_ne _ fun e => ?_
  rw [(ix n).injective e] at h
  omega
theorem lowering_one_eM (i : Fin n) : Lw 1 (eM R i) := by
  intro I J h
  simp only [eM, fM, transpose_apply, of_apply, Equiv.symm_apply_apply]
  rw [if_neg]
  rintro ⟨h1, rfl⟩
  rw [Finset.card_insert_of_notMem h1] at h
  omega
theorem lowering_one_lc_eM (s : Fin n → R) : Lw 1 (lc (eM R) s) :=
  Lw.sum _ _ fun i => (lowering_one_eM i).smul _

theorem Lw.one_mul {A B : SpinorMatrix R n} (hA : Lw 1 (A - 1)) (hB : Lw 1 (B - 1)) : Lw 1 (A * B - 1) := by
  have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  rw [e]
  exact (((hA.mul hB).mono (by omega)).add hA).add hB

theorem lowering_one_QL_sub_one (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : Lw 1 (LongRootProduct x l - 1) := by
  induction l with
  | nil => simpa [LongRootProduct] using lowering_zero 1
  | cons a l ih =>
    have e1 : LongRootProduct x (a :: l) = (1 + x a • (eM R a.1.1 * eM R a.1.2)) * LongRootProduct x l := by simp [LongRootProduct]
    rw [e1]
    refine Lw.one_mul ?_ ih
    rw [add_sub_cancel_left]
    exact (((lowering_one_eM _).mul (lowering_one_eM _)).smul _).mono (by omega)

theorem lowering_one_nM_sub_one (x : RadicalRoot d n → R) : Lw 1 (nM x - 1) := by
  rw [unipotentMatrix_eq_mul_longRootProduct]
  refine Lw.one_mul ?_ (lowering_one_QL_sub_one x _)
  rw [add_sub_cancel_left]
  exact (lowering_one_lc_eM _).mul lowering_zero_pM

theorem tri_of {M : SpinorMatrix R n} (h : Lw 1 (M - 1)) (I J : Finset (Fin n)) (hIJ : I.card ≤ J.card) :
    M (ix n I) (ix n J) = if I = J then 1 else 0 := by
  have := h I J (by omega)
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply] at this
  rw [this]
  simp only [(ix n).injective.eq_iff]

theorem det_of {M : SpinorMatrix R n} (h : Lw 1 (M - 1)) : M.det = 1 := by
  let b : Fin (2 ^ n) → ℕ := fun A => ((ix n).symm A).card
  have h' : ∀ A B : Fin (2 ^ n), b A ≤ b B → M A B = if A = B then 1 else 0 := by
    intro A B hAB
    have := tri_of h ((ix n).symm A) ((ix n).symm B) hAB
    simpa only [Equiv.apply_symm_apply, (ix n).symm.injective.eq_iff] using this
  have hB : BlockTriangular Mᵀ b := by
    intro i j hij
    rw [transpose_apply, h' j i hij.le, if_neg]
    rintro rfl
    exact lt_irrefl _ hij
  rw [← det_transpose, hB.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : Mᵀ.toSquareBlock b a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [toSquareBlock_def, of_apply, transpose_apply, h' j i (by rw [hi, hj]), Matrix.one_apply]
    simp only [Subtype.mk.injEq, eq_comm]
  rw [this, det_one]

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
