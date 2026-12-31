import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.LeviAction

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

variable {d : Bool}

def RootElementListProduct (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : SpinorMatrix R n := (l.map fun α => 1 + x α • (fM R α.1.1 * fM R α.1.2)).prod
def SL (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : SpinorMatrix R n := (l.map fun α => x α • (fM R α.1.1 * fM R α.1.2)).sum
def UnipotentElementMatrix (x : RadicalRoot d n → R) : SpinorMatrix R n := (1 - lc (fM R) (sh x) * pM R n) * RootElementListProduct x Finset.univ.toList

section conj
variable (w : SpinorMatrix R n) (σ : R) (hσ : σ * σ = 1) (c1 : ∀ i, w * eM R i = (-σ) • (fM R i * w))
  (c2 : w * pM R n = σ • (pM R n * w))
include hσ c1

theorem w_mul_eM_mul_eM (i j : Fin n) : w * (eM R i * eM R j) = fM R i * fM R j * w := by
  rw [← mul_assoc, c1, smul_mul_assoc, mul_assoc, c1, mul_smul_comm, smul_smul, neg_mul_neg, hσ, one_smul, mul_assoc]
omit hσ in
theorem w_lc (s : Fin n → R) : w * lc (eM R) s = (-σ) • (lc (fM R) s * w) := by
  rw [mul_lc, lc_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [c1, smul_comm]
theorem w_mul_longRootProduct (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : w * LongRootProduct x l = RootElementListProduct x l * w := by
  induction l with
  | nil => simp [LongRootProduct, RootElementListProduct]
  | cons a l ih =>
    have e1 : LongRootProduct x (a :: l) = (1 + x a • (eM R a.1.1 * eM R a.1.2)) * LongRootProduct x l := by simp [LongRootProduct]
    have e2 : RootElementListProduct x (a :: l) = (1 + x a • (fM R a.1.1 * fM R a.1.2)) * RootElementListProduct x l := by simp [RootElementListProduct]
    have h := w_mul_eM_mul_eM w σ hσ c1 a.1.1 a.1.2
    rw [e1, e2]
    generalize eM R a.1.1 * eM R a.1.2 = q at *
    generalize fM R a.1.1 * fM R a.1.2 = q' at *
    generalize LongRootProduct x l = Q at *
    generalize RootElementListProduct x l = P at *
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) (x a) • (h * Q) + (1 + x a • q') * ih
include c2
theorem w_mul_unipotentMatrix (x : RadicalRoot d n → R) : w * nM x = UnipotentElementMatrix x * w := by
  have h1 : w * (lc (eM R) (sh x) * pM R n) = -(lc (fM R) (sh x) * pM R n) * w := by
    rw [← mul_assoc, w_lc w σ c1, smul_mul_assoc, mul_assoc, c2, mul_smul_comm, smul_smul, neg_mul, hσ, neg_smul, one_smul,
      neg_mul, mul_assoc]
  have hq := w_mul_longRootProduct w σ hσ c1 x Finset.univ.toList
  rw [unipotentMatrix_eq_mul_longRootProduct, UnipotentElementMatrix]
  generalize lc (eM R) (sh x) * pM R n = A at *
  generalize lc (fM R) (sh x) * pM R n = B at *
  generalize LongRootProduct x Finset.univ.toList = Q at *
  generalize RootElementListProduct x Finset.univ.toList = P at *
  linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_smul, mul_one, one_mul, mul_neg, neg_mul, smul_neg, mul_zero, zero_mul, smul_zero]; module)) h1 * Q + (1 - B) * hq
end conj

def Up (k : ℕ) (M : SpinorMatrix R n) : Prop := Lw k Mᵀ
theorem Up.mul {k l : ℕ} {M N : SpinorMatrix R n} (hM : Up k M) (hN : Up l N) : Up (k + l) (M * N) := by
  unfold Up; rw [transpose_mul, add_comm]; exact Lw.mul hN hM
theorem Up.add {k : ℕ} {M N : SpinorMatrix R n} (hM : Up k M) (hN : Up k N) : Up k (M + N) := by
  unfold Up; rw [transpose_add]; exact Lw.add hM hN
theorem Up.neg {k : ℕ} {M : SpinorMatrix R n} (hM : Up k M) : Up k (-M) := by
  unfold Up; rw [transpose_neg]; exact Lw.neg hM
theorem Up.smul {k : ℕ} {M : SpinorMatrix R n} (c : R) (hM : Up k M) : Up k (c • M) := by
  unfold Up; rw [transpose_smul]; exact Lw.smul c hM
theorem Up.mono {k l : ℕ} {M : SpinorMatrix R n} (hM : Up l M) (h : k ≤ l) : Up k M := Lw.mono hM h
theorem Up.app {k : ℕ} {M : SpinorMatrix R n} (hM : Up k M) (I J : Finset (Fin n)) (h : J.card < I.card + k) :
    M (ix n I) (ix n J) = 0 := hM J I h
theorem Up_zero (k : ℕ) : Up k (0 : SpinorMatrix R n) := fun _ _ _ => rfl
theorem Up_p : Up 0 (pM R n) := by
  unfold Up pM; rw [diagonal_transpose]; exact lowering_zero_pM
theorem Up_f (i : Fin n) : Up 1 (fM R i) := lowering_one_eM i
theorem Up_lc (s : Fin n → R) : Up 1 (lc (fM R) s) := by
  unfold Up lc; rw [transpose_sum]
  exact Lw.sum _ _ fun i => by rw [transpose_smul]; exact (lowering_one_eM i).smul _
theorem raising_smul_fM_mul_fM (c : R) (i j : Fin n) : Up 2 (c • (fM R i * fM R j)) := ((Up_f i).mul (Up_f j)).smul c

theorem Up_SL (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : Up 2 (SL x l) := by
  induction l with
  | nil => simpa [SL] using Up_zero 2
  | cons a l ih =>
    have e : SL x (a :: l) = x a • (fM R a.1.1 * fM R a.1.2) + SL x l := by simp [SL]
    rw [e]; exact (raising_smul_fM_mul_fM _ _ _).add ih
theorem raising_PL_sub_one (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : Up 2 (RootElementListProduct x l - 1) ∧ Up 4 (RootElementListProduct x l - 1 - SL x l) := by
  induction l with
  | nil => constructor <;> simpa [RootElementListProduct, SL] using Up_zero _
  | cons a l ih =>
    have e : SL x (a :: l) = x a • (fM R a.1.1 * fM R a.1.2) + SL x l := by simp [SL]
    have e2 : RootElementListProduct x (a :: l) = (1 + x a • (fM R a.1.1 * fM R a.1.2)) * RootElementListProduct x l := by simp [RootElementListProduct]
    have hc := raising_smul_fM_mul_fM (x a) a.1.1 a.1.2
    rw [e, e2]
    generalize x a • (fM R a.1.1 * fM R a.1.2) = c at *
    generalize RootElementListProduct x l = P at *
    generalize SL x l = S at *
    constructor
    · have : (1 + c) * P - 1 = (P - 1) + c * (P - 1) + c := by noncomm_ring
      rw [this]; exact (ih.1.add ((hc.mul ih.1).mono (by omega))).add hc
    · have : (1 + c) * P - 1 - (c + S) = (P - 1 - S) + c * (P - 1) := by noncomm_ring
      rw [this]; exact ih.2.add (hc.mul ih.1)

theorem NB_oo_ix_eq_of_card_lt_three (x : RadicalRoot d n → R) (J : Finset (Fin n)) (hJ : J.card < 3) : UnipotentElementMatrix x (oo n) (ix n J) =
    (1 : SpinorMatrix R n) (oo n) (ix n J) + SL x Finset.univ.toList (oo n) (ix n J) - (lc (fM R) (sh x) * pM R n) (oo n) (ix n J) := by
  obtain ⟨h1, h2⟩ := raising_PL_sub_one x Finset.univ.toList
  have hB : Up 1 (lc (fM R) (sh x) * pM R n) := (Up_lc _).mul Up_p
  have hZ : Up 3 ((RootElementListProduct x Finset.univ.toList - 1 - SL x Finset.univ.toList) -
      lc (fM R) (sh x) * pM R n * (RootElementListProduct x Finset.univ.toList - 1)) := by
    rw [sub_eq_add_neg]; exact (h2.mono (by omega)).add (hB.mul h1).neg
  have e : UnipotentElementMatrix x = 1 + SL x Finset.univ.toList - lc (fM R) (sh x) * pM R n + ((RootElementListProduct x Finset.univ.toList - 1 - SL x Finset.univ.toList) -
      lc (fM R) (sh x) * pM R n * (RootElementListProduct x Finset.univ.toList - 1)) := by
    unfold UnipotentElementMatrix; noncomm_ring
  rw [e, Matrix.add_apply, hZ.app ∅ J (by simpa using hJ), add_zero, Matrix.sub_apply, Matrix.add_apply]

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
