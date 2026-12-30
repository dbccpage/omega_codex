import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Levi.Anticommutation

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

def Raise (M : SpinorMatrix R n) : Prop := ∀ A B, M A B ≠ 0 → ((ix n).symm B).card = ((ix n).symm A).card + 1

def IsHomogeneousRowVector (k : ℕ) (v : Fin (2 ^ n) → R) : Prop := ∀ B, ((ix n).symm B).card ≠ k → v B = 0

theorem raise_f (i : Fin n) : Raise (fM R i) := by
  intro A B h
  simp only [fM, of_apply] at h
  split_ifs at h with hc
  · rw [hc.2, Finset.card_insert_of_notMem hc.1]
  · exact absurd rfl h

theorem raise_lc (y : Fin n → R) : Raise (lc (fM R) y) := by
  intro A B h
  have e : (lc (fM R) y) A B = ∑ i, y i * fM R i A B := by simp [lc, Matrix.sum_apply]
  rw [e] at h
  by_contra hc
  apply h
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : fM R i A B = 0
  · rw [hi, mul_zero]
  · exact absurd (raise_f i A B hi) hc

theorem isHomogeneousRowVector_vecMul_of_raise {k : ℕ} {v : Fin (2 ^ n) → R} {M : SpinorMatrix R n} (hv : IsHomogeneousRowVector k v) (hM : Raise M) :
    IsHomogeneousRowVector (k + 1) (v ᵥ* M) := by
  intro B hB
  simp only [vecMul, dotProduct]
  refine Finset.sum_eq_zero fun A _ => ?_
  by_cases h : M A B = 0
  · rw [h, mul_zero]
  · have := hM A B h
    rw [hv A (by omega), zero_mul]

theorem isHomogeneousRowVector_vecMul_list_prod (L : List (SpinorMatrix R n)) (hL : ∀ M ∈ L, Raise M) :
    ∀ k (v : Fin (2 ^ n) → R), IsHomogeneousRowVector k v → IsHomogeneousRowVector (k + L.length) (v ᵥ* L.prod) := by
  induction L with
  | nil => intro k v hv; simpa using hv
  | cons M L ih =>
    intro k v hv
    rw [List.prod_cons, ← vecMul_vecMul, List.length_cons]
    have := ih (fun N hN => hL N (List.mem_cons_of_mem _ hN)) (k + 1) _ (isHomogeneousRowVector_vecMul_of_raise hv (hL M List.mem_cons_self))
    rwa [show k + 1 + L.length = k + (L.length + 1) by omega] at this

theorem isHomogeneousRowVector_zero_single : IsHomogeneousRowVector 0 (Pi.single (oo n) (1 : R)) := by
  intro B hB
  have : B ≠ oo n := by
    rintro rfl
    simp at hB
  simp [this]

theorem orderedProduct_row_empty_eq_vecMul (γ : Fin n → SpinorMatrix R n) (I : Finset (Fin n)) :
    pr γ I (oo n) = Pi.single (oo n) 1 ᵥ* pr γ I := by
  rw [single_one_vecMul]; rfl

theorem row_deg (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i, Raise (γ i)) (I J : Finset (Fin n))
    (h : I.card ≠ J.card) : cliffordProductRowMatrix γ (ix n I) (ix n J) = 0 := by
  simp only [cliffordProductRowMatrix, of_apply, Equiv.symm_apply_apply]
  rw [orderedProduct_row_empty_eq_vecMul]
  have := isHomogeneousRowVector_vecMul_list_prod ((I.sort (· ≤ ·)).map γ) (by
    intro M hM
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hM
    exact hγ i) 0 _ isHomogeneousRowVector_zero_single
  rw [List.length_map, Finset.length_sort, zero_add] at this
  exact this (ix n J) (by rw [Equiv.symm_apply_apply]; exact fun e => h e.symm)

theorem row_single (γ : Fin n → SpinorMatrix R n) (i : Fin n) : cliffordProductRowMatrix γ (ix n {i}) = γ i (oo n) := by
  show pr γ ((ix n).symm (ix n {i})) (oo n) = _
  rw [Equiv.symm_apply_apply]
  simp [pr, Finset.sort_singleton]

theorem row_mul (A B : SpinorMatrix R n) (i : Fin (2 ^ n)) : (A * B) i = A i ᵥ* B := by
  funext j; simp [Matrix.mul_apply, vecMul, dotProduct]

theorem one_row (i : Fin (2 ^ n)) : (1 : SpinorMatrix R n) i = Pi.single i 1 := by
  funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem mul_row_empty_of_row_eq_single {A B : SpinorMatrix R n} (hA : A (oo n) = Pi.single (oo n) 1) : (A * B) (oo n) = B (oo n) := by
  rw [row_mul, hA, single_one_vecMul]; rfl

end GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
