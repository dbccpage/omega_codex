import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
set_option autoImplicit false
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CauchyIdentityIntegerWeights
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory

def ex {m : ℕ} (b : Fin m → ℕ) : Fin (m + 1) → ℤ := fun i => if h : i.val < m then (b ⟨i.val, h⟩ : ℤ) else 0

theorem lastEntry_eq_apply_last {n : ℕ} (μ : Fin (n + 1) → ℤ) : lastZ μ = μ (Fin.last n) := by
  rw [lastZ, dotProduct, Fin.sum_univ_castSucc]
  rw [sum_eq_zero (fun i _ => by
    have := i.isLt
    simp only [eA, Fin.val_castSucc]
    rw [if_neg (by omega)]; simp)]
  simp [eA]

theorem schur_sh {n : ℕ} (μ : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℂ) (hy : ∀ i, y i ≠ 0) :
    schur (fun i => μ i + 1) y = (∏ i, y i) * schur μ y := by
  have hp : (∏ i, y i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hy i
  unfold schur
  simp only [lastEntry_eq_apply_last]
  rw [zpow_add₀ hp, zpow_one]
  have e : ∀ i j : Fin (n + 1), μ i + 1 - (μ (Fin.last n) + 1) - (i : ℤ) + (j : ℤ) =
      μ i - μ (Fin.last n) - (i : ℤ) + (j : ℤ) := fun i j => by ring
  simp only [e]; ring

theorem ex_anti {m : ℕ} {b : Fin m → ℕ} (hb : Antitone b) : Antitone (ex b) := fun i j h => by
  have h' : i.val ≤ j.val := h
  simp only [ex]
  by_cases hj : j.val < m
  · have hi : i.val < m := by omega
    rw [dif_pos hi, dif_pos hj]; exact_mod_cast hb (show (⟨i.val, hi⟩ : Fin m) ≤ ⟨j.val, hj⟩ from h')
  · rw [dif_neg hj]; split_ifs <;> simp

theorem ex_last {m : ℕ} (b : Fin m → ℕ) : ex b (Fin.last m) = 0 := by simp [ex]

theorem ex_cs {m : ℕ} (b : Fin m → ℕ) (i : Fin m) : ex b (Fin.castSucc i) = b i := by simp [ex]

theorem sum_ex {m : ℕ} (b : Fin m → ℕ) : ∑ i, ex b i = ∑ i, (b i : ℤ) := by
  rw [Fin.sum_univ_castSucc, ex_last, add_zero]
  exact sum_congr rfl fun i _ => ex_cs b i

def S0 (n : ℕ) : Set (Dom (n + 1)) := {μ | lastZ μ.1 = 0}

def eB (m : ℕ) : {b : Fin m → ℕ // Antitone b} ≃ S0 m where
  toFun b := ⟨⟨ex b.1, ex_anti b.2, by rw [lastEntry_eq_apply_last, ex_last]⟩, by simp only [S0, Set.mem_ofPred_eq, lastEntry_eq_apply_last, ex_last]⟩
  invFun μ := ⟨fun i => (μ.1.1 (Fin.castSucc i)).toNat, fun i j h => by
    have := μ.1.2.1 (Fin.castSucc_le_castSucc_iff.2 h)
    have := μ.1.nonneg (Fin.castSucc j)
    (try simp only); omega⟩
  left_inv b := Subtype.ext (funext fun i => by simp only [ex_cs]; rfl)
  right_inv μ := by
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    have l0 : μ.1.1 (Fin.last m) = 0 := by have := μ.2; simp only [S0, Set.mem_ofPred_eq, lastEntry_eq_apply_last] at this; exact this
    simp only [ex]
    split_ifs with h
    · have := μ.1.nonneg i
      have e : (Fin.castSucc (⟨i.val, h⟩ : Fin m)) = i := Fin.ext rfl
      rw [e]; omega
    · have e : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
      rw [e, l0]

def eC (m : ℕ) : Dom (m + 1) ≃ ((S0 m)ᶜ : Set (Dom (m + 1))) where
  toFun μ := ⟨⟨fun i => μ.1 i + 1, fun i j h => by have := μ.2.1 h; (try simp only); omega, by
      rw [lastEntry_eq_apply_last]; have := μ.nonneg (Fin.last m); (try simp only); omega⟩, by
      simp only [S0, Set.mem_compl_iff, Set.mem_ofPred_eq, lastEntry_eq_apply_last]; have := μ.nonneg (Fin.last m); omega⟩
  invFun ν := ⟨fun i => ν.1.1 i - 1, ⟨fun i j h => by have := ν.1.2.1 h; (try simp only); omega, by
      have h1 := ν.2; have h2 := ν.1.2.2
      simp only [S0, Set.mem_compl_iff, Set.mem_ofPred_eq, lastEntry_eq_apply_last] at h1 h2 ⊢; omega⟩⟩
  left_inv μ := Subtype.ext (funext fun i => by simp)
  right_inv ν := Subtype.ext (Subtype.ext (funext fun i => by simp))

end ArtinGaloisProofs.CauchyIdentityIntegerWeights
