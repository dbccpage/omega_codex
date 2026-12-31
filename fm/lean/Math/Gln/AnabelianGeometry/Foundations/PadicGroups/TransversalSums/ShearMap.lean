import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.PeriodicSum

noncomputable section

open Classical

namespace PadicSections.G.PadicShearMap

open PadicSections.G.PeriodicSumBox

variable {l : ℕ} [Fact l.Prime] {r : ℕ}

def am (u : Fin r → ℤ_[l]) (i : Fin r) (c : Fin r → ℤ_[l]) : Fin r → ℤ_[l] :=
  c + c i • (u - Pi.single i 1)

def ai (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (y : Fin r → ℤ_[l]) : Fin r → ℤ_[l] :=
  y - (y i * ui) • (u - Pi.single i 1)

theorem am_add (u : Fin r → ℤ_[l]) (i : Fin r) (c c' : Fin r → ℤ_[l]) :
    am u i (c + c') = am u i c + am u i c' := by
  simp only [am, Pi.add_apply, add_smul]; abel

theorem am_sub (u : Fin r → ℤ_[l]) (i : Fin r) (c c' : Fin r → ℤ_[l]) :
    am u i (c - c') = am u i c - am u i c' := by
  simp only [am, Pi.sub_apply, sub_smul]; abel

theorem am_smul (u : Fin r → ℤ_[l]) (i : Fin r) (a : ℤ_[l]) (c : Fin r → ℤ_[l]) :
    am u i (a • c) = a • am u i c := by
  simp only [am, Pi.smul_apply, smul_eq_mul, smul_add, mul_smul]

theorem shear_ai_smul (u : Fin r → ℤ_[l]) (i : Fin r) (ui a : ℤ_[l]) (y : Fin r → ℤ_[l]) :
    ai u i ui (a • y) = a • ai u i ui y := by
  simp only [ai, Pi.smul_apply, smul_eq_mul, smul_sub, mul_assoc, mul_smul]

theorem shearMap_shearInverse₂ (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (hu : u i * ui = 1)
    (y : Fin r → ℤ_[l]) : am u i (ai u i ui y) = y := by
  have hci : ai u i ui y i = y i * ui := by
    simp only [ai, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    linear_combination (-(y i)) * hu
  rw [am, hci, ai]; abel

theorem shear_ai_am_eq_self (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (hu : u i * ui = 1)
    (c : Fin r → ℤ_[l]) : ai u i ui (am u i c) = c := by
  have hci : am u i c i * ui = c i := by
    simp only [am, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    linear_combination (c i) * hu
  rw [ai, hci, am]; abel

theorem am_single (u : Fin r → ℤ_[l]) (i : Fin r) : am u i (Pi.single i 1) = u := by
  simp [am]

def cf (c : Fin r → ℕ) : Fin r → ℤ_[l] := fun j => ((c j : ℕ) : ℤ_[l])

theorem pow_iff (x : Multiplicative (Fin r → ℤ_[l])) (y : Fin r → ℤ_[l]) (n : ℕ) :
    x = Multiplicative.ofAdd y ^ l ^ n ↔ Multiplicative.toAdd x = (l : ℤ_[l]) ^ n • y := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_pow, toAdd_ofAdd,
    ← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow]

theorem key_uniq (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (hu : u i * ui = 1) {m M : ℕ}
    (hmM : m ≤ M) (c c' : Fin r → ℕ) (hc : ∀ j, c j < l ^ (M - m)) (hc' : ∀ j, c' j < l ^ (M - m))
    (s : Fin r → ℤ_[l])
    (h : (l : ℤ_[l]) ^ m • am u i (cf c) - (l : ℤ_[l]) ^ m • am u i (cf c') = (l : ℤ_[l]) ^ M • s) :
    c = c' := by
  have hM : (l : ℤ_[l]) ^ M = (l : ℤ_[l]) ^ m * (l : ℤ_[l]) ^ (M - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmM]
  rw [hM, mul_smul, ← smul_sub] at h
  have h1 := smul_cancel m h
  rw [← am_sub] at h1
  have h2 : cf c - cf c' = (l : ℤ_[l]) ^ (M - m) • ai u i ui s := by
    rw [← shear_ai_smul, ← h1, shear_ai_am_eq_self u i ui hu]
  funext j
  have h3 := congrFun h2 j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cf] at h3
  exact box_uniq (M - m) (hc j) (hc' j) _ h3

theorem key_ex (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (hu : u i * ui = 1) {m M : ℕ}
    (hmM : m ≤ M) (x : Fin r → ℤ_[l]) :
    ∃ c : Fin r → ℕ, (∀ j, c j < l ^ (M - m)) ∧ ∃ s : Fin r → ℤ_[l],
      (l : ℤ_[l]) ^ m • x - (l : ℤ_[l]) ^ m • am u i (cf c) = (l : ℤ_[l]) ^ M • s := by
  choose c hc w hw using fun j => box_ex (l := l) (M - m) (ai u i ui x j)
  refine ⟨c, hc, am u i w, ?_⟩
  have h1 : ai u i ui x - cf c = (l : ℤ_[l]) ^ (M - m) • w := by
    funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cf]; exact hw j
  have hM : (l : ℤ_[l]) ^ M = (l : ℤ_[l]) ^ m * (l : ℤ_[l]) ^ (M - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmM]
  conv_lhs => rw [← shearMap_shearInverse₂ u i ui hu x]
  rw [← smul_sub, ← am_sub, h1, am_smul, hM, mul_smul]

end PadicSections.G.PadicShearMap
