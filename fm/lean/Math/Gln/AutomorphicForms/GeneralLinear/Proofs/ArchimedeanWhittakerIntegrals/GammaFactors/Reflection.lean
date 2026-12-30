import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Complex
open scoped Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorReflection₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def gL (ε : ℕ) (z : ℂ) : ℂ := (Gammaℝ (z + ε))⁻¹
def gR (ε : ℕ) (z : ℂ) : ℂ := I ^ (-(ε : ℤ)) * (Gammaℝ (1 - z + ε))⁻¹

theorem Q1 (p : ℂ) : gL 1 p * gR 0 p = cos (π * p / 2) := by
  have h := Gammaℝ_one_sub_mul_Gammaℝ_one_add p
  unfold gL gR
  have e1 : p + ((1 : ℕ) : ℂ) = 1 + p := by push_cast; ring
  have e2 : 1 - p + ((0 : ℕ) : ℂ) = 1 - p := by push_cast; ring
  rw [e1, e2, ← inv_inv (cos (π * p / 2)), ← h, mul_inv]
  simp [mul_comm]

theorem Q0 (p : ℂ) : gL 0 p * gR 1 p = -I * sin (π * p / 2) := by
  have h := Gammaℝ_one_sub_mul_Gammaℝ_one_add (p - 1)
  unfold gL gR
  have e1 : p + ((0 : ℕ) : ℂ) = 1 + (p - 1) := by push_cast; ring
  have e2 : 1 - p + ((1 : ℕ) : ℂ) = 1 - (p - 1) := by push_cast; ring
  have e3 : sin (π * p / 2) = cos (π * (p - 1) / 2) := by
    rw [← Complex.cos_sub_pi_div_two]; congr 1; ring
  have e4 : I ^ (-((1 : ℕ) : ℤ)) = -I := by simp
  rw [e1, e2, e3, e4, ← inv_inv (cos (π * (p - 1) / 2)), ← h, mul_inv]
  ring

theorem cc (p p' : ℂ) (n : ℕ) (h : p - p' + 1 = -(2 * n)) :
    cos (π * p / 2) * cos (π * p' / 2) + sin (π * p / 2) * sin (π * p' / 2) = 0 := by
  rw [← Complex.cos_sub, Complex.cos_eq_zero_iff]
  exact ⟨-n - 1, by push_cast; linear_combination (π / 2 : ℂ) * h⟩

theorem sc (p p' : ℂ) (n : ℕ) (h : p - p' + 1 + 1 = -(2 * n)) :
    sin (π * p / 2) * cos (π * p' / 2) - cos (π * p / 2) * sin (π * p' / 2) = 0 := by
  rw [← Complex.sin_sub, Complex.sin_eq_zero_iff]
  exact ⟨-n - 1, by push_cast; linear_combination (π / 2 : ℂ) * h⟩

theorem P (ε ε' : ℕ) (hε : ε ≤ 1) (hε' : ε' ≤ 1) (p p' : ℂ) (n : ℕ)
    (h : p - p' + 1 + ((if ε = ε' then 0 else 1 : ℕ) : ℂ) = -(2 * n)) :
    gL ε p * gL ε' p' * (gR (1 - ε) p * gR (1 - ε') p') = gL (1 - ε) p * gL (1 - ε') p' * (gR ε p * gR ε' p') := by
  have hI : I * I = -1 := I_mul_I
  interval_cases ε <;> interval_cases ε' <;> simp at h <;> simp only [Nat.sub_zero, Nat.sub_self]
  · have := cc p p' n h
    linear_combination (exp := 1) (gL 0 p' * gR 1 p') * Q0 p + (-I * sin (π * p / 2)) * Q0 p' - (gL 1 p' * gR 0 p') * Q1 p
      - cos (π * p / 2) * Q1 p' - this + sin (π * p / 2) * sin (π * p' / 2) * hI
  · have := sc p p' n h
    linear_combination (gL 1 p' * gR 0 p') * Q0 p + (-I * sin (π * p / 2)) * Q1 p' - (gL 0 p' * gR 1 p') * Q1 p
      - cos (π * p / 2) * Q0 p' - I * this
  · have := sc p p' n h
    linear_combination (gL 0 p' * gR 1 p') * Q1 p + (cos (π * p / 2)) * Q0 p' - (gL 1 p' * gR 0 p') * Q0 p
      + I * sin (π * p / 2) * Q1 p' + I * this
  · have := cc p p' n h
    linear_combination (gL 1 p' * gR 0 p') * Q1 p + (cos (π * p / 2)) * Q1 p' - (gL 0 p' * gR 1 p') * Q0 p
      + I * sin (π * p / 2) * Q0 p' + this - sin (π * p / 2) * sin (π * p' / 2) * hI

theorem main : St_flip := by
  intro 𝕜 _ hd x x' y hL s
  have W : ∀ i : ℤ, wt 𝕜 i = (i % 2).toNat := fun i => by simp [wt, hd]
  have iLe : ∀ (i : ℤ) (z : ℂ), iL 𝕜 (i, z) = gL (i % 2).toNat z := fun i z => by simp [iL, hd, W, gL]
  have iRe : ∀ (i : ℤ) (z : ℂ), iR 𝕜 (i, z) = gR (i % 2).toNat z := fun i z => by
    have : (-i % 2).toNat = (i % 2).toNat := by omega
    simp [iR, iLe, W, gL, gR, this]
  have hEL : ∀ a b : CharacterEntry, GaussianGammaProductLeft 𝕜 {a, b} s =
      (exp ((s + a.2) ^ 2) * gL (a.1 % 2).toNat (s + a.2)) * (exp ((s + b.2) ^ 2) * gL (b.1 % 2).toNat (s + b.2)) :=
    fun a b => by simp [GaussianGammaProductLeft, Multiset.insert_eq_cons, iLe]
  have hER : ∀ a b : CharacterEntry, GaussianGammaProductRight 𝕜 {a, b} s =
      (exp ((s + a.2) ^ 2) * gR (a.1 % 2).toNat (s + a.2)) * (exp ((s + b.2) ^ 2) * gR (b.1 % 2).toNat (s + b.2)) :=
    fun a b => by simp [GaussianGammaProductRight, Multiset.insert_eq_cons, iRe]
  unfold IsLinkedBelow at hL
  have hL' : iL 𝕜 ((x - x' + (0, 1)).1, (x - x' + (0, 1)).2) = 0 := hL
  rw [iLe, gL, inv_eq_zero, Gammaℝ_eq_zero_iff] at hL'
  obtain ⟨n, hn⟩ := hL'
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero] at hn
  rw [hEL, hER, hEL, hER]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  set ε := ((x.1 + y.1) % 2).toNat with hε
  set ε' := ((x'.1 + y.1) % 2).toNat with hε'
  have f1 : ((x.1 + y.1 + 1) % 2).toNat = 1 - ε := by omega
  have f2 : ((x'.1 + y.1 + 1) % 2).toNat = 1 - ε' := by omega
  have f3 : ((x.1 - x'.1) % 2).toNat = if ε = ε' then 0 else 1 := by split_ifs <;> omega
  rw [f1, f2]
  rw [f3] at hn
  have := P ε ε' (by omega) (by omega) (s + (x.2 + y.2)) (s + (x'.2 + y.2)) n (by rw [← hn]; ring)
  linear_combination (exp ((s + (x.2 + y.2)) ^ 2) * exp ((s + (x'.2 + y.2)) ^ 2)) ^ 2 * this

end GeneralLinearForms.Proofs₂.GammaFactorReflection₂
