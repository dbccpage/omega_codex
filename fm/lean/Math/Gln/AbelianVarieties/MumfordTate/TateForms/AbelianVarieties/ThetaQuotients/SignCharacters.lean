import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.QuasiPeriodicity

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem intVectorCast_add {m : ℕ} (a b : Fin m → ℤ) : zc (a + b) = zc a + zc b := by
  ext i; simp [zc]

theorem intVectorCast_sub {m : ℕ} (a b : Fin m → ℤ) : zc (a - b) = zc a - zc b := by
  ext i; simp [zc]

theorem intMatrixForm_add_left {m : ℕ} (E : Matrix (Fin m) (Fin m) ℤ) (x y z : Fin m → ℂ) :
    IntMatrixBilinearForm E (x + y) z = IntMatrixBilinearForm E x z + IntMatrixBilinearForm E y z := by
  simp only [IntMatrixBilinearForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem intMatrixForm_add_right {m : ℕ} (E : Matrix (Fin m) (Fin m) ℤ) (x y z : Fin m → ℂ) :
    IntMatrixBilinearForm E x (y + z) = IntMatrixBilinearForm E x y + IntMatrixBilinearForm E x z := by
  simp only [IntMatrixBilinearForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem intMatrixForm_sub_left {m : ℕ} (E : Matrix (Fin m) (Fin m) ℤ) (x y z : Fin m → ℂ) :
    IntMatrixBilinearForm E (x - y) z = IntMatrixBilinearForm E x z - IntMatrixBilinearForm E y z := by
  simp only [IntMatrixBilinearForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem intMatrixForm_sub_right {m : ℕ} (E : Matrix (Fin m) (Fin m) ℤ) (x y z : Fin m → ℂ) :
    IntMatrixBilinearForm E x (y - z) = IntMatrixBilinearForm E x y - IntMatrixBilinearForm E x z := by
  simp only [IntMatrixBilinearForm, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem intMatrixForm_smul_left {m : ℕ} (E : Matrix (Fin m) (Fin m) ℤ) (c : ℂ) (x z : Fin m → ℂ) :
    IntMatrixBilinearForm E (c • x) z = c * IntMatrixBilinearForm E x z := by
  simp only [IntMatrixBilinearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem intMatrixForm_smul_right {m : ℕ} (E : Matrix (Fin m) (Fin m) ℤ) (c : ℂ) (x z : Fin m → ℂ) :
    IntMatrixBilinearForm E x (c • z) = c * IntMatrixBilinearForm E x z := by
  simp only [IntMatrixBilinearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_mul_mul_of_factor_cancel {c1 c2 c3 e1 e2 e3 d p : ℂ} (hp : p ≠ 0) (he : e1 ≠ 0)
    (h : c2 * e2 * (c3 * e3 * p) = c1 * e1 * p) (hed : e2 * e3 = e1 * d) : c1 = c2 * c3 * d := by
  have h' : (c1 - c2 * c3 * d) * e1 * p = 0 := by linear_combination -h + c2 * c3 * p * hed
  simpa [sub_eq_zero, he, hp] using h'

theorem quotient_pow_eight_eq_of_pow_eight_eq_one {c1 c2 c3 c4 e1 e2 e3 e4 p1 p2 p3 p4 : ℂ} (h1 : c1 ^ 8 = 1) (h2 : c2 ^ 8 = 1)
    (h3 : c3 ^ 8 = 1) (h4 : c4 ^ 8 = 1) (he : e1 * e2 = e3 ^ 2 * e4 ^ 2) (h3' : e3 ≠ 0) (h4' : e4 ≠ 0) :
    (c1 * e1 * p1 * (c2 * e2 * p2) / ((c3 * e3 * p3) ^ 2 * (c4 * e4 * p4) ^ 2)) ^ 8 =
      (p1 * p2 / (p3 ^ 2 * p4 ^ 2)) ^ 8 := by
  have hq : c1 * e1 * p1 * (c2 * e2 * p2) / ((c3 * e3 * p3) ^ 2 * (c4 * e4 * p4) ^ 2) =
      c1 * c2 / (c3 ^ 2 * c4 ^ 2) * (p1 * p2 / (p3 ^ 2 * p4 ^ 2)) * ((e1 * e2) * (e3 ^ 2 * e4 ^ 2)⁻¹) := by
    ring
  have hc : (c1 * c2 / (c3 ^ 2 * c4 ^ 2)) ^ 8 = c1 ^ 8 * c2 ^ 8 / ((c3 ^ 8) ^ 2 * (c4 ^ 8) ^ 2) := by ring
  rw [hq, he, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ h3') (pow_ne_zero _ h4')), mul_one, mul_pow, hc,
    h1, h2, h3, h4]
  norm_num

theorem Raw.Fam.signs (h : Φ.Fam l) : ∃ χ : Φ.ι ⊕ Fin g → (Fin (g + g) → ℤ) → ℂ, Chr χ ∧ ∀ τ ∈ Φ.T, (∃ x, Φ.Ψ Φ.o x τ 0 ≠ 0) ∧ ∀ x a,
    (Φ.Ψ Φ.o (x + zc a) τ 0 = 0 ↔ Φ.Ψ Φ.o x τ 0 = 0) ∧ (∀ s, thetaQuotientCoordinate Φ s (x + zc a) τ = χ s a * thetaQuotientCoordinate Φ s x τ) ∧
    ∀ ε x' a', ad Φ ε (.inl Φ.o) (x + zc a) (x' + zc a') τ ^ 8 = ad Φ ε (.inl Φ.o) x x' τ ^ 8 := by
  classical
  choose ep hε8 hε1 hεr using fun i m => theta_quasiperiodic_eighth_root_of_unity h i m
  have hne : ∀ i m, ep i m ≠ 0 := fun i m h0 => by
    have := hε8 i m
    rw [h0, zero_pow (by norm_num)] at this
    exact zero_ne_one this
  have hpos : ∀ τ ∈ Φ.T, ∃ x, Φ.Ψ Φ.o x τ 0 ≠ 0 := by
    intro τ hτ
    obtain ⟨Θ, ho, -, hP, -, hθ⟩ := h.klein τ hτ
    obtain ⟨z, hz⟩ := Θ.ne
    obtain ⟨y, hy⟩ := Θ.onto z
    have hz' : Φ.θ Φ.o τ z ≠ 0 := by
      rw [ho, hθ] at hz
      exact hz
    rw [hP] at hy
    refine ⟨rc y, ?_⟩
    simp only [Raw.Ψ, add_zero, hy]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz'
  have hmul : ∀ j τ0, τ0 ∈ Φ.T → ∀ x0, Φ.Ψ j x0 τ0 0 ≠ 0 → ∀ a b,
      ep j (a + b) = ep j a * ep j b * exp (↑Real.pi * I * IntMatrixBilinearForm Φ.E (zc b) (zc a)) := by
    intro j τ0 hτ0 x0 hx0 a b
    have h1 := hεr j (a + b) τ0 hτ0 x0 0
    rw [show x0 + zc (a + b) = x0 + zc b + zc a by rw [intVectorCast_add]; abel,
      hεr j a τ0 hτ0 (x0 + zc b) 0, hεr j b τ0 hτ0 x0 0] at h1
    refine eq_mul_mul_of_factor_cancel hx0 (Complex.exp_ne_zero _) h1 ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [intVectorCast_add, intMatrixForm_add_left, intMatrixForm_add_right]
    ring
  refine ⟨fun s a => Sum.elim (fun i => if (∃ τ ∈ Φ.T, ∃ x, Φ.Ψ i x τ 0 ≠ 0) then ep i a / ep Φ.o a else 1)
    (fun _ => 1) s, ?_, ?_⟩
  · unfold Chr
    intro s a b
    cases s with
    | inl i =>
      simp only [Sum.elim_inl]
      split_ifs with hC
      · obtain ⟨τ0, hτ0, x0, hx0⟩ := hC
        obtain ⟨x1, hx1⟩ := hpos τ0 hτ0
        refine ⟨?_, ?_⟩
        · rw [hmul i τ0 hτ0 x0 hx0, hmul Φ.o τ0 hτ0 x1 hx1,
            mul_div_mul_right _ _ (Complex.exp_ne_zero _), mul_div_mul_comm]
        · rw [div_pow, hε8 i a, hε8 Φ.o a, div_one]
      · simp
    | inr k => simp
  · intro τ hτ
    refine ⟨hpos τ hτ, fun x a => ⟨?_, ?_, ?_⟩⟩
    · rw [hεr Φ.o a τ hτ x 0]
      simp [hne Φ.o a]
    · intro s
      cases s with
      | inl i =>
        simp only [thetaQuotientCoordinate, nu, Sum.elim_inl]
        split_ifs with hC
        · rw [hεr i a τ hτ x 0, hεr Φ.o a τ hτ x 0, mul_div_mul_comm,
            mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
        · push_neg at hC
          rw [hC τ hτ, hC τ hτ]
          simp
      | inr k =>
        simp only [thetaQuotientCoordinate, nu, Sum.elim_inr]
        have hf : Φ.Ψ Φ.o (x + zc a) τ =
            (ep Φ.o a * exp (↑Real.pi * I * IntMatrixBilinearForm Φ.E x (zc a))) • Φ.Ψ Φ.o x τ :=
          funext fun b => by simp only [Pi.smul_apply, smul_eq_mul]; exact hεr Φ.o a τ hτ x b
        rw [hf]
        simp only [pd, fderiv_const_smul_field, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          one_mul]
        exact mul_div_mul_left _ _ (mul_ne_zero (hne _ _) (Complex.exp_ne_zero _))
    · intro e x' a'
      simp only [ad, nu, Sum.elim_inl]
      have hu : ((e : ℤ) : ℂ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or e with h0 | h0 <;> simp [h0]
      have hsm : ∀ v : Fl g, e • v = ((e : ℤ) : ℂ) • v := fun v => by
        rw [Units.smul_def, Int.cast_smul_eq_zsmul]
      have hzs : ∀ m : Fin (g + g) → ℤ, zc (e • m) = ((e : ℤ) : ℂ) • zc m := by
        intro m
        ext i
        simp [zc, Units.smul_def]
      have k1 : x + zc a + e • (x' + zc a') = (x + e • x') + zc (a + e • a') := by
        rw [hsm, hsm, intVectorCast_add, hzs, smul_add]
        abel
      have k2 : x + zc a - e • (x' + zc a') = (x - e • x') + zc (a - e • a') := by
        rw [hsm, hsm, intVectorCast_sub, hzs, smul_add]
        abel
      rw [k1, k2, hεr Φ.o (a + e • a') τ hτ (x + e • x') 0, hεr Φ.o (a - e • a') τ hτ (x - e • x') 0,
        hεr Φ.o a τ hτ x 0, hεr Φ.o a' τ hτ x' 0]
      refine quotient_pow_eight_eq_of_pow_eight_eq_one (hε8 _ _) (hε8 _ _) (hε8 _ _) (hε8 _ _) ?_ (Complex.exp_ne_zero _)
        (Complex.exp_ne_zero _)
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [intVectorCast_add, intVectorCast_sub, hzs, hsm]
      simp only [intMatrixForm_add_left, intMatrixForm_add_right, intMatrixForm_sub_left, intMatrixForm_sub_right, intMatrixForm_smul_left,
        intMatrixForm_smul_right]
      push_cast
      linear_combination (2 * ↑Real.pi * I * IntMatrixBilinearForm Φ.E x' (zc a')) * hu

end MumfordTateTateForms.LG
