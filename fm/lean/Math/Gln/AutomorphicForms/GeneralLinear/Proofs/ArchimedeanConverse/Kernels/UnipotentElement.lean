import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.Differences

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelRapidDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}

def tu (i j : Fin n) (h : i ≠ j) (s : ℝ) : GL (Fin n) ℝ :=
  ⟨transvection i j s, transvection i j (-s), by rw [transvection_mul_transvection_same (h := h)]; simp,
    by rw [transvection_mul_transvection_same (h := h)]; simp⟩

lemma transvection_val₃ (i j : Fin n) (h : i ≠ j) (s : ℝ) (a b : Fin n) :
    (tu i j h s).val a b = (if a = b then 1 else 0) + if i = a ∧ j = b then s else 0 := by
  simp [tu, transvection, Matrix.one_apply, Matrix.single_apply]

variable (i : Fin n) (hi : i.val + 1 < n)

lemma nx : i ≠ (⟨i.val + 1, hi⟩ : Fin n) := by
  intro h; have := congrArg Fin.val h; simp at this

lemma uni_tu (s : ℝ) : Uni (tu i ⟨i.val + 1, hi⟩ (nx i hi) s) := by
  intro a b hab
  rw [transvection_val₃]
  have : ¬ (i = a ∧ (⟨i.val + 1, hi⟩ : Fin n) = b) := by
    rintro ⟨rfl, rfl⟩
    have : i.val + 1 ≤ i.val := hab
    omega
  simp [this]

lemma sup_zero_tu (s : ℝ) : sup 0 (tu i ⟨i.val + 1, hi⟩ (nx i hi) s) = s := by
  unfold sup
  rw [Finset.sum_eq_single i, Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin n)]
  · rw [transvection_val₃]; simp [nx i hi]
  · intro b _ hb
    split_ifs with h
    · exact absurd (Fin.ext h.2.symm) hb
    · rfl
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · rw [transvection_val₃]
      have h1 : a ≠ b := by intro e; rw [e] at h; omega
      simp [h1, Ne.symm ha]
    · rfl
  · simp

lemma dg_mul_tu (t : Fin n → ℝˣ) (s : ℝ) :
    dg t * tu i ⟨i.val + 1, hi⟩ (nx i hi) s = tu i ⟨i.val + 1, hi⟩ (nx i hi) ((rt t i).val * s) * dg t := by
  apply Units.ext
  ext a b
  have e1 : (dg t * tu i ⟨i.val + 1, hi⟩ (nx i hi) s).val a b = (t a).val * (tu i ⟨i.val + 1, hi⟩ (nx i hi) s).val a b := by
    show ((diagonal fun i => (t i).val : Matrix (Fin n) (Fin n) ℝ) * (tu i ⟨i.val + 1, hi⟩ (nx i hi) s).val) a b = _
    rw [Matrix.diagonal_mul]
  have e2 : (tu i ⟨i.val + 1, hi⟩ (nx i hi) ((rt t i).val * s) * dg t).val a b =
      (tu i ⟨i.val + 1, hi⟩ (nx i hi) ((rt t i).val * s)).val a b * (t b).val := by
    show ((tu i ⟨i.val + 1, hi⟩ (nx i hi) ((rt t i).val * s)).val * (diagonal fun i => (t i).val : Matrix (Fin n) (Fin n) ℝ)) a b = _
    rw [Matrix.mul_diagonal]
  rw [e1, e2, transvection_val₃, transvection_val₃]
  by_cases h : i = a ∧ (⟨i.val + 1, hi⟩ : Fin n) = b
  · obtain ⟨rfl, rfl⟩ := h
    have hne := (t ⟨i.val + 1, hi⟩).ne_zero
    simp [nx i hi, rt, hi]
    field_simp
  · by_cases hab : a = b
    · subst hab; simp [h]
    · simp [h, hab]

lemma conj_ent (h : GL (Fin n) ℝ) (j : Fin n) (hij : i ≠ j) (s : ℝ) (a b : Fin n) :
    ((h⁻¹ * tu i j hij s * h).val - 1) a b = s * (h.inv a i * h.val j b) := by
  have e : (h⁻¹ * tu i j hij s * h).val = 1 + h.inv * Matrix.single i j s * h.val := by
    show h.inv * (1 + Matrix.single i j s) * h.val = _
    rw [mul_add, add_mul, mul_one, h.inv_val]
  rw [e, add_sub_cancel_left, Matrix.mul_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  ring

lemma prod_le (a R : ℝ) (x : Fin n → ℝ) (hx : ∀ i, 1 ≤ x i) (ha : 0 ≤ a) (h0 : a ≤ R) (h : ∀ i, a * x i ^ n ≤ R) :
    a * ∏ i, x i ≤ R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h0
  · obtain ⟨i0, _, hmax⟩ := Finset.exists_max_image Finset.univ x ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have : ∏ i, x i ≤ x i0 ^ n := by
      calc ∏ i, x i ≤ ∏ _i : Fin n, x i0 :=
            Finset.prod_le_prod₀ (fun i _ => le_trans zero_le_one (hx i)) fun i hi => hmax i hi
        _ = x i0 ^ n := by simp
    exact (mul_le_mul_of_nonneg_left this ha).trans (h i0)

lemma ek_half_eq_neg_one : ek ((1 / 2 : ℝ)) = -1 := by
  have : dd ℝ = 1 := by simp [dd]
  unfold ek
  rw [this]
  have e : (2 * (Real.pi : ℂ) * I * ((1 : ℕ) : ℂ) * ((RCLike.re (1 / 2 : ℝ) : ℝ) : ℂ)) = Real.pi * I := by
    simp; ring
  rw [e, Complex.exp_pi_mul_I]

end GeneralLinearForms.Proofs₂.KernelRapidDecay
