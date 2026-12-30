import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.LeftDerivatives

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {n : ℕ}

theorem single_mul_single_eq_zero_of_ne {i j k l : Fin n} (h : j ≠ k) (c d : ℂ) : single i j c * single k l d = 0 := single_mul_single_of_ne c i j k h d
theorem single_mul_single_same_index (i j k : Fin n) (c d : ℂ) : single i j c * single j k d = single i k (c * d) := single_mul_single_same c i j k d
theorem single_low {a b i j : Fin n} (hab : a < b) (hji : j ≤ i) (z : ℂ) : single a b z i j = 0 := by
  rw [single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact absurd hab (not_lt.2 hji)

theorem m1 (el : ElementaryMatricesGenerateUnipotent) {q p : Fin n} (h : q ≠ p) (w : ℂ) (t : Fin n → ℂˣ) :
    ex (single q p w) * dg t = dg t * ex (single q p ((t p : ℂ) / (t q : ℂ) * w)) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_exp_single_eq_one_add el h, val_exp_single_eq_one_add el h]
  show (1 + single q p w) * diagonal (fun i => (t i : ℂ)) = diagonal (fun i => (t i : ℂ)) * (1 + single q p ((t p : ℂ) / (t q : ℂ) * w))
  rw [add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext i j
  rw [mul_diagonal, diagonal_mul, single_apply, single_apply]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    have := (t q).ne_zero
    field_simp
  · simp

theorem uni_ex (el : ElementaryMatricesGenerateUnipotent) {a b : Fin n} (h : a < b) (z : ℂ) : Uni (ex (single a b z)) := by
  intro i j hji
  rw [val_exp_single_eq_one_add el h.ne, Matrix.add_apply, single_low h hji, add_zero, one_apply]

theorem m2 (el : ElementaryMatricesGenerateUnipotent) {p q a b : Fin n} (hpq : p.val + 1 = q.val) (hab : a < b) (hne : ¬(a = p ∧ b = q)) (w z : ℂ) :
    ∃ nn : GL (Fin n) ℂ, Uni nn ∧ ex (single q p w) * ex (single a b z) = nn * ex (single q p w) := by
  have hqp : q ≠ p := by intro e; rw [e] at hpq; omega
  refine ⟨ex (single q p w) * ex (single a b z) * ex (single q p (-w)), ?_, ?_⟩
  · have hv : (ex (single q p w) * ex (single a b z) * ex (single q p (-w))).val = (1 + single q p w) * (1 + single a b z) * (1 + single q p (-w)) := by
      rw [Units.val_mul, Units.val_mul, val_exp_single_eq_one_add el hqp, val_exp_single_eq_one_add el hqp, val_exp_single_eq_one_add el hab.ne]
    have s0 : single q p w + single q p (-w) = 0 := by rw [← single_add]; simp
    intro i j hji
    rw [hv]
    by_cases ha : a = p
    · subst ha
      have hb : b ≠ q := fun e => hne ⟨rfl, e⟩
      have hqb : q < b := by
        have h1 : a.val < b.val := hab
        have h2 : b.val ≠ q.val := fun e => hb (Fin.ext e)
        show q.val < b.val
        omega
      have e : (1 + single q a w) * (1 + single a b z) * (1 + single q a (-w)) = 1 + single a b z + single q b (w * z) + (single q a w + single q a (-w)) := by
        simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same_index, single_mul_single_eq_zero_of_ne hb, single_mul_single_eq_zero_of_ne hqp.symm, add_zero]
        abel
      rw [e, s0, add_zero, Matrix.add_apply, Matrix.add_apply, single_low hab hji, single_low hqb hji, add_zero, add_zero, one_apply]
    · by_cases hb : b = q
      · subst hb
        have hap : a < p := by
          have h1 : a.val < b.val := hab
          have h2 : a.val ≠ p.val := fun e => ha (Fin.ext e)
          show a.val < p.val
          omega
        have e : (1 + single b p w) * (1 + single a b z) * (1 + single b p (-w)) = 1 + single a b z + single a p (z * -w) + (single b p w + single b p (-w)) := by
          simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same_index, single_mul_single_eq_zero_of_ne (Ne.symm ha), single_mul_single_eq_zero_of_ne hqp.symm, add_zero, zero_mul]
          abel
        rw [e, s0, add_zero, Matrix.add_apply, Matrix.add_apply, single_low hab hji, single_low hap hji, add_zero, add_zero, one_apply]
      · have e : (1 + single q p w) * (1 + single a b z) * (1 + single q p (-w)) = 1 + single a b z + (single q p w + single q p (-w)) := by
          simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_eq_zero_of_ne (Ne.symm ha), single_mul_single_eq_zero_of_ne hb, single_mul_single_eq_zero_of_ne hqp.symm, add_zero, zero_mul]
          abel
        rw [e, s0, add_zero, Matrix.add_apply, single_low hab hji, add_zero, one_apply]
  · rw [mul_assoc _ _ (ex (single q p w)), ex_add el hqp]
    rw [neg_add_cancel, ex_zero el hqp, mul_one]

def tt (p q : Fin n) (d : ℂˣ) : Fin n → ℂˣ := fun i => if i = p then d⁻¹ else if i = q then d else 1

theorem tt_val {p q : Fin n} (h : q ≠ p) (d : ℂˣ) : (dg (tt p q d)).val = 1 + single p p ((d : ℂ)⁻¹ - 1) + single q q ((d : ℂ) - 1) := by
  show diagonal (fun i => ((tt p q d i : ℂˣ) : ℂ)) = _
  ext i j
  simp only [diagonal_apply, Matrix.add_apply, one_apply, single_apply, tt]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : i = p
    · subst h1; simp [h]
    · by_cases h2 : i = q
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · have a1 : ¬(p = i ∧ p = j) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    have a2 : ¬(q = i ∧ q = j) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    simp [hij, a1, a2]

theorem m3 (el : ElementaryMatricesGenerateUnipotent) {p q : Fin n} (h : q ≠ p) (w z : ℂ) (d : ℂˣ) (hd : (d : ℂ) = 1 + w * z) :
    ex (single q p w) * ex (single p q z) = ex (single p q (z * (d : ℂ)⁻¹)) * dg (tt p q d) * ex (single q p (w * (d : ℂ)⁻¹)) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, val_exp_single_eq_one_add el h, val_exp_single_eq_one_add el h, val_exp_single_eq_one_add el h.symm, val_exp_single_eq_one_add el h.symm, tt_val h]
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same_index, single_mul_single_eq_zero_of_ne h, single_mul_single_eq_zero_of_ne h.symm, add_zero, zero_mul, zero_add]
  have hu : (d : ℂ) * (d : ℂ)⁻¹ = 1 := mul_inv_cancel₀ d.ne_zero
  set u := (d : ℂ)⁻¹ with hu'
  have e1 : single p p (u - 1) + single p p (z * u * (w * u)) + single p p (z * u * ((d : ℂ) - 1) * (w * u)) = (0 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← single_add, ← single_add]
    have : u - 1 + z * u * (w * u) + z * u * ((d : ℂ) - 1) * (w * u) = 0 := by
      linear_combination (z * w * u + 1) * hu - u * hd
    rw [this]; simp
  have e2 : single p q (z * u) + single p q (z * u * ((d : ℂ) - 1)) = single p q z := by
    rw [← single_add]; congr 1; linear_combination z * hu
  have e3 : single q p (w * u) + single q p (((d : ℂ) - 1) * (w * u)) = single q p w := by
    rw [← single_add]; congr 1; linear_combination w * hu
  have e4 : single q q ((d : ℂ) - 1) = single q q (w * z) := by rw [hd]; congr 1; ring
  rw [← e2, ← e3, ← e4]
  refine Eq.trans (add_zero _).symm ?_
  rw [← e1]; abel

end GeneralLinearForms.Proofs₂.BolIdentity
