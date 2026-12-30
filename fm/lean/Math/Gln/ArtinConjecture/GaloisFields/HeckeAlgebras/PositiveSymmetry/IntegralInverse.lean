import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry

section vm
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {n : Type} [Fintype n] [DecidableEq n]

def HasIntegralValuedEntries (A : Matrix n n K) : Prop := ∀ i j, Valued.v (A i j) ≤ 1
def EntriesValuationLtOne (A : Matrix n n K) : Prop := ∀ i j, Valued.v (A i j) < 1

lemma hasIntegralValuedEntries_mul {A B : Matrix n n K} (hA : HasIntegralValuedEntries A) (hB : HasIntegralValuedEntries B) : HasIntegralValuedEntries (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  exact mul_le_one' (hA i k) (hB k j)

lemma entriesValuationLtOne_mul_of_integral {A B : Matrix n n K} (hA : EntriesValuationLtOne A) (hB : HasIntegralValuedEntries B) : EntriesValuationLtOne (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
  rw [map_mul]
  calc Valued.v (A i k) * Valued.v (B k j) ≤ Valued.v (A i k) * 1 := by gcongr; exact hB k j
    _ < 1 := by rw [mul_one]; exact hA i k

lemma hasIntegralValuedEntries_add {A B : Matrix n n K} (hA : HasIntegralValuedEntries A) (hB : HasIntegralValuedEntries B) : HasIntegralValuedEntries (A + B) := fun i j =>
  (Valued.v.map_add _ _).trans (max_le (hA i j) (hB i j))

lemma hasIntegralValuedEntries_neg {A : Matrix n n K} (hA : HasIntegralValuedEntries A) : HasIntegralValuedEntries (-A) := fun i j => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact hA i j

lemma hasIntegralValuedEntries_sub {A B : Matrix n n K} (hA : HasIntegralValuedEntries A) (hB : HasIntegralValuedEntries B) : HasIntegralValuedEntries (A - B) := by
  rw [sub_eq_add_neg]; exact hasIntegralValuedEntries_add hA (hasIntegralValuedEntries_neg hB)

lemma hasIntegralValuedEntries_diagonal (d : n → K) (hd : ∀ i, Valued.v (d i) ≤ 1) : HasIntegralValuedEntries (Matrix.diagonal d) := fun i j => by
  rw [Matrix.diagonal_apply]; split_ifs
  · exact hd i
  · rw [Valuation.map_zero]; exact zero_le'

lemma hasIntegralValuedEntries_one : HasIntegralValuedEntries (1 : Matrix n n K) := by
  rw [← Matrix.diagonal_one]; exact hasIntegralValuedEntries_diagonal _ fun _ => by rw [Valuation.map_one]

theorem exists_integral_inverse_one_sub {Z : Matrix n n K} (hZ : EntriesValuationLtOne Z) : ∃ F, (1 - Z) * F = 1 ∧ HasIntegralValuedEntries F := by
  let O : Subring K := (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).integer
  let Z' : Matrix n n O := fun i j => ⟨Z i j, (Valuation.mem_integer_iff _ _).2 (hZ i j).le⟩
  let I : Ideal O :=
    { carrier := {x | Valued.v (x : K) < 1}
      add_mem' := fun {a b} ha hb => by
        show Valued.v ((a + b : O) : K) < 1
        rw [Subring.coe_add]; exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha hb)
      zero_mem' := by show Valued.v ((0 : O) : K) < 1; rw [Subring.coe_zero, Valuation.map_zero]; exact zero_lt_one
      smul_mem' := fun c x hx => by
        show Valued.v ((c * x : O) : K) < 1
        rw [Subring.coe_mul, map_mul]
        calc Valued.v (c : K) * Valued.v (x : K) ≤ 1 * Valued.v (x : K) := by
              gcongr; exact (Valuation.mem_integer_iff _ _).1 c.2
          _ < 1 := by rw [one_mul]; exact hx }
  have hmap : O.subtype.mapMatrix (1 - Z') = 1 - Z := by
    rw [map_sub, map_one]; rfl
  have hq : (Ideal.Quotient.mk I).mapMatrix (1 - Z') = 1 := by
    rw [map_sub, map_one]
    have : (Ideal.Quotient.mk I).mapMatrix Z' = 0 := by
      ext i j
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hZ i j)
    rw [this, sub_zero]
  have hd : Ideal.Quotient.mk I (1 - Z').det = Ideal.Quotient.mk I 1 := by
    rw [RingHom.map_det, hq, Matrix.det_one, map_one]
  have hd1 : Valued.v (((1 - Z').det : O) : K) = 1 := by
    have h := Ideal.Quotient.eq.1 hd
    have h2 : Valued.v ((((1 - Z').det : O) : K) - 1) < 1 := by
      have : Valued.v (((1 - Z').det - 1 : O) : K) < 1 := h
      simpa using this
    have e : (((1 - Z').det : O) : K) = ((((1 - Z').det : O) : K) - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_one]; exact h2), Valuation.map_one]
  have hdet : (1 - Z).det = (((1 - Z').det : O) : K) := by
    rw [← hmap, ← RingHom.map_det]; rfl
  have hne : (1 - Z).det ≠ 0 := by
    rw [hdet]; intro h0; rw [h0, Valuation.map_zero] at hd1; exact zero_ne_one hd1
  refine ⟨((1 - Z).det)⁻¹ • (1 - Z).adjugate, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet, hd1, inv_one, one_mul, ← hmap,
      ← RingHom.map_adjugate]
    exact (Valuation.mem_integer_iff _ _).1 ((1 - Z').adjugate i j).2

end vm
end ArtinGaloisProofs.PositiveMonoidSymmetry
