import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

section pure
variable {R : Type} [CommRing R] {n : ℕ}

def ElementaryNilpotent (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R := of fun a b => if a.val = 0 ∧ b.val = 1 then t else 0

theorem Nn_apply (t : R) (a b : Fin n) : ElementaryNilpotent n t a b = if a.val = 0 ∧ b.val = 1 then t else 0 := rfl

theorem blk_eq (t : R) : blk (n := n) (i := 1) (fun p => if p.1.2.val = 1 then (fun _ : Fin 1 => t) ⟨p.1.1, p.2.1⟩ else 0) = ElementaryNilpotent n t := by
  ext a b
  rw [Nn_apply]
  simp only [blk, of_apply]
  by_cases h : a.val = 0 ∧ b.val = 1
  · have h' : a.val < 1 ∧ 1 ≤ b.val := by omega
    rw [dif_pos h', if_pos h, if_pos h.2]
  · rw [if_neg h]
    by_cases h' : a.val < 1 ∧ 1 ≤ b.val
    · have : ¬ b.val = 1 := by omega
      rw [dif_pos h', if_neg this]
    · rw [dif_neg h']

theorem elementaryUnipotent_val (t : R) : (x01 n t).val = 1 + ElementaryNilpotent n t := by
  rw [← blk_eq]; rfl

theorem elementaryUnipotent_inv_val (t : R) : (x01 n t)⁻¹.val = 1 - ElementaryNilpotent n t := by
  rw [← blk_eq]; rfl

theorem Nn_neg (t : R) : ElementaryNilpotent n (-t) = - ElementaryNilpotent n t := by
  ext a b; rw [Matrix.neg_apply, Nn_apply, Nn_apply]; split_ifs <;> simp

theorem elementaryUnipotent_inv (t : R) : (x01 n t)⁻¹ = x01 n (-t) := by
  apply Units.ext; rw [elementaryUnipotent_inv_val, elementaryUnipotent_val, Nn_neg, sub_eq_add_neg]

theorem elementaryUnipotent_zero : x01 n (0 : R) = 1 := by
  apply Units.ext; rw [elementaryUnipotent_val]; ext a b; simp [Nn_apply]

theorem map_elementaryUnipotent {S : Type} [CommRing S] (f : R →+* S) (t : R) : GeneralLinearGroup.map f (x01 n t) = x01 n (f t) := by
  apply Units.ext
  rw [elementaryUnipotent_val]
  ext a b
  show f ((x01 n t).val a b) = _
  rw [elementaryUnipotent_val, Matrix.add_apply, Matrix.add_apply, Nn_apply, Nn_apply, map_add, one_apply, one_apply]
  split_ifs <;> simp

theorem mul_Nn {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (P : Matrix (Fin n) (Fin n) R) (t : R) (a b) :
    (P * ElementaryNilpotent n t) a b = if b = i1 then P a i0 * t else 0 := by
  rw [mul_apply, Finset.sum_eq_single i0]
  · rw [Nn_apply]
    by_cases h : b = i1
    · subst h; rw [if_pos ⟨h0, h1⟩, if_pos rfl]
    · have : ¬ (i0.val = 0 ∧ b.val = 1) := fun e => h (Fin.ext (by omega))
      rw [if_neg this, if_neg h, mul_zero]
  · intro c _ hc
    have : ¬ (c.val = 0 ∧ b.val = 1) := fun e => hc (Fin.ext (by omega))
    rw [Nn_apply, if_neg this, mul_zero]
  · simp

theorem Nn_mul {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (P : Matrix (Fin n) (Fin n) R) (t : R) (a b) :
    (ElementaryNilpotent n t * P) a b = if a = i0 then t * P i1 b else 0 := by
  rw [mul_apply, Finset.sum_eq_single i1]
  · rw [Nn_apply]
    by_cases h : a = i0
    · subst h; rw [if_pos ⟨h0, h1⟩, if_pos rfl]
    · have : ¬ (a.val = 0 ∧ i1.val = 1) := fun e => h (Fin.ext (by omega))
      rw [if_neg this, if_neg h, zero_mul]
  · intro c _ hc
    have : ¬ (a.val = 0 ∧ c.val = 1) := fun e => hc (Fin.ext (by omega))
    rw [Nn_apply, if_neg this, zero_mul]
  · simp

theorem mul_elementaryNilpotent_mul_apply {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (P Q : Matrix (Fin n) (Fin n) R) (t : R) (a b) :
    (P * ElementaryNilpotent n t * Q) a b = P a i0 * t * Q i1 b := by
  rw [mul_apply, Finset.sum_eq_single i1]
  · rw [mul_Nn h0 h1, if_pos rfl]
  · intro c _ hc
    rw [mul_Nn h0 h1, if_neg hc, zero_mul]
  · simp

theorem lrow_x01_eq_lrow_one (hn : 2 ≤ n) (t : R) : lastRow₄ (x01 n t) = lastRow₄ (1 : GL (Fin n) R) := by
  simp only [lastRow₄, lastEntry]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.val + 1 = n
  · rw [if_pos h, if_pos h]
    funext b
    have : ¬ (a.val = 0 ∧ b.val = 1) := by omega
    rw [elementaryUnipotent_val, Matrix.add_apply, Nn_apply, if_neg this, add_zero]; rfl
  · rw [if_neg h, if_neg h]

theorem continuous_elementaryUnipotent [TopologicalSpace R] [IsTopologicalRing R] : Continuous fun t : R => x01 n t := by
  have hN : Continuous fun t : R => ElementaryNilpotent n t := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [Nn_apply]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun t : R => (x01 n t).val
    simp only [elementaryUnipotent_val]; exact continuous_const.add hN
  · show Continuous fun t : R => (x01 n t)⁻¹.val
    simp only [elementaryUnipotent_inv_val]; exact continuous_const.sub hN

end pure

end GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
