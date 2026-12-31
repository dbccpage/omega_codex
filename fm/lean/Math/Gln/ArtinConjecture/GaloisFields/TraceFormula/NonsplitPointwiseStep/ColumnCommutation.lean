import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.OrbitPointShift
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.FubiniReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

def Low (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : r ≤ i.val ∧ i.val < j ∧ c.val < r then Q.δv * Q.e.f (X (⟨i.val - r, by omega⟩, ⟨c.val, h.2.2⟩)) else 0

def zt {r q L : ℕ} (hLr : L < r) (cc : Fin L → Q.y.K) (z : Fin r × Fin q → Q.x.K) : Fin r × Fin q → Q.x.K := fun p =>
  z p - (if h : p.1.val < L then Q.δv * Q.e.f (cc ⟨p.1.val, h⟩) * z (⟨L, hLr⟩, p.2) else 0)

section
variable {n r j L : ℕ}

theorem section_sub_one_sub_low_apply_eq_zero₂ (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    ∀ i m : Fin n, (m.val < r ∨ i.val < r) →
      (Q.uJ n r j X yd yk (fun _ => 0) - 1 - Low Q n r j X) i m = 0 := by
  intro i m h
  simp only [QL.uJ, Low, of_apply, Matrix.sub_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; omega) | simp

end


section
variable {n r j L : ℕ}

theorem stepSuperdiagonalColumnMatrix_mul_low (hLr : L < r) (X : Fin (j - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) :
    StepSuperdiagonalColumnMatrix Q n L cc * Low Q n r j X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepSuperdiagonalColumnMatrix, Low, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem section_sub_mul_stepSuperdiagonalColumnMatrix (hLr : L < r) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (cc : Fin L → Q.y.K) : (Q.uJ n r j X yd yk (fun _ => 0) - 1 - Low Q n r j X) * StepSuperdiagonalColumnMatrix Q n L cc = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r
  · rw [section_sub_one_sub_low_apply_eq_zero₂ Q X yd yk a t (Or.inl ht), zero_mul]
  · simp only [StepSuperdiagonalColumnMatrix, of_apply]
    rw [dif_neg (by omega), mul_zero]

theorem stepSuperdiagonalColumnMatrix_mul_section_sub (hLr : L < r) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (cc : Fin L → Q.y.K) : StepSuperdiagonalColumnMatrix Q n L cc * (Q.uJ n r j X yd yk (fun _ => 0) - 1 - Low Q n r j X) = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r
  · rw [section_sub_one_sub_low_apply_eq_zero₂ Q X yd yk t b (Or.inr ht), mul_zero]
  · simp only [StepSuperdiagonalColumnMatrix, of_apply]
    rw [dif_neg (by omega), zero_mul]

theorem E_Low (X : Fin (j - r) × Fin r → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    LowerBlock Q n r Y * Low Q n r j X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlock, Low, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepSuperdiagonalColumnMatrix_mul_lowerBlock (hLr : L < r) (cc : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    StepSuperdiagonalColumnMatrix Q n L cc * LowerBlock Q n r Y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlock, StepSuperdiagonalColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Low_bar (X : Fin (j - r) × Fin r → Q.y.K) : Q.entrywiseConjugate (Low Q n r j X) = -Low Q n r j X := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, Low, of_apply, Matrix.neg_apply]
  split_ifs <;> simp [fixF, sig_delta]

theorem conj_stepSuperdiagonalColumnMatrix (cc : Fin L → Q.y.K) : Q.entrywiseConjugate (StepSuperdiagonalColumnMatrix Q n L cc) = StepSuperdiagonalColumnMatrix Q n L cc := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, StepSuperdiagonalColumnMatrix, of_apply]
  split_ifs <;> simp [fixF]

theorem stab_low (hLr : L < r) (X : Fin (j - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K)
    (W : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.sX n r (Q.eJ n r j)) ((1 + Low Q n r j X * (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc)) * W) =
      Q.act (Q.sX n r (Q.eJ n r j)) W := by
  set E := LowerBlock Q n r (Q.eJ n r j)
  set F0 := Low Q n r j X * (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc)
  have hEF : E * F0 = 0 := by simp only [F0, E, ← Matrix.mul_assoc, E_Low, Matrix.zero_mul]
  have hFE : F0 * E = 0 := by
    simp only [F0, E, Matrix.mul_assoc, Matrix.smul_mul, stepSuperdiagonalColumnMatrix_mul_lowerBlock Q hLr, smul_zero, Matrix.mul_zero]
  have hFF : F0 * F0 = 0 := by
    simp only [F0, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc (StepSuperdiagonalColumnMatrix Q n L cc), stepSuperdiagonalColumnMatrix_mul_low Q hLr, Matrix.zero_mul]
    simp
  have hk : (1 + F0) + Q.δv • (E * (1 + F0) - (1 + F0) * E) = 1 + F0 := by
    rw [Matrix.mul_add, Matrix.add_mul, hEF, hFE, Matrix.mul_one, Matrix.one_mul]; simp
  have hu : IsUnit ((1 + F0) + Q.δv • (E * (1 + F0) - (1 + F0) * E)).det := by
    rw [hk]
    refine Matrix.isUnit_det_of_right_inverse (B := 1 - F0) ?_
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hFF]; abel
  have hbar : Q.entrywiseConjugate (1 + F0) = 1 + F0 := by
    rw [conjMatrix_add₄, conjMatrix_one₆, conjMatrix_mul₇, conjMatrix_smul₄, Low_bar, conj_stepSuperdiagonalColumnMatrix, sig_delta, neg_smul, neg_mul_neg]
  have hfix := act_fix Q (1 + F0) E hbar (lowerBlock_bar Q n r _) (lowerBlock_sq Q n r _) hu
  rw [← orbitPoint_eq_one_add_smul_lowerBlock₂, hk] at hfix
  rw [← act_act, hfix]

end


section
variable {n r j L : ℕ}

theorem conj_low (hLr : L < r) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (cc : Fin L → Q.y.K) :
    Q.uJ n r j X yd yk (fun _ => 0) * (1 + Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) =
      (1 + Low Q n r j X * (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc)) * ((1 + Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * Q.uJ n r j X yd yk (fun _ => 0)) := by
  have h2 : (Q.uJ n r j X yd yk (fun _ => 0) - 1 - Low Q n r j X) * (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) = 0 := by
    rw [Matrix.mul_smul, section_sub_mul_stepSuperdiagonalColumnMatrix Q hLr, smul_zero]
  have h3 : (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * (Q.uJ n r j X yd yk (fun _ => 0) - 1 - Low Q n r j X) = 0 := by
    rw [Matrix.smul_mul, stepSuperdiagonalColumnMatrix_mul_section_sub Q hLr, smul_zero]
  have h1 : (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * Low Q n r j X = 0 := by rw [Matrix.smul_mul, stepSuperdiagonalColumnMatrix_mul_low Q hLr, smul_zero]
  have h4 : (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, stepSuperdiagonalColumnMatrix_mul_self, smul_zero, smul_zero]
  set C := Q.δv • StepSuperdiagonalColumnMatrix Q n L cc
  set Lw := Low Q n r j X
  set Yp := Q.uJ n r j X yd yk (fun _ => 0) - 1 - Lw
  have hu : Q.uJ n r j X yd yk (fun _ => 0) = 1 + Lw + Yp := by simp only [Yp]; abel
  rw [hu]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1, h2, h3, h4,
    Matrix.mul_zero, add_zero]
  abel

theorem conj_z (hLr : L < r) (hrj : r < j) (hjn : j < n) (cc : Fin L → Q.y.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    Q.nZ n r j z * (1 + Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) = (1 + Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * Q.nZ n r j (zt Q hLr cc z) := by
  refine Matrix.ext fun a b => ?_
  have e1 : (Q.nZ n r j z * (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc)) a b = (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [QL.nZ]
    · intro t _ ht
      have hat : ¬ a = t := fun h => ht h.symm
      simp only [QL.nZ, StepSuperdiagonalColumnMatrix, of_apply, Matrix.smul_apply, smul_eq_mul, hat, if_false]
      split_ifs <;> first | (exfalso; omega) | simp
    · simp
  have e2 : ((Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * Q.nZ n r j (zt Q hLr cc z)) a b =
      (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) a ⟨L, by omega⟩ * Q.nZ n r j (zt Q hLr cc z) ⟨L, by omega⟩ b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨L, by omega⟩ : Fin n)]
    · intro t _ ht
      have : t.val ≠ L := fun h => ht (Fin.ext h)
      simp only [StepSuperdiagonalColumnMatrix, of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [dif_neg (by omega), mul_zero, zero_mul]
    · simp
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.add_apply, e1, e2]
  by_cases hab : a = b
  · subst hab
    simp only [QL.nZ, StepSuperdiagonalColumnMatrix, of_apply, Matrix.smul_apply, smul_eq_mul, if_true]
    split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | simp
  · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hLb : ¬ (⟨L, by omega⟩ : Fin n) = b ∨ b.val = L := by
      by_cases h : b.val = L
      · exact Or.inr h
      · exact Or.inl fun e => h (by rw [← e])
    simp only [QL.nZ, zt, StepSuperdiagonalColumnMatrix, of_apply, Matrix.smul_apply, smul_eq_mul, hab, if_false]
    split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | simp | ring | skip
    all_goals first | (exfalso; simp_all; omega) | (simp_all; ring) | simp_all

theorem stabiliserQuotientSection_superdiagonal₂ (hrj : r < j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (a b : Fin n) (hab : a.val + 1 = b.val) :
    Q.stabiliserQuotientSection n r j X yd yk z a b = Q.uJ n r j X yd yk (fun _ => 0) a b := by
  unfold QL.stabiliserQuotientSection
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [QL.nZ]
  · intro t _ htb
    have : t.val ≠ b.val := fun h => htb (Fin.ext h)
    simp only [QL.nZ, QL.uJ, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp | (exfalso; simp_all) | (simp_all; omega)
  · simp

theorem character_stabiliserQuotientSection_indep (hrj : r < j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z z' : Fin r × Fin (n - j - 1) → Q.x.K) :
    Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j X yd yk z) = Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j X yd yk z') := by
  unfold QL.inertSuperdiagonalCharacter
  congr 2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [stabiliserQuotientSection_superdiagonal₂ Q hrj X yd yk z a b h, stabiliserQuotientSection_superdiagonal₂ Q hrj X yd yk z' a b h]
  · rfl

end

end ArtinGaloisProofs.PointwiseOrbitStep
