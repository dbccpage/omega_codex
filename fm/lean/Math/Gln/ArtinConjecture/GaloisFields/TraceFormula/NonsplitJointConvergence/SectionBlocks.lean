import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.StabiliserSection
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaConvergence.SupportBound
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability.oj
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

def JointSectionLowerLeftBlock (h : r ≤ n) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  ((Q.uJ n r j X yd yk (fun _ => 0)).submatrix (eN h) (eN h)).toBlocks₂₁
def JointSectionLowerRightBlock (h : r ≤ n) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  ((Q.uJ n r j X yd yk (fun _ => 0)).submatrix (eN h) (eN h)).toBlocks₂₂
def JointUnipotentUpperRightBlock (h : r ≤ n) (z : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin r) (Fin (n - r)) Q.x.K :=
  ((Q.nZ n r j z).submatrix (eN h) (eN h)).toBlocks₁₂

variable (h : r ≤ n)

theorem jointSectionLowerLeftBlock_apply (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (a : Fin (n - r)) (c : Fin r) :
    JointSectionLowerLeftBlock Q h X yd yk a c = if ha : a.val < j - r then Q.δv * Q.e.f (X (⟨a.val, ha⟩, c)) else 0 := by
  simp only [JointSectionLowerLeftBlock, toBlocks₂₁, of_apply, submatrix_apply, QL.uJ]
  have e1 : (eN h (.inr a)).val = r + a.val := rfl
  have e2 : (eN h (.inl c)).val = c.val := rfl
  rw [if_neg (fun hh => by have := congrArg Fin.val hh; rw [e1, e2] at this; omega)]
  rw [dif_neg (fun hh => by rw [e1, e2] at hh; omega)]
  by_cases ha : a.val < j - r
  · rw [dif_pos ⟨by rw [e1]; omega, by rw [e1]; omega, by rw [e2]; exact c.isLt⟩, dif_pos ha]
    congr 3 <;> simp [e1, e2]
  · rw [dif_neg (fun hh => by rw [e1] at hh; omega), dif_neg ha]
    rw [dif_neg (fun hh => by rw [e1] at hh; omega)]

theorem jointSectionLowerRightBlock_apply (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (a b : Fin (n - r)) :
    JointSectionLowerRightBlock Q h X yd yk a b = if a = b then 1 else if hab : a < b then
      (if h2 : j - r ≤ a.val ∧ n - 2 * r + (j + r - n) ≤ b.val then yk ⟨(a, b), hab, h2.1, h2.2⟩
        else Q.δv * Q.e.f (yd ⟨(a, b), hab, h2⟩)) else 0 := by
  simp only [JointSectionLowerRightBlock, toBlocks₂₂, of_apply, submatrix_apply, QL.uJ]
  have e1 : (eN h (.inr a)).val = r + a.val := rfl
  have e2 : (eN h (.inr b)).val = r + b.val := rfl
  by_cases hab0 : a = b
  · subst hab0; simp
  have hne : eN h (.inr a) ≠ eN h (.inr b) := fun hh => hab0 ((eN h).injective hh |> Sum.inr_injective)
  rw [if_neg hne, if_neg hab0]
  by_cases hab : a < b
  · have hlt : r + a.val < r + b.val := by have := Fin.lt_def.1 hab; omega
    rw [dif_pos ⟨by rw [e1]; omega, by rw [e2]; omega, by rw [e1, e2]; exact hlt⟩, dif_pos hab]
    by_cases h2 : j - r ≤ a.val ∧ n - 2 * r + (j + r - n) ≤ b.val
    · rw [dif_pos (by rw [e1, e2]; omega), dif_pos h2]
      congr 2 <;> simp [e1, e2]
    · rw [dif_neg (by rw [e1, e2]; omega), dif_neg h2]
      congr 3; simp [e1, e2]
  · have hle : ¬ (r + a.val < r + b.val) := by have := Fin.lt_def.not.1 hab; omega
    rw [dif_neg (fun hh => hle (by rw [e1, e2] at hh; exact hh.2.2)), dif_neg hab]
    rw [dif_neg (fun hh => by rw [e2] at hh; omega), dif_neg (fun hh => by rw [e1] at hh; omega)]

theorem jointUnipotentUpperRightBlock_apply (z : Fin r × Fin (n - j - 1) → Q.x.K) (i : Fin r) (b : Fin (n - r)) :
    JointUnipotentUpperRightBlock Q h z i b = if hb : j + 1 ≤ r + b.val then z (i, ⟨r + b.val - j - 1, by omega⟩) else 0 := by
  simp only [JointUnipotentUpperRightBlock, toBlocks₁₂, of_apply, submatrix_apply, QL.nZ]
  have e1 : (eN h (.inl i)).val = i.val := rfl
  have e2 : (eN h (.inr b)).val = r + b.val := rfl
  rw [if_neg (fun hh => by have := congrArg Fin.val hh; rw [e1, e2] at this; omega)]
  by_cases hb : j + 1 ≤ r + b.val
  · rw [dif_pos ⟨by rw [e1]; exact i.isLt, by rw [e2]; exact hb⟩, dif_pos hb]
    congr 2 <;> simp [e1, e2]
  · rw [dif_neg (fun hh => hb (by rw [e2] at hh; exact hh.2)), dif_neg hb]

theorem sub_A0 (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    (Q.uJ n r j X yd yk (fun _ => 0)).submatrix (eN h) (eN h) = fromBlocks 1 0 (JointSectionLowerLeftBlock Q h X yd yk) (JointSectionLowerRightBlock Q h X yd yk) := by
  rw [← fromBlocks_toBlocks ((Q.uJ n r j X yd yk (fun _ => 0)).submatrix (eN h) (eN h))]
  congr 1
  · ext i c
    simp only [toBlocks₁₁, of_apply, submatrix_apply, QL.uJ, one_apply]
    have e1 : (eN h (.inl i)).val = i.val := rfl
    have e2 : (eN h (.inl c)).val = c.val := rfl
    by_cases hic : i = c
    · subst hic; simp
    rw [if_neg (fun hh => hic (Sum.inl_injective ((eN h).injective hh))), if_neg hic]
    rw [dif_neg (fun hh => by rw [e1] at hh; omega), dif_neg (fun hh => by rw [e1] at hh; omega)]
    split_ifs <;> rfl
  · ext i b
    simp only [toBlocks₁₂, of_apply, submatrix_apply, QL.uJ, Matrix.zero_apply]
    have e1 : (eN h (.inl i)).val = i.val := rfl
    have e2 : (eN h (.inr b)).val = r + b.val := rfl
    rw [if_neg (fun hh => by have := congrArg Fin.val hh; rw [e1, e2] at this; omega)]
    rw [dif_neg (fun hh => by rw [e1] at hh; omega), dif_neg (fun hh => by rw [e1] at hh; omega)]
    split_ifs <;> rfl

theorem submatrix_upperRightUnipotent_eq_fromBlocks (hrj : r ≤ j) (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    (Q.nZ n r j z).submatrix (eN h) (eN h) = fromBlocks 1 (JointUnipotentUpperRightBlock Q h z) 0 1 := by
  rw [← fromBlocks_toBlocks ((Q.nZ n r j z).submatrix (eN h) (eN h))]
  congr 1
  · ext i c
    simp only [toBlocks₁₁, of_apply, submatrix_apply, QL.nZ, one_apply]
    have e1 : (eN h (.inl i)).val = i.val := rfl
    have e2 : (eN h (.inl c)).val = c.val := rfl
    by_cases hic : i = c
    · subst hic; simp
    rw [if_neg (fun hh => hic (Sum.inl_injective ((eN h).injective hh))), if_neg hic]
    rw [dif_neg (fun hh => by rw [e2] at hh; omega)]
  · ext a c
    simp only [toBlocks₂₁, of_apply, submatrix_apply, QL.nZ, Matrix.zero_apply]
    have e1 : (eN h (.inr a)).val = r + a.val := rfl
    have e2 : (eN h (.inl c)).val = c.val := rfl
    rw [if_neg (fun hh => by have := congrArg Fin.val hh; rw [e1, e2] at this; omega)]
    rw [dif_neg (fun hh => by rw [e1] at hh; omega)]
  · ext a b
    simp only [toBlocks₂₂, of_apply, submatrix_apply, QL.nZ, one_apply]
    have e1 : (eN h (.inr a)).val = r + a.val := rfl
    by_cases hab : a = b
    · subst hab; simp
    rw [if_neg (fun hh => hab (Sum.inr_injective ((eN h).injective hh))), if_neg hab]
    rw [dif_neg (fun hh => by rw [e1] at hh; omega)]

end ArtinGaloisProofs.InertOrbitalJointIntegrability.oj
