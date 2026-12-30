import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.ProperOrbitMap
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_reg
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertOrbitalIntegrability
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt cont_cAt)
open ArtinGaloisProofs.WhittakerOfAverage (cAt_two)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

def EJy (n r j : ℕ) (y : Fin r → Q.y.K) : Fin (n - r) → Fin r → Q.y.K := fun a c =>
  if a.val = n - 2 * r + c.val ∧ j + r - n + 1 ≤ c.val then 1
  else if a.val = j - r ∧ c.val < j + r - n + 1 then y c else 0

variable (y : Fin r → Q.y.K) (hjr : n ≤ j + r)
include y hjr
variable (h : r ≤ n)
def TbY (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K :=
  (Q.act (Q.sX n r (EJy Q n r j y)) (Q.stabiliserQuotientSection n r j X yd yk z)).submatrix (eN h) (eN h)

def E2Y : Matrix (Fin (n - r)) (Fin r) Q.x.K := (2 * Q.δv) • Q.up (Matrix.of (EJy Q n r j y))

theorem TbY_block_equations (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    (TbY Q y h X yd yk z).toBlocks₁₁ + HMul.hMul (OrbitalUnipotentUpperRightBlock Q h z) (TbY Q y h X yd yk z).toBlocks₂₁ = 1 ∧
    HMul.hMul (OrbitalSectionLowerRightBlock Q h X yd yk) (TbY Q y h X yd yk z).toBlocks₂₁ = E2Y Q y (n := n) (r := r) (j := j) - 2 • OrbitalSectionLowerLeftBlock Q h X yd yk ∧
    OrbitalSectionLowerRightBlock Q h X yd yk * ((TbY Q y h X yd yk z).toBlocks₂₂ - HMul.hMul (TbY Q y h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) =
      Q.entrywiseConjugate (OrbitalSectionLowerRightBlock Q h X yd yk) := by
  set u := Q.stabiliserQuotientSection n r j X yd yk z with hu
  set s := Q.sX n r (EJy Q n r j y) with hs
  have hdet : IsUnit u.det := by rw [hu, u_det Q h hrj]; exact isUnit_one
  have e0 : u * Q.act s u = s * Q.entrywiseConjugate u := by
    rw [QL.act, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have e1 := congrArg (fun M => M.submatrix (eN h) (eN h)) e0
  rw [← submatrix_mul_equiv _ _ _ (eN h) _, ← submatrix_mul_equiv _ _ _ (eN h) _] at e1
  rw [show (Q.entrywiseConjugate u).submatrix (eN h) (eN h) = Q.entrywiseConjugate (u.submatrix (eN h) (eN h)) by simp only [QL.entrywiseConjugate, submatrix_map]] at e1
  rw [show (Q.act s u).submatrix (eN h) (eN h) = TbY Q y h X yd yk z from rfl] at e1
  rw [hu, sub_u Q h hrj, hs, submatrix_sX_eq_fromBlocks₂, ← fromBlocks_toBlocks (TbY Q y h X yd yk z), bar_blocks, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at e1
  simp only [bar_one', bar_zero'] at e1
  obtain ⟨h11, h12, h21, h22⟩ := e1
  set W := OrbitalSectionLowerLeftBlock Q h X yd yk with hW
  set Y := OrbitalSectionLowerRightBlock Q h X yd yk with hY
  set Z := OrbitalUnipotentUpperRightBlock Q h z with hZ
  set T11 := (TbY Q y h X yd yk z).toBlocks₁₁
  set T12 := (TbY Q y h X yd yk z).toBlocks₁₂
  set T21 := (TbY Q y h X yd yk z).toBlocks₂₁
  set T22 := (TbY Q y h X yd yk z).toBlocks₂₂
  have hE : (2 * Q.δv) • Q.up (Matrix.of (EJy Q n r j y)) = E2Y Q y (n := n) (r := r) (j := j) := rfl
  rw [hE] at h21 h22
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add] at h11 h12 h21 h22
  have hWb : Q.entrywiseConjugate W = -W := barM_orbitalSectionLowerLeftBlock Q h X yd yk
  rw [hWb] at h21
  rw [show Q.entrywiseConjugate (HMul.hMul W Z + Y) = HMul.hMul (-W) (Q.entrywiseConjugate Z) + Q.entrywiseConjugate Y by
    rw [← hWb, ← bar_mul]; simp only [QL.entrywiseConjugate]; exact Matrix.map_add _ (map_add Q.σ) _ _] at h22
  have hA : HMul.hMul W T11 + HMul.hMul (HMul.hMul W Z + Y) T21 = W + HMul.hMul Y T21 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← add_assoc, ← Matrix.mul_add, h11, Matrix.mul_one]
  rw [hA] at h21
  have e5 : HMul.hMul Y T21 = E2Y Q y (n := n) (r := r) (j := j) - 2 • W := by
    rw [two_smul, sub_add_eq_sub_sub, show HMul.hMul Y T21 = (W + HMul.hMul Y T21) - W by abel, h21]; abel
  refine ⟨h11, e5, ?_⟩
  have hB : HMul.hMul W T12 + (HMul.hMul W Z + Y) * T22 = HMul.hMul W (Q.entrywiseConjugate Z) + Y * T22 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← add_assoc, ← Matrix.mul_add, h12]
  rw [hB] at h22
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, e5]
  rw [Matrix.sub_mul, Matrix.smul_mul, two_smul]
  have h22' : Y * T22 = HMul.hMul (E2Y Q y (n := n) (r := r) (j := j)) (Q.entrywiseConjugate Z) + HMul.hMul (-W) (Q.entrywiseConjugate Z) + Q.entrywiseConjugate Y - HMul.hMul W (Q.entrywiseConjugate Z) := by
    rw [show Y * T22 = (HMul.hMul W (Q.entrywiseConjugate Z) + Y * T22) - HMul.hMul W (Q.entrywiseConjugate Z) by abel, h22]; abel
  rw [h22', Matrix.neg_mul]; abel
variable (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)
  (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
  (z : Fin r × Fin (n - j - 1) → Q.x.K)

theorem E2_applyY (a : Fin (n - r)) (c : Fin r) :
    E2Y Q y (n := n) (r := r) (j := j) a c = if a.val = n - 2 * r + c.val ∧ j + r - n + 1 ≤ c.val then 2 * Q.δv
      else if a.val = j - r ∧ c.val < j + r - n + 1 then 2 * Q.δv * Q.e.f (y c) else 0 := by
  simp only [E2Y, Matrix.smul_apply, QL.up, Matrix.map_apply, Matrix.of_apply, EJy, smul_eq_mul]
  split_ifs <;> simp
include hrj in
theorem sum_lowerRight_mul_translated_lowerLeft (a : Fin (n - r)) (c : Fin r) :
    ∑ b, OrbitalSectionLowerRightBlock Q h X yd yk a b * (TbY Q y h X yd yk z).toBlocks₂₁ b c =
      E2Y Q y (n := n) (r := r) (j := j) a c - 2 * OrbitalSectionLowerLeftBlock Q h X yd yk a c := by
  have := congrFun (congrFun (TbY_block_equations Q y hjr h hrj X yd yk z).2.1 a) c
  rw [Matrix.mul_apply] at this
  rw [this, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]; norm_num

include hrj in
theorem sum_lowerRight_mul_translated_sub_eq_conj (a b : Fin (n - r)) :
    ∑ k, OrbitalSectionLowerRightBlock Q h X yd yk a k * ((TbY Q y h X yd yk z).toBlocks₂₂ -
      HMul.hMul (TbY Q y h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) k b = Q.σ (OrbitalSectionLowerRightBlock Q h X yd yk a b) := by
  have := congrFun (congrFun (TbY_block_equations Q y hjr h hrj X yd yk z).2.2 a) b
  rw [Matrix.mul_apply] at this
  exact this

include hrj in
theorem e1_applyY (i c : Fin r) :
    (TbY Q y h X yd yk z).toBlocks₁₁ i c + ∑ b, OrbitalUnipotentUpperRightBlock Q h z i b * (TbY Q y h X yd yk z).toBlocks₂₁ b c =
      if i = c then 1 else 0 := by
  have := congrFun (congrFun (TbY_block_equations Q y hjr h hrj X yd yk z).1 i) c
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at this
  exact this

include hrj h2 in
theorem translated_lowerLeft_eq_zero_of_lower_row : ∀ (d : ℕ) (a : Fin (n - r)), n - r - a.val = d → j + 1 - r ≤ a.val → ∀ c : Fin r,
    (n - 2 * r + c.val < a.val ∨ c.val < j + r - n + 1) → (TbY Q y h X yd yk z).toBlocks₂₁ a c = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a hd ha c hc
  have e := sum_lowerRight_mul_translated_lowerLeft Q y hjr h hrj X yd yk z a c
  rw [sum_Y Q h X yd yk a _ a le_rfl (fun b hb => ih (n - r - b.val) (by have := Fin.lt_def.1 hb; have := b.isLt; omega) b rfl
    (by have := Fin.lt_def.1 hb; omega) c (by have := Fin.lt_def.1 hb; omega))] at e
  rw [Finset.Icc_self, Finset.sum_singleton, orbitalSectionLowerRightBlock_apply_self, one_mul, E2_applyY Q y hjr, if_neg (by omega), if_neg (by omega), orbitalSectionLowerLeftBlock_apply,
    dif_neg (by omega)] at e
  rw [e]; ring

include hrj h2 in
theorem translated_lowerLeft_diag_eq_two_mul_delta (c : Fin r) (hc : j + r - n + 1 ≤ c.val) :
    (TbY Q y h X yd yk z).toBlocks₂₁ ⟨n - 2 * r + c.val, by omega⟩ c = 2 * Q.δv := by
  have e := sum_lowerRight_mul_translated_lowerLeft Q y hjr h hrj X yd yk z ⟨n - 2 * r + c.val, by omega⟩ c
  rw [sum_Y Q h X yd yk _ _ _ le_rfl (fun b hb => translated_lowerLeft_eq_zero_of_lower_row Q y hjr h hrj h2 X yd yk z _ b rfl
    (by have := Fin.lt_def.1 hb; simp at this; omega) c (by have := Fin.lt_def.1 hb; simp at this; omega))] at e
  rw [Finset.Icc_self, Finset.sum_singleton, orbitalSectionLowerRightBlock_apply_self, one_mul, E2_applyY Q y hjr, if_pos ⟨rfl, hc⟩, orbitalSectionLowerLeftBlock_apply,
    dif_neg (by simp; omega)] at e
  rw [e]; ring

def RbY : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  (TbY Q y h X yd yk z).toBlocks₂₂ - HMul.hMul (TbY Q y h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))

include hrj in
theorem translated_lowerRight_unitriangular : ∀ (d : ℕ) (a : Fin (n - r)), n - r - a.val = d → ∀ b : Fin (n - r), b ≤ a →
    RbY Q y h X yd yk z a b = if b = a then 1 else 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a hd b hba
  have e := sum_lowerRight_mul_translated_sub_eq_conj Q y hjr h hrj X yd yk z a b
  rw [show ((TbY Q y h X yd yk z).toBlocks₂₂ - HMul.hMul (TbY Q y h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) =
    RbY Q y h X yd yk z from rfl] at e
  rw [sum_Y Q h X yd yk a _ a le_rfl (fun k hk => by
    rw [ih (n - r - k.val) (by have := Fin.lt_def.1 hk; have := k.isLt; omega) k rfl b (le_of_lt (lt_of_le_of_lt hba hk)),
      if_neg (fun e => by subst e; exact absurd hk (not_lt.2 hba))])] at e
  rw [Finset.Icc_self, Finset.sum_singleton, orbitalSectionLowerRightBlock_apply_self, one_mul] at e
  rw [e, orbitalSectionLowerRightBlock_apply]
  rcases eq_or_lt_of_le hba with hb | hb
  · subst hb; simp [map_one]
  · rw [if_neg (fun e => by subst e; exact lt_irrefl _ hb), dif_neg (fun e => lt_asymm e hb), if_neg (ne_of_lt hb), map_zero]
end ArtinGaloisProofs.a5y_reg
