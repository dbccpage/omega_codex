import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.PositiveDefiniteCone
set_option autoImplicit false
open Matrix Complex
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def HermitianCoordinateMatrix (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := Matrix.of fun p q => hm (eR p) q.1 q.2

theorem Am_apply {N : ℕ} (p q : Fin N × Fin N) : HermitianCoordinateMatrix N p q =
    if q = p then (if p.1 = p.2 then 1 else (1 + I) / 2) else if q = p.swap then (1 - I) / 2 else 0 := by
  have e1 : ∀ q : Fin N × Fin N, (q.1, q.2) = p ↔ q = p := fun q => by rw [Prod.mk.eta]
  have e2 : ∀ q : Fin N × Fin N, (q.2, q.1) = p ↔ q = p.swap := fun q => by
    constructor
    · rintro rfl; rfl
    · rintro rfl; rfl
  simp only [HermitianCoordinateMatrix, of_apply, hm, eR, e1, e2]
  by_cases h1 : q = p
  · subst h1
    by_cases h3 : q.1 = q.2
    · have h2 : q = q.swap := Prod.ext h3 h3.symm
      simp only [if_pos h3, ← h2, if_true]; push_cast; ring
    · have h2 : ¬ q = q.swap := fun h => h3 (congrArg Prod.fst h)
      simp only [if_neg h3, if_neg h2, if_true]; push_cast; ring
  · by_cases h2 : q = p.swap
    · simp only [if_neg h1, if_pos h2]; push_cast; ring
    · simp only [if_neg h1, if_neg h2]; push_cast; ring

def LowerCoordinateFactor (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := Matrix.of fun p q =>
  if q = p then 1 else if p.2 < p.1 ∧ q = p.swap then -I else 0

def HermitianCoordinateUpperFactor (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := Matrix.of fun p q =>
  if q = p then (if p.2 < p.1 then 1 + I else if p.1 < p.2 then (1 + I) / 2 else 1)
  else if p.1 < p.2 ∧ q = p.swap then (1 - I) / 2 else 0

theorem swap_ne {N : ℕ} {p : Fin N × Fin N} (h : p.1 ≠ p.2) : p ≠ p.swap := fun h' => h (congrArg Prod.fst h')

theorem Am_eq (N : ℕ) : HermitianCoordinateMatrix N = LowerCoordinateFactor N * HermitianCoordinateUpperFactor N := by
  ext p q
  rw [mul_apply, Am_apply]
  by_cases hl : p.2 < p.1
  · have hne : p ≠ p.swap := swap_ne (ne_of_gt hl)
    rw [Fintype.sum_eq_add p p.swap hne (fun m hm => by
      simp only [LowerCoordinateFactor, of_apply, if_neg hm.1, hl, true_and, if_neg hm.2, zero_mul])]
    have hu : (p.swap).1 < (p.swap).2 := hl
    have hnl : ¬ (p.swap).2 < (p.swap).1 := lt_asymm hl
    have hnu : ¬ p.1 < p.2 := lt_asymm hl
    simp only [LowerCoordinateFactor, HermitianCoordinateUpperFactor, of_apply, if_true, hl, true_and, if_neg hne.symm, hu, hnl, hnu, false_and, if_false,
      Prod.swap_swap, ne_of_gt hl]
    by_cases h1 : q = p
    · subst h1; simp only [if_true, if_neg hne]; ring_nf; rw [I_sq]; ring
    · by_cases h2 : q = p.swap
      · subst h2; simp only [if_neg hne.symm, if_true]; ring_nf; rw [I_sq]; ring
      · simp only [h1, h2, if_false]; ring
  · rw [Fintype.sum_eq_single p (fun m hm => by
      simp only [LowerCoordinateFactor, of_apply, if_neg hm, hl, false_and, if_false, zero_mul])]
    simp only [LowerCoordinateFactor, HermitianCoordinateUpperFactor, of_apply, if_true, one_mul, hl, if_false]
    by_cases hu : p.1 < p.2
    · have hne : p ≠ p.swap := swap_ne (ne_of_lt hu)
      simp only [hu, ne_of_lt hu, if_false, if_true, true_and]
    · have hd : p.1 = p.2 := le_antisymm (not_lt.1 hl) (not_lt.1 hu)
      simp only [hd, if_true]
      by_cases h1 : q = p
      · simp [h1]
      · have h2 : ¬ q = p.swap := by
          have : p.swap = p := Prod.ext hd.symm hd
          rw [this]; exact h1
        simp [h1, h2]

theorem det_Lm (N : ℕ) : (LowerCoordinateFactor N).det = 1 := by
  rw [← det_submatrix_equiv_self (toLex (α := Fin N × Fin N)).symm (LowerCoordinateFactor N), det_of_isLowerTriangular]
  · simp [LowerCoordinateFactor]
  · intro i j h
    have h' : i < j := OrderDual.toDual_lt_toDual.1 h
    obtain ⟨p, rfl⟩ := toLex.surjective i
    obtain ⟨q, rfl⟩ := toLex.surjective j
    rw [Prod.Lex.toLex_lt_toLex] at h'
    simp only [submatrix_apply, Equiv.symm_apply_apply, LowerCoordinateFactor, of_apply]
    have hq : ¬ q = p := by rintro rfl; rcases h' with h' | ⟨_, h'⟩ <;> exact lt_irrefl _ h'
    rw [if_neg hq, if_neg]
    rintro ⟨hl, rfl⟩
    rcases h' with h' | ⟨h1, _⟩
    · exact lt_asymm hl h'
    · exact (ne_of_gt hl) h1

theorem upper_diag (N : ℕ) : (HermitianCoordinateUpperFactor N).det = ∏ p, HermitianCoordinateUpperFactor N p p := by
  rw [← det_submatrix_equiv_self (toLex (α := Fin N × Fin N)).symm (HermitianCoordinateUpperFactor N), det_of_isUpperTriangular]
  · exact Fintype.prod_equiv (toLex (α := Fin N × Fin N)).symm _ _ (fun _ => rfl)
  · intro i j h
    obtain ⟨p, rfl⟩ := toLex.surjective i
    obtain ⟨q, rfl⟩ := toLex.surjective j
    have h' := Prod.Lex.toLex_lt_toLex.1 h
    simp only [submatrix_apply, Equiv.symm_apply_apply, HermitianCoordinateUpperFactor, of_apply]
    have hq : ¬ q = p := by rintro rfl; rcases h' with h' | ⟨_, h'⟩ <;> exact lt_irrefl _ h'
    rw [if_neg hq, if_neg]
    rintro ⟨hu, rfl⟩
    rcases h' with h' | ⟨h1, _⟩
    · exact lt_asymm hu h'
    · exact (ne_of_lt hu) h1.symm

theorem card_lt (N : ℕ) : (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).card = N * (N - 1) / 2 ∧
    (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1).card = N * (N - 1) / 2 := by
  have hs : (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ <;> intro a <;> simp
  have hu : (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2) ∪
      (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1) = (Finset.univ : Finset (Fin N)).offDiag := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    constructor
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
    · intro h; exact lt_or_gt_of_ne h
  have hd : Disjoint (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2)
      (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1) := by
    rw [Finset.disjoint_filter]; intro p _ h h'; exact lt_asymm h h'
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hc
  have hm : N * (N - 1) = N * N - N := Nat.mul_sub_one N N
  rw [hm]
  constructor <;> omega

theorem det_hermitianCoordinateUpperFactor (N : ℕ) : (HermitianCoordinateUpperFactor N).det = I ^ (N * (N - 1) / 2) := by
  rw [upper_diag]
  have h1 : ∀ p : Fin N × Fin N, HermitianCoordinateUpperFactor N p p =
      (if p.2 < p.1 then 1 + I else 1) * (if p.1 < p.2 then (1 + I) / 2 else 1) := by
    intro p
    simp only [HermitianCoordinateUpperFactor, of_apply, if_true]
    by_cases hl : p.2 < p.1
    · simp [hl, lt_asymm hl]
    · simp [hl]
  simp only [h1, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  rw [(card_lt N).1, (card_lt N).2, ← mul_pow]
  congr 1
  ring_nf; rw [I_sq]; ring

theorem hermitianTangentDet_holds : HermitianTangentDet := by
  intro N x hx
  have hM : (Matrix.of fun p q : Fin N × Fin N => (hm (eR p) * (hm x)⁻¹) q.1 q.2) =
      HermitianCoordinateMatrix N * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (hm x)⁻¹) := by
    ext p q
    simp [HermitianCoordinateMatrix, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  rw [hM, det_mul, det_kronecker, Am_eq, det_mul, det_Lm, det_hermitianCoordinateUpperFactor, det_one, one_pow, one_mul, one_mul,
    det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, inv_pow]

end ArtinGaloisProofs.GindikinIntegralSplit
