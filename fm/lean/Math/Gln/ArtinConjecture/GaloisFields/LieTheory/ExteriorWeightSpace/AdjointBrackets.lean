import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.ElementaryMatrices
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B)

theorem P_neg (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) : P D ι0 (-A) (-A') = -P D ι0 A A' := by
  funext ι; simp only [P, Pi.neg_apply]; split_ifs <;> simp

theorem P_mul_P (ι0 : D.K →+* ℂ) (A A' C C' : ComplexSquareMatrix₄ D) : P D ι0 A A' * P D ι0 C C' = P D ι0 (A * C) (A' * C') := by
  funext ι; simp only [P, Pi.mul_apply]; split_ifs <;> simp

theorem bracket_core (j : DworkFamily.St.Qb →+* ℂ) (ι0 ι1 : D.K →+* ℂ) (h0 : Phi D j ι0) (h1 : Phi D j ι1)
    (a b c d : Fin D.N) (ε : ℂ) :
    gE D ι0 a b * P D ι1 (Matrix.single c d 1) (ε • Matrix.single c d 1) -
        P D ι1 (Matrix.single c d 1) (ε • Matrix.single c d 1) * gE D ι0 a b =
      if ι1 = ι0 then
        P D ι0 ((if b = c then Matrix.single a d 1 else 0) - (if d = a then Matrix.single c b 1 else 0))
          (ε • ((if b = c then Matrix.single a d 1 else 0) - (if d = a then Matrix.single c b 1 else 0)))
      else 0 := by
  unfold gE
  by_cases h : ι1 = ι0
  · subst h
    rw [if_pos rfl, P_mul_P, P_mul_P, P_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      single_mul_single', single_mul_single']
  · rw [if_neg h, P_mul_P_ne D j ι0 ι1 h0 h1 h, P_mul_P_ne D j ι1 ι0 h1 h0 (Ne.symm h), sub_zero]

theorem gE_bracket (j : DworkFamily.St.Qb →+* ℂ) (ι0 ι1 : D.K →+* ℂ) (h0 : Phi D j ι0) (h1 : Phi D j ι1)
    (a b c d : Fin D.N) :
    gE D ι0 a b * gE D ι1 c d - gE D ι1 c d * gE D ι0 a b =
      if ι1 = ι0 then ((if b = c then gE D ι0 a d else 0) - (if d = a then gE D ι0 c b else 0)) else 0 := by
  have := bracket_core D j ι0 ι1 h0 h1 a b c d 1
  simp only [one_smul] at this
  rw [show gE D ι1 c d = P D ι1 (Matrix.single c d 1) (Matrix.single c d 1) from rfl, this]
  split_ifs <;> simp [gE, P_sub, P_zero, P_neg]

theorem raise_core (j : DworkFamily.St.Qb →+* ℂ) (ι0 ι1 : D.K →+* ℂ) (h0 : Phi D j ι0) (h1 : Phi D j ι1)
    (a b c d : Fin D.N) (hab : a < b) (hcd : c < d) :
    adX D (gE D ι0 a b) (P D ι1 (Matrix.single c d 1) (-Matrix.single c d 1)) = 0 ∨
    (ι1 = ι0 ∧ b = c ∧ adX D (gE D ι0 a b) (P D ι1 (Matrix.single c d 1) (-Matrix.single c d 1)) =
      P D ι1 (Matrix.single a d 1) (-Matrix.single a d 1)) ∨
    (ι1 = ι0 ∧ d = a ∧ adX D (gE D ι0 a b) (P D ι1 (Matrix.single c d 1) (-Matrix.single c d 1)) =
      (-1 : ℂ) • P D ι1 (Matrix.single c b 1) (-Matrix.single c b 1)) := by
  have e : P D ι1 (Matrix.single c d 1) (-Matrix.single c d 1) =
      P D ι1 (Matrix.single c d 1) ((-1 : ℂ) • Matrix.single c d 1) := by rw [neg_one_smul]
  rw [adLie_apply, e, bracket_core D j ι0 ι1 h0 h1]
  by_cases h : ι1 = ι0
  · subst h
    rw [if_pos rfl]
    by_cases hbc : b = c <;> by_cases hda : d = a
    · exfalso; subst hbc; subst hda; exact absurd (lt_trans hab hcd) (lt_irrefl _)
    · right; left
      refine ⟨rfl, hbc, ?_⟩
      rw [if_pos hbc, if_neg hda, sub_zero, neg_one_smul]
    · right; right
      refine ⟨rfl, hda, ?_⟩
      rw [if_neg hbc, if_pos hda, zero_sub, neg_one_smul, neg_one_smul, P_neg]
    · left
      rw [if_neg hbc, if_neg hda, sub_zero, smul_zero, P_zero]
  · left; rw [if_neg h]

theorem adLie_elementary_rootVector_raise (j : DworkFamily.St.Qb →+* ℂ) (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a b : Fin D.N) (hab : a < b)
    (q : PositiveRootIndex₂ D j) :
    adX D (gE D ι0 a b) (rv D j q) = 0 ∨
      ∃ q' : PositiveRootIndex₂ D j, q' ≠ q ∧ ∃ c : ℂ, adX D (gE D ι0 a b) (rv D j q) = c • rv D j q' := by
  have hq1 : Phi D j q.1.1 := q.2.1
  have hcd : q.1.2.1 < q.1.2.2 := q.2.2
  rcases raise_core D j ι0 q.1.1 h0 hq1 a b q.1.2.1 q.1.2.2 hab hcd with h | ⟨h, hbc, hx⟩ | ⟨h, hda, hx⟩
  · left; exact h
  · right
    have had : a < q.1.2.2 := lt_trans (hbc ▸ hab) hcd
    refine ⟨⟨(q.1.1, a, q.1.2.2), hq1, had⟩, ?_, 1, ?_⟩
    · intro heq
      have := congrArg (fun q : PositiveRootIndex₂ D j => q.1.2.1) heq
      simp only at this
      exact absurd (this ▸ hbc ▸ hab) (lt_irrefl _)
    · rw [one_smul]; exact hx
  · right
    have hcb : q.1.2.1 < b := lt_trans hcd (hda ▸ hab)
    refine ⟨⟨(q.1.1, q.1.2.1, b), hq1, hcb⟩, ?_, -1, ?_⟩
    · intro heq
      have := congrArg (fun q : PositiveRootIndex₂ D j => q.1.2.2) heq
      simp only at this
      exact absurd (this ▸ hda ▸ hab) (lt_irrefl _)
    · exact hx

theorem diag_core (j : DworkFamily.St.Qb →+* ℂ) (ι0 ι1 : D.K →+* ℂ) (h0 : Phi D j ι0) (h1 : Phi D j ι1)
    (a c d : Fin D.N) (hcd : c < d) :
    adX D (gE D ι0 a a) (P D ι1 (Matrix.single c d 1) (-Matrix.single c d 1)) =
      (if ι1 = ι0 then ((if a = c then 1 else 0) - (if d = a then 1 else 0) : ℂ) else 0) •
        P D ι1 (Matrix.single c d 1) (-Matrix.single c d 1) := by
  have e : P D ι1 (Matrix.single c d 1) (-Matrix.single c d 1) =
      P D ι1 (Matrix.single c d 1) ((-1 : ℂ) • Matrix.single c d 1) := by rw [neg_one_smul]
  rw [adLie_apply, e, bracket_core D j ι0 ι1 h0 h1]
  by_cases h : ι1 = ι0
  · subst h
    rw [if_pos rfl, if_pos rfl, P_smul]
    by_cases hac : a = c <;> by_cases hda : d = a
    · exfalso; subst hac; subst hda; exact absurd hcd (lt_irrefl _)
    · subst hac
      congr 1 <;> simp [hda]
    · subst hda
      have hac' : ¬ d = c := hac
      congr 1 <;> simp [hac, Matrix.single, hac']
    · congr 1 <;> simp [hac, hda]
  · rw [if_neg h, if_neg h, zero_smul]

theorem adLie_elementary_rootVector_diag (j : DworkFamily.St.Qb →+* ℂ) (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a : Fin D.N) (q : PositiveRootIndex₂ D j) :
    adX D (gE D ι0 a a) (rv D j q) =
      (if q.1.1 = ι0 then ((if a = q.1.2.1 then 1 else 0) - (if q.1.2.2 = a then 1 else 0) : ℂ) else 0) •
        rv D j q :=
  diag_core D j ι0 q.1.1 h0 q.2.1 a q.1.2.1 q.1.2.2 q.2.2

theorem adLie_elementary_diagonal (ι0 : D.K →+* ℂ) (a b : Fin D.N) (t : T0 D) :
    adX D (gE D ι0 a b) (dg D t) =
      ((t : (D.K →+* ℂ) → Fin D.N → ℂ) ι0 b - (t : (D.K →+* ℂ) → Fin D.N → ℂ) ι0 a) •
        P D ι0 (Matrix.single a b 1) (-Matrix.single a b 1) := by
  rw [adLie_apply]
  unfold gE
  rw [P_mul, mul_P, P_sub, P_smul]
  simp only [dg, single_mul_diag, diag_mul_single, torusLie_conjEmbedding_eq_neg]
  congr 1
  · rw [sub_smul]
  · simp only [Pi.neg_apply, neg_smul, smul_neg, sub_smul]; abel

end ArtinGaloisProofs.ExteriorPowerWeights
