import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.Psi

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial PsiSemilinearData

variable (X : FrobeniusLevelData)

def YInverse (hX : X.IsFrobeniusLevelData) : X.A := ↑((isUnit_y X hX).unit⁻¹)

theorem y_mul_yInverse (hX : X.IsFrobeniusLevelData) : X.Dt.y * X.YInverse hX = 1 :=
  IsUnit.mul_val_inv _

theorem si_yInverse_eq_pow_q (hX : X.Dt.si X.Dt.y = X.Dt.y ^ X.q) (hX' : X.IsFrobeniusLevelData) :
    X.Dt.si (X.YInverse hX') = X.YInverse hX' ^ X.q := by
  have h1 := y_mul_yInverse X hX'
  calc X.Dt.si (X.YInverse hX') = X.Dt.si (X.YInverse hX') * (X.Dt.y * X.YInverse hX') ^ X.q := by
        rw [h1, one_pow, mul_one]
    _ = X.Dt.si (X.Dt.y * X.YInverse hX') * X.YInverse hX' ^ X.q := by
        rw [map_mul, hX, mul_pow]; ring
    _ = X.YInverse hX' ^ X.q := by rw [h1, map_one, one_mul]

def PsiAddHom : X.A →+ X.A := AddMonoidHom.mk' (psi X.Dt) (psi_frobeniusLevel_add X)

theorem psiAddHom_apply (a : X.A) : X.PsiAddHom a = psi X.Dt a := rfl

theorem psi_y_pow_mul_yInverse_pow (hX : X.IsFrobeniusLevelData) (l i : ℕ) (hl : l < X.q) (hi : i < X.q) :
    psi X.Dt (X.Dt.y ^ l * X.YInverse hX ^ i) = if l = i then 1 else 0 := by
  have h1 := y_mul_yInverse X hX
  rcases le_or_gt i l with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : X.Dt.y ^ (i + d) * X.YInverse hX ^ i = X.Dt.y ^ d := by
      rw [pow_add, mul_comm (X.Dt.y ^ i), mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    rw [this, psi_coordinate_pow_of_lt X d (by omega)]
    by_cases hd : d = 0 <;> simp [hd]
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hi
    have key : X.Dt.y ^ l * X.YInverse hX ^ i =
        X.Dt.si (X.YInverse hX) * X.Dt.y ^ (l + e + 1) := by
      rw [si_yInverse_eq_pow_q X (frobeniusLift_y X hX) hX, he]
      have : X.YInverse hX ^ (i + e + 1) * X.Dt.y ^ (l + e + 1) =
          X.Dt.y ^ l * X.YInverse hX ^ i * (X.Dt.y * X.YInverse hX) ^ (e + 1) := by ring
      rw [this, h1, one_pow, mul_one]
    rw [key, WordProductSplitting.psi_section_mul, psi_coordinate_pow_of_lt X _ (by omega), if_neg (by omega), if_neg (by omega),
      mul_zero]

theorem psi_frobeniusLevel_zero : psi X.Dt 0 = 0 := by
  have := WordProductSplitting.psi_section_mul X.Dt 0 0
  simpa using this

theorem eq_sum_sigma_psi_mul_y_pow (hX : X.IsFrobeniusLevelData) (a : X.A) :
    a = ∑ i ∈ Finset.range X.q, X.Dt.si (psi X.Dt (a * X.YInverse hX ^ i)) * X.Dt.y ^ i := by
  set b := (Equiv.ofBijective _ X.Dt.dec).symm a with hb
  have ha : a = ∑ l : Fin X.q, X.Dt.si (b l) * X.Dt.y ^ (l : ℕ) := by
    have := (Equiv.ofBijective _ X.Dt.dec).apply_symm_apply a
    rw [Equiv.ofBijective_apply] at this
    exact this.symm
  have hc : ∀ i (hi : i < X.q), psi X.Dt (a * X.YInverse hX ^ i) = b ⟨i, hi⟩ := by
    intro i hi
    conv_lhs => rw [ha]
    rw [Finset.sum_mul, ← psiAddHom_apply, map_sum]
    simp only [psiAddHom_apply, mul_assoc, WordProductSplitting.psi_section_mul]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin X.q)]
    · rw [psi_y_pow_mul_yInverse_pow X hX i i hi hi, if_pos rfl, mul_one]
    · intro l _ hl
      rw [psi_y_pow_mul_yInverse_pow X hX l i l.isLt hi, if_neg, mul_zero]
      intro h
      apply hl
      exact Fin.ext h
    · simp
  have : ∑ i ∈ Finset.range X.q, X.Dt.si (psi X.Dt (a * X.YInverse hX ^ i)) * X.Dt.y ^ i =
      ∑ l : Fin X.q, X.Dt.si (b l) * X.Dt.y ^ (l : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [hc l l.isLt]
  rw [this, ← ha]

theorem sum_range_mul_eq_sum_sum_range (f : ℕ → X.A) (q R : ℕ) :
    ∑ k ∈ Finset.range (q * R), f k = ∑ j ∈ Finset.range R, ∑ i ∈ Finset.range q, f (q * j + i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem eq_sum_iterate_psi_mul_coordinate_pow (hX : X.IsFrobeniusLevelData) (n : ℕ) (a : X.A) :
    a = ∑ k ∈ Finset.range (X.q ^ n),
      X.Dt.si^[n] ((psi X.Dt)^[n] (a * X.YInverse hX ^ k)) * X.Dt.y ^ k := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hsy := frobeniusLift_y X hX
    have hsu := si_yInverse_eq_pow_q X hsy hX
    conv_lhs => rw [eq_sum_sigma_psi_mul_y_pow X hX a]
    rw [pow_succ', sum_range_mul_eq_sum_sum_range, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ih (psi X.Dt (a * X.YInverse hX ^ i)), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    have e1 : psi X.Dt (a * X.YInverse hX ^ i) * X.YInverse hX ^ j =
        psi X.Dt (a * X.YInverse hX ^ (X.q * j + i)) := by
      rw [mul_comm, ← WordProductSplitting.psi_section_mul, map_pow, hsu, ← pow_mul, pow_add]
      congr 1
      ring
    rw [e1, map_mul, map_pow, hsy, ← Function.iterate_succ_apply' X.Dt.si,
      ← Function.iterate_succ_apply (psi X.Dt), ← pow_mul, mul_assoc, ← pow_add]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
