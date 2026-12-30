import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.PowerRelationLemmas

namespace PadicSections
namespace G

section It
variable {E A : Type} [Field E] [Field A] [Algebra E A] {r : ℕ} [hr : Fact r.Prime]

theorem actsAsPadicPower_pow_apply {x z : GaloisClosureAutGroup E A} {β : ℤ_[r]} (hz : ActsAsPadicPower r x z β) (m N : ℕ)
    (b : A) (hb : (x ^ (r ^ N)) b = b) :
    (z ^ m) b = (x ^ (PadicInt.appr β N * m)) b := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hz N _ (primePow_fixes_pow_apply hb _), ← AlgEquiv.mul_apply,
        ← pow_add, Nat.mul_succ, add_comm]

theorem actsAsPadicPower_conj {x y w : GaloisClosureAutGroup E A} {a β : ℤ_[r]} (hpr : IsProPrimeElement r x)
    (hy : ActsAsPadicPower r x (y * x * y⁻¹) a) (hw : ActsAsPadicPower r x w β) :
    ActsAsPadicPower r x (y * w * y⁻¹) (β * a) := by
  intro N b hb
  obtain ⟨k, hk⟩ := hpr (y.symm b)
  have h1 : w (y.symm b) = (x ^ (PadicInt.appr β (max N k))) (y.symm b) :=
    hw _ _ (isProPrimeElement_up hk _ (le_max_right _ _))
  have h2 : (y * w * y⁻¹) b = ((y * x * y⁻¹) ^ (PadicInt.appr β (max N k))) b := by
    rw [conj_pow]
    show y (w (y.symm b)) = y ((x ^ (PadicInt.appr β (max N k))) (y.symm b))
    rw [h1]
  rw [h2, actsAsPadicPower_pow_apply hy _ N b hb]
  apply closureAut_pow_apply_eq_of_zmod_eq hb
  push_cast
  rw [padicInt_appr_cast_zmod_of_le β (le_max_left N k), ← toZModPow_eq_natCast_appr, ← toZModPow_eq_natCast_appr, ← toZModPow_eq_natCast_appr,
    map_mul, mul_comm]

theorem actsAsPadicPower_conj_pow {x y : GaloisClosureAutGroup E A} {a : ℤ_[r]} (hpr : IsProPrimeElement r x)
    (hrel : IsConjugateAdicPower r x y a) : ∀ j : ℕ, ActsAsPadicPower r x (y ^ j * x * (y ^ j)⁻¹) (a ^ j) := by
  have hy := actsAsPadicPower_of_isConjugateAdicPower hpr hrel
  intro j
  induction j with
  | zero =>
      intro N b hb
      simp only [pow_zero, one_mul, inv_one, mul_one]
      have : (x ^ 1) b = (x ^ (PadicInt.appr (1 : ℤ_[r]) N)) b := by
        apply closureAut_pow_apply_eq_of_zmod_eq hb
        rw [← toZModPow_eq_natCast_appr, map_one, Nat.cast_one]
      simpa using this
  | succ j ih =>
      have e : y ^ (j + 1) * x * (y ^ (j + 1))⁻¹ = y * (y ^ j * x * (y ^ j)⁻¹) * y⁻¹ := by
        rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
      rw [e, pow_succ]
      exact actsAsPadicPower_conj hpr hy ih

theorem powerRelation_pow {x y : GaloisClosureAutGroup E A} {a : ℤ_[r]} (hpr : IsProPrimeElement r x)
    (hrel : IsConjugateAdicPower r x y a) (j : ℕ) : IsConjugateAdicPower r x (y ^ j) (a ^ j) :=
  fun N b hb _ => actsAsPadicPower_conj_pow hpr hrel j N b hb

end It

end G
end PadicSections
