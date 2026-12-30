import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

section It
variable {E A : Type} [Field E] [Field A] [Algebra E A] {r : ℕ} [hr : Fact r.Prime]

theorem toZModPow_eq_natCast_appr (n : ℕ) (β : ℤ_[r]) :
    PadicInt.toZModPow n β = ((PadicInt.appr β n : ℕ) : ZMod (r ^ n)) := rfl

theorem pow_mul_apply_eq_of_primePow_fixed {x : GaloisClosureAutGroup E A} {b : A} {N : ℕ} (h : (x ^ (r ^ N)) b = b) :
    ∀ q : ℕ, (x ^ (r ^ N * q)) b = b := by
  intro q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, h, ih]

theorem closureAut_pow_apply_eq_of_zmod_eq {x : GaloisClosureAutGroup E A} {b : A} {N : ℕ} (h : (x ^ (r ^ N)) b = b)
    {n n' : ℕ} (hn : (n : ZMod (r ^ N)) = (n' : ZMod (r ^ N))) : (x ^ n) b = (x ^ n') b := by
  rw [ZMod.natCast_eq_natCast_iff'] at hn
  have e1 : (x ^ n) b = (x ^ (n % r ^ N)) b := by
    conv_lhs => rw [← Nat.mod_add_div n (r ^ N)]
    rw [pow_add, AlgEquiv.mul_apply, pow_mul_apply_eq_of_primePow_fixed h]
  have e2 : (x ^ n') b = (x ^ (n' % r ^ N)) b := by
    conv_lhs => rw [← Nat.mod_add_div n' (r ^ N)]
    rw [pow_add, AlgEquiv.mul_apply, pow_mul_apply_eq_of_primePow_fixed h]
  rw [e1, e2, hn]

theorem primePow_fixes_pow_apply {x : GaloisClosureAutGroup E A} {b : A} {N : ℕ} (h : (x ^ (r ^ N)) b = b) (i : ℕ) :
    (x ^ (r ^ N)) ((x ^ i) b) = (x ^ i) b := by
  rw [← AlgEquiv.mul_apply, ← pow_add, add_comm, pow_add, AlgEquiv.mul_apply, h]

def ActsAsPadicPower (r : ℕ) [Fact r.Prime] (x z : GaloisClosureAutGroup E A) (β : ℤ_[r]) : Prop :=
  ∀ (N : ℕ) (b : A), (x ^ (r ^ N)) b = b → z b = (x ^ (PadicInt.appr β N)) b

theorem padicInt_appr_cast_zmod_of_le (β : ℤ_[r]) {N K : ℕ} (hNK : N ≤ K) :
    ((PadicInt.appr β K : ℕ) : ZMod (r ^ N)) = ((PadicInt.appr β N : ℕ) : ZMod (r ^ N)) := by
  rw [← toZModPow_eq_natCast_appr N β, ← PadicInt.cast_toZModPow N K hNK β, toZModPow_eq_natCast_appr K β,
    ZMod.cast_natCast (pow_dvd_pow r hNK)]

theorem actsAsPadicPower_of_isConjugateAdicPower {x y : GaloisClosureAutGroup E A} {a : ℤ_[r]} (hpr : IsProPrimeElement r x)
    (hrel : IsConjugateAdicPower r x y a) : ActsAsPadicPower r x (y * x * y⁻¹) a := by
  intro N b hb
  obtain ⟨k, hk⟩ := hpr (y.symm b)
  have hK := hrel (max N k) b (isProPrimeElement_up hb _ (le_max_left _ _))
    (isProPrimeElement_up hk _ (le_max_right _ _))
  rw [hK]
  exact closureAut_pow_apply_eq_of_zmod_eq hb (padicInt_appr_cast_zmod_of_le a (le_max_left _ _))

end It

end G
end PadicSections
