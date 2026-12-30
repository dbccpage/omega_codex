import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open MvPolynomial

theorem multiaffineNotPthPowerCharP_of (k : Type*) [Field k] {p g : ℕ} [hp : Fact p.Prime] [CharP k p]
    (f : MvPolynomial (Fin g) k) (hdeg : ∀ I ∈ f.support, ∀ i, I i ≤ 1)
    (hI : ∃ I ∈ f.support, I ≠ 0) (q : FractionRing (MvPolynomial (Fin g) k)) :
    q ^ p ≠ algebraMap _ _ f := by
  intro hq
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) k) q
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k)) b ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
  rw [div_pow, div_eq_iff (pow_ne_zero _ hbK), ← map_pow, ← map_pow, ← map_mul] at hq
  have hab : a ^ p = f * b ^ p := IsFractionRing.injective _ (FractionRing _) hq
  have hpz : ((p : ℕ) : MvPolynomial (Fin g) k) = 0 := CharP.cast_eq_zero _ p
  have hD : ∀ j, pderiv j f = 0 := by
    intro j
    have h := congrArg (pderiv j) hab
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow] at h
    simp only [smul_eq_mul, nsmul_eq_mul, hpz, zero_mul, mul_zero, zero_add] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact absurd h1 (pow_ne_zero _ hb0)
    · exact h1
  obtain ⟨I, hIs, hI0⟩ := hI
  obtain ⟨j, hj⟩ : ∃ j, I j ≠ 0 := by
    by_contra h
    push Not at h
    exact hI0 (Finsupp.ext h)
  have hj1 : I j = 1 := by have := hdeg I hIs j; omega
  set m := I - Finsupp.single j 1 with hm
  have hle : Finsupp.single j 1 ≤ I := Finsupp.single_le_iff.mpr (by omega)
  have hI' : m + Finsupp.single j 1 = I := tsub_add_cancel_of_le hle
  have hmj : m j = 0 := by rw [hm, Finsupp.tsub_apply, Finsupp.single_eq_same, hj1]
  have hc := CompatibilityTheory.MvPolynomial.coeff_pderiv (i := j) f m
  rw [hD j, CompatibilityTheory.MvPolynomial.coeff_zero, hI', hmj] at hc
  simp only [Nat.cast_zero, zero_add, mul_one] at hc
  exact (CompatibilityTheory.MvPolynomial.mem_support_iff.mp hIs) hc.symm

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
