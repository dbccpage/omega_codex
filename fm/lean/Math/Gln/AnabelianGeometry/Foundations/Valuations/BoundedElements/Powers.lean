import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Statements

noncomputable section

namespace PadicSections.G.PowerStepMinpolyBound

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.MinpolyDegreeBoundStatements Polynomial

theorem polynomialIsPowerOfMinpoly_holds : PolynomialIsPowerOfMinpoly := by
  intro p _ d k _ _ _ t P hP hroot
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed (MvRatFuncZMod p d)
  have ht : IsIntegral (MvRatFuncZMod p d) t := Algebra.IsIntegral.isIntegral t
  have hirr := minpoly.irreducible ht
  have hmon := minpoly.monic ht
  have hfdeg : 0 < (minpoly (MvRatFuncZMod p d) t).natDegree := minpoly.natDegree_pos ht
  suffices H : ∀ n, ∀ Q : (MvRatFuncZMod p d)[X], Q.natDegree = n → Q ≠ 0 →
      (∀ z : k, (Q.map (algebraMap (MvRatFuncZMod p d) k)).IsRoot z → aeval z (minpoly (MvRatFuncZMod p d) t) = 0) →
      ∃ c : MvRatFuncZMod p d, ∃ s : ℕ, Q = C c * minpoly (MvRatFuncZMod p d) t ^ s from H _ P rfl hP hroot
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hQn hQ0 hQr
  by_cases hn : n = 0
  · subst hn
    exact ⟨Q.coeff 0, 0, by rw [pow_zero, mul_one]; exact eq_C_of_natDegree_eq_zero hQn⟩
  have hdeg : (Q.map (algebraMap (MvRatFuncZMod p d) k)).degree ≠ 0 := by
    rw [degree_map, degree_eq_natDegree hQ0, hQn]; exact_mod_cast hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hfz : minpoly (MvRatFuncZMod p d) t = minpoly (MvRatFuncZMod p d) z :=
    minpoly.eq_of_irreducible_of_monic hirr (hQr z hz) hmon
  have hdvd : minpoly (MvRatFuncZMod p d) t ∣ Q := by
    rw [hfz]; apply minpoly.dvd
    rw [aeval_def, eval₂_eq_eval_map]; exact hz
  obtain ⟨Q', hQ'⟩ := hdvd
  have hQ'0 : Q' ≠ 0 := by rintro rfl; rw [mul_zero] at hQ'; exact hQ0 hQ'
  have hQ'deg : Q'.natDegree < n := by
    have := natDegree_mul (minpoly.ne_zero ht) hQ'0
    rw [← hQ', hQn] at this; omega
  obtain ⟨c, s, hcs⟩ := ih _ hQ'deg Q' rfl hQ'0 (by
    intro w hw
    apply hQr w
    rw [hQ', Polynomial.map_mul, IsRoot, eval_mul]
    rw [IsRoot] at hw; rw [hw, mul_zero])
  exact ⟨c, s + 1, by rw [hQ', hcs, pow_succ]; ring⟩

end PadicSections.G.PowerStepMinpolyBound
