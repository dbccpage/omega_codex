import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PolynomialRing
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.DiscreteDenominators

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra F F'] [Algebra K F']
  [IsScalarTower K F F']

theorem exists_div_X_sub_C_coeff_mem (P : ValuationSubring F) (p : F[X]) (hp : ∀ i, p.coeff i ∈ P) (a : F)
    (ha : a ∈ P) : ∃ (q : F[X]) (e : F), (∀ i, q.coeff i ∈ P) ∧ e ∈ P ∧
      p = C e + (X - C a) * q := by
  classical
  set T := P.toSubring
  have hpc : (↑p.coeffs : Set F) ⊆ T := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hp n
  set pT := p.toSubring T hpc
  set aT : T := ⟨a, ha⟩
  have h := modByMonic_add_div pT (X - C aT)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  refine ⟨(pT /ₘ (X - C aT)).map T.subtype, ((Polynomial.eval aT pT : T) : F), fun i => ?_, (Polynomial.eval aT pT).2, ?_⟩
  · rw [coeff_map]; exact ((pT /ₘ (X - C aT)).coeff i).2
  · have h2 := congrArg (Polynomial.map T.subtype) h
    rw [map_toSubring, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X,
      Polynomial.map_C, Polynomial.map_C] at h2
    exact h2.symm

theorem mul_prod_sub_primitiveRoot_pow_mul_eq {l : ℕ} (hl : 0 < l) {ζ w : K} (hζ : IsPrimitiveRoot ζ l) (z : F') :
    (z - algebraMap K F' w) * ∏ i ∈ Finset.range (l - 1), (z - algebraMap K F' (ζ ^ (i + 1) * w)) =
      z ^ l - algebraMap K F' (w ^ l) := by
  have h := X_pow_sub_C_eq_prod hζ hl (rfl : w ^ l = w ^ l)
  have h2 := congrArg (aeval z) h
  rw [map_sub, map_pow, aeval_X, aeval_C, map_prod] at h2
  rw [h2]
  have hl' : l = (l - 1) + 1 := by omega
  conv_rhs => rw [hl', Finset.prod_range_succ']
  simp only [map_sub, aeval_X, aeval_C, pow_zero, one_mul]
  ring

end G
end PadicSections
