import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CyclicInertia
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne
noncomputable section

theorem exists_compatible_primitiveRoots_numberField (k : Type) [Field k] [NumberField k] : ∃ ε : ℕ+ → Kb k, Eps ε := by
  have : CharZero (Kb k) := charZero_of_injective_algebraMap (algebraMap k (Kb k)).injective
  let φ : k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra k ℂ := φ.toRingHom.toAlgebra
  let ψ : Kb k →ₐ[k] ℂ := IsAlgClosed.lift
  have hψ : Function.Injective ψ := ψ.toRingHom.injective
  have hpre : ∀ M : ℕ+, ∃ z : Kb k, ψ z = Complex.exp (2 * Real.pi * Complex.I / ((M : ℕ) : ℂ)) := by
    intro M
    obtain ⟨c, hc⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_isPrimitiveRoot_of_pos (k := Kb k) M.pos
    have h1 := hc.map_of_injective hψ
    obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp _ M.ne_zero).pow_eq_one
    exact ⟨c ^ i, by rw [map_pow, hi]⟩
  choose ε hε using hpre
  refine ⟨ε, fun M => ?_, fun M N => hψ ?_⟩
  · exact (IsPrimitiveRoot.map_iff_of_injective hψ).1 (by rw [hε]; exact Complex.isPrimitiveRoot_exp _ M.ne_zero)
  · rw [map_pow, hε, hε, ← Complex.exp_nat_mul]
    congr 1
    have hM : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M.ne_zero
    have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
    rw [PNat.mul_coe, Nat.cast_mul]
    field_simp

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
