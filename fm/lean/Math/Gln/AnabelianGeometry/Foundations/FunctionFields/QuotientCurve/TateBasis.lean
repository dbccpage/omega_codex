import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.Basis
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.CompatibleBases
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.AlgebraicClosureBase

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC6

open PadicSections.B PadicSections.V

theorem small (K : Type) [Field K] [CharZero K] (hQ : Algebra.IsAlgebraic ℚ K) : IsAlgebraicOverPrimeField K := by
  refine Or.inl ⟨inferInstance, fun x => ?_⟩
  have hq : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have hz : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 hq
  obtain ⟨y, hy0, hy⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · have e : ((y.natAbs : ℕ) : K) * x = y • x := by
      conv_rhs => rw [h]
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [e]; exact hy
  · have e : ((y.natAbs : ℕ) : K) * x = -(y • x) := by
      conv_rhs => rw [h]
      rw [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]
    rw [e]; exact hy.neg

theorem tate_basis {K F' : Type} [Field K] [Field F'] [Algebra K F'] (p : ℕ) [Fact p.Prime]
    (g' : ℕ) (hdiv : ∀ x : PicardZero K F', ∃ y : PicardZero K F', p • y = x)
    (E : Pic0Tors K F' (p ^ 1) ≃+ (Fin (2 * g') → ZMod (p ^ 1))) :
    ∃ ψ : TateMod K F' p ≃+ (Fin g' × Bool → ℤ_[p]), IsTateBasis p ψ := by
  let eι : (Fin g' × Bool) ≃ Fin (2 * g') := Fintype.equivOfCardEq (by simp [mul_comm])
  let E1 : Pic0Tors K F' (p ^ 1) ≃+ (Fin g' × Bool → ZMod (p ^ 1)) :=
    E.trans (LinearEquiv.funCongrLeft ℤ (ZMod (p ^ 1)) eι).toAddEquiv
  obtain ⟨L, hLa, hLb, hLc⟩ := exists_compatible_primePowTorsionBasis p E1 hdiv
  obtain ⟨φ, hφ, -⟩ := exists_isTateBasis_and_torsion_lift p hLa hLb hLc
  exact ⟨φ, hφ⟩

end YFixQuotC6
end H
end PadicSections
