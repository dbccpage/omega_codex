import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.UnipotentRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleDerivative

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem twisted_pow_sub_one_pow_eq_zero_of_log {t u : MulAut Y.Q} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) {n : ℕ} {g : Y.Q} {W : Subgroup Y.Q} (hu : u = t ^ n * MulAut.conj g) (e : C.IsOpenInvariant u W) {N} (L : IsUnipotentLogarithm W u N) {r : ℕ} (h : ∀ l : Y.Q → ℂ_[p], SurfaceGroupOuterActions.C.IsZeroExtendedHom W l → (HyperbolicCurves.lg t)^[r] l = 0) : ∀ l : Y.Q → ℂ_[p], SurfaceGroupOuterActions.C.IsZeroExtendedHom W l → ((pb u - 1) ^ r) l = 0 := by
  subst hu
  obtain ⟨G, g1, g2, H, pw⟩ := gr_ad Y
  have tG := g1 t sm
  have pk : C.IsFrattiniTrivial p (t ^ n) := g2 _ (G.pow_mem tG n)
  have cu : Continuous (t ^ n * conj g) := pk.1.comp (C.hasMultiplier_conj_one g).1
  have key : ∀ l, IsZeroExtendedHom W l → N l = (n : ℂ_[p]) • lg t l := fun l hl => by
    have a := P.log_pow_form_eq_smul L 1 hl
    rw [pow_one, one_smul] at a
    rw [← a, SO.U.mul_conj_eq_conj_mul, log_conj_mul_eq_log pk _ e.1 hl, pw t tG l n (P.pq_of_ho H e.1 hl)]
  have hoN : ∀ l, IsZeroExtendedHom W l → IsZeroExtendedHom W (N l) := fun l hl => by
    obtain ⟨m, -, hN⟩ := L
    have aN : N = aeval (pb (t ^ n * conj g)) (∑ i ∈ Finset.range m, C ((-1) ^ i / (i + 1) : ℂ_[p]) * (X - 1) ^ (i + 1)) := by
      rw [hN]
      simp only [map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [aN]; exact C.Ho_aeval_pb cu e _ hl
  have hoc : ∀ (c : ℂ_[p]) l, IsZeroExtendedHom W l → IsZeroExtendedHom W (c • l) := fun c l hl => by
    have := C.Ho_aeval_pb cu e (C c) hl
    simpa using this
  refine pullback_sub_one_pow_eq_zero_of_log_pow cu e L r fun l hl => ?_
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · rcases r with _ | r
    · simpa using h l hl
    · rw [pow_succ, Module.End.mul_apply, key l hl]; simp
  · have hn : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
    have ind : ∀ (r : ℕ) l, IsZeroExtendedHom W l → IsZeroExtendedHom W ((lg t)^[r] l) ∧ (N ^ r) l = (n : ℂ_[p]) ^ r • (lg t)^[r] l := by
      intro r
      induction r with
      | zero => intro l hl; exact ⟨hl, by simp⟩
      | succ r ih =>
        intro l hl
        obtain ⟨a, b⟩ := ih l hl
        have k1 := key _ a
        have k2 : lg t ((lg t)^[r] l) = (n : ℂ_[p])⁻¹ • N ((lg t)^[r] l) := by
          rw [k1, smul_smul, inv_mul_cancel₀ hn, one_smul]
        rw [Function.iterate_succ_apply']
        refine ⟨by rw [k2]; exact hoc _ _ (hoN _ a), ?_⟩
        rw [pow_succ' N r, Module.End.mul_apply, b, map_smul, k1, smul_smul, pow_succ (n : ℂ_[p]) r]
    rw [(ind r l hl).2, h l hl, smul_zero]
end ProPGrothendieck.SO.A.B
