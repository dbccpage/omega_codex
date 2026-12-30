import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.AdjoinRootAction
noncomputable section
open Classical
set_option linter.style.haveILetI false
namespace PadicSections.G.StableSpanCommutant

theorem sa_span {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H] (L : AddSubgroup H) (x : H)
    (h : PadicSections.G.LocalCurveModels.IsInSaturation L x) : x ∈ Submodule.span K (L : Set H) := by
  obtain ⟨N, hN, hx⟩ := h
  have e : x = ((N : K)⁻¹) • (N • x) := by
    rw [← Int.cast_smul_eq_zsmul K, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hN), one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

theorem span_stable {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H] (L : AddSubgroup H)
    (f : H →ₗ[K] H) (h : ∀ j ∈ L, PadicSections.G.LocalCurveModels.IsInSaturation L (f j)) : ∀ j ∈ Submodule.span K (L : Set H), f j ∈ Submodule.span K (L : Set H) := by
  intro j hj
  have hle : Submodule.span K (L : Set H) ≤ (Submodule.span K (L : Set H)).comap f := by
    rw [Submodule.span_le]
    intro y hy
    exact sa_span L _ (h y hy)
  exact hle hj

theorem restrict_aeval {K V : Type} [Field K] [AddCommGroup V] [Module K V] (a : Module.End K V) (W : Submodule K V)
    (h : ∀ w ∈ W, a w ∈ W) (c : Polynomial K) : ∀ w : W, ((Polynomial.aeval (a.restrict h) c) w : V) = Polynomial.aeval a c w := by
  induction c using Polynomial.induction_on with
  | C r => intro w; simp [Polynomial.aeval_C, Module.algebraMap_end_apply]
  | add p q hp hq => intro w; simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n r ih =>
    intro w
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval (a.restrict h)), map_mul (Polynomial.aeval a), Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply,
      Module.End.mul_apply, ih, LinearMap.restrict_apply]

theorem dvd_stable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (q : Polynomial K) (hq : Irreducible q) (a : Module.End K V) (h : Polynomial.aeval a q = 0) (W : Submodule K V)
    (hW : ∀ w ∈ W, a w ∈ W) : q.natDegree ∣ Module.finrank K W := by
  refine PadicSections.G.AdjoinRootFinrank.dvd_finrank q hq (a.restrict hW) ?_
  refine LinearMap.ext fun w => Subtype.ext ?_
  rw [restrict_aeval a W hW q w, h]
  rfl

end PadicSections.G.StableSpanCommutant
