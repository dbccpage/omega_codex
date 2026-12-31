import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₀ {L : Type} [Field L] (W : ValuationSubring L) (x : L) :
    W.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ W := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    constructor
    · intro h
      have h0 : W.valuation x ≠ 0 := by simpa using hx
      exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, h⟩
    · intro h
      have h0 : W.valuation x ≠ 0 := by simpa using hx
      exact (one_lt_inv_iff₀.1 h).2

theorem inertiaSet_eq_singleton_of_comap {F L L' : Type} [Field F] [Field L] [Field L'] [Algebra F L]
    [Algebra F L'] (i : F ≃+* F) (j : L ≃+* L')
    (hj : ∀ f : F, j (algebraMap F L f) = algebraMap F L' (i f))
    (W' : ValuationSubring L') (h : inertiaSet F L (W'.comap j.toRingHom) = {1}) :
    inertiaSet F L' W' = {1} := by
  ext τ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hτ
    let τ0 : L ≃ₐ[F] L :=
      { toRingEquiv := (j.trans τ.toRingEquiv).trans j.symm
        commutes' := fun f => by
          show j.symm (τ (j (algebraMap F L f))) = algebraMap F L f
          rw [hj, τ.commutes, ← hj, RingEquiv.symm_apply_apply] }
    have hτ0 : τ0 ∈ inertiaSet F L (W'.comap j.toRingHom) := by
      have e : ∀ a, j (τ0 a) = τ (j a) := fun a => by
        show j (j.symm (τ (j a))) = τ (j a)
        exact RingEquiv.apply_symm_apply _ _
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · simp only [ValuationSubring.mem_comap]
        show j (τ0 a) ∈ W' ↔ j a ∈ W'
        rw [e]; exact hτ.1 (j a)
      · rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₀]
        have ha' : j a ∈ W' := ValuationSubring.mem_comap.1 ha
        have h2 := (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₀ W' _).1 (hτ.2 (j a) ha')
        rcases h2 with h2 | h2
        · left
          apply j.injective
          rw [map_sub, e, h2, map_zero]
        · right
          rw [ValuationSubring.mem_comap]
          show j (τ0 a - a)⁻¹ ∉ W'
          rwa [map_inv₀, map_sub, e]
    rw [h] at hτ0
    ext x
    have := congrArg (fun g : L ≃ₐ[F] L => j (g (j.symm x))) hτ0
    have e2 : j (τ0 (j.symm x)) = τ x := by
      show j (j.symm (τ (j (j.symm x)))) = τ x
      simp
    rw [e2] at this
    simpa using this
  · rintro rfl
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp
