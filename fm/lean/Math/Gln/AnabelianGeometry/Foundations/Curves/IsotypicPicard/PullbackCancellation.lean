import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.LevelFixedField
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.EffectiveDegreeZero

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem zpow_eq_zpow_of_zpow_mul_eq {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0)
    {m : ℕ} (hm : m ≠ 0) {x y : ℤ} (h : a ^ ((m : ℤ) * x) = b ^ ((m : ℤ) * y)) : a ^ x = b ^ y := by
  rw [mul_comm (m : ℤ) x, mul_comm (m : ℤ) y, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast] at h
  have hu : ∀ c : Γ, c ≠ 0 → ∀ z : ℤ, c ^ z ≠ 0 := fun c hc z => zpow_ne_zero z hc
  set A := Units.mk0 (a ^ x) (hu a ha x)
  set B' := Units.mk0 (b ^ y) (hu b hb y)
  have hAB : A ^ m = B' ^ m := by
    apply Units.ext
    simpa [A, B'] using h
  have := pow_left_injective (M := Γˣ) hm hAB
  have h2 := congrArg (fun u : Γˣ => (u : Γ)) this
  simpa [A, B'] using h2

theorem pullback_of_nsmul_pullback {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C₀ Cm : Cv k Ω}
    (j : C₀.F →ₐ[Ω] Cm.F) {X : C₀.Dv} {Y : Cm.Dv} {m : ℕ} (hm : m ≠ 0) (h : ZarhinThetaJacobians.IsDivisorPullback₂ j (m • X) (m • Y)) :
    ZarhinThetaJacobians.IsDivisorPullback₂ j X Y := by
  intro W V t u hWV ht hu
  have h1 := h W V t u hWV ht hu
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at h1
  have ht0 : t ≠ 0 := fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have hu0 : u ≠ 0 := fun h0 => B.Voc_unif_ne_zero W hu (by rw [h0, map_zero])
  have hjt : j t ≠ 0 := by simpa using ht0
  refine zpow_eq_zpow_of_zpow_mul_eq ((Valuation.ne_zero_iff _).mpr hjt) ((Valuation.ne_zero_iff _).mpr hu0) hm ?_
  exact_mod_cast h1

end PadicSections.G.Mv
