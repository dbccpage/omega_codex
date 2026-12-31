import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Statements

noncomputable section

namespace PadicSections.G.PrimitivePolynomialMultiple

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.MinpolyDegreeBoundStatements Polynomial

theorem existsPrimitiveMultiple_holds : ExistsPrimitiveMultiple := by
  intro p _ d f hf
  letI : NormalizationMonoid (Ap p d) := UniqueFactorizationMonoid.normalizationMonoid.toNormalizationMonoid
  letI : NormalizedGCDMonoid (Ap p d) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors (Ap p d)) f
  set g := IsLocalization.integerNormalization (nonZeroDivisors (Ap p d)) f
  have hinj := IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d)
  have hb0 : algebraMap (Ap p d) (MvRatFuncZMod p d) b ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero b.2 (hinj (by rw [h, map_zero]))
  have hgmap : g.map (algebraMap (Ap p d) (MvRatFuncZMod p d)) = C (algebraMap (Ap p d) (MvRatFuncZMod p d) b) * f := by
    rw [hb, ← IsScalarTower.algebraMap_smul (MvRatFuncZMod p d) (b : Ap p d) f, Polynomial.smul_eq_C_mul]
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hgmap
    exact mul_ne_zero (C_ne_zero.mpr hb0) hf hgmap.symm
  have hc0 : g.content ≠ 0 := fun h => hg0 (Polynomial.content_eq_zero_iff.mp h)
  have hc0' : algebraMap (Ap p d) (MvRatFuncZMod p d) g.content ≠ 0 :=
    fun h => hc0 (hinj (by rw [h, map_zero]))
  refine ⟨g.primPart, Polynomial.isPrimitive_primPart g,
    algebraMap (Ap p d) (MvRatFuncZMod p d) b / algebraMap (Ap p d) (MvRatFuncZMod p d) g.content,
    div_ne_zero hb0 hc0', ?_⟩
  have h1 := congrArg (Polynomial.map (algebraMap (Ap p d) (MvRatFuncZMod p d))) g.eq_C_content_mul_primPart
  rw [hgmap, Polynomial.map_mul, map_C] at h1
  have h2 : C (algebraMap (Ap p d) (MvRatFuncZMod p d) g.content) *
      (C (algebraMap (Ap p d) (MvRatFuncZMod p d) b / algebraMap (Ap p d) (MvRatFuncZMod p d) g.content) * f) =
      C (algebraMap (Ap p d) (MvRatFuncZMod p d) b) * f := by
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hc0']
  rw [h1] at h2
  exact (mul_left_cancel₀ (C_ne_zero.mpr hc0') h2).symm

end PadicSections.G.PrimitivePolynomialMultiple
