import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.VanishingReduction
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.Orders

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem noExactFormClassInvariant_holds : NoExactFormClassInvariant := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC Δ D D' hpr hNo f hf
  obtain ⟨u, hu0, hu⟩ := hpr
  have : CharP K p := hUm.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hdu : Δ.dr (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow]
    simp [CharP.cast_eq_zero]
  have hd : Δ.dr (u ^ p * f) = u ^ p * Δ.dr f := by
    rw [Derivation.leibniz, hdu, smul_zero, add_zero, smul_eq_mul]
  have hmem : Δ.dr (u ^ p * f) ∈ Δ.FormsWithBoundedPoles (p • D') := by
    rw [hd]
    unfold CoordinateDerivation₂.FormsWithBoundedPoles at hf ⊢
    rw [mem_riemannRochSpace_iff₂] at hf ⊢
    intro V t ht
    have h1 := hf V t ht
    have h2 := hu V t ht
    have hvt := valuation_uniformizer_pos ht
    rw [map_mul, map_pow, h2, ← zpow_natCast, ← zpow_mul]
    calc V.1.valuation t ^ ((D - D') V * (p : ℤ)) * V.1.valuation (Δ.dr f)
        ≤ V.1.valuation t ^ ((D - D') V * (p : ℤ)) * V.1.valuation t ^ (-((Δ.K₀ + p • D) V)) :=
          mul_le_mul_right h1 _
      _ = V.1.valuation t ^ (-((Δ.K₀ + p • D') V)) := by
          rw [← zpow_add₀ (ne_of_gt hvt)]
          congr 1
          simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul]
          ring
  have h0 := hNo _ hmem
  rw [hd] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hu0)

end PadicSections.G
