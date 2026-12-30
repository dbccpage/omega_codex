import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.CommutatorLemmas

namespace PadicSections
namespace G

theorem inertiaCommutatorIsWild_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : InertiaCommutatorIsWild p ka E A := by
  intro hS W _ g h hg hh
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  refine ⟨isInertiaElement_mul (isInertiaElement_mul (isInertiaElement_mul hg hh)
    (isInertiaElement_inv hg)) (isInertiaElement_inv hh), fun a ha => ?_⟩
  have hk : g * h * g⁻¹ * h⁻¹ = (g * h) * (h * g)⁻¹ := by group
  have hab : (h * g) ((h * g)⁻¹ a) = a := (h * g).apply_symm_apply a
  set b := (h * g)⁻¹ a with hbd
  have hb : b ≠ 0 := by
    intro h0; apply ha; rw [← hab, h0, map_zero]
  have hka : (g * h * g⁻¹ * h⁻¹) a = g (h b) := by
    rw [hk, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have ha' : a = h (g b) := by rw [← hab, AlgEquiv.mul_apply]
  set u := h b * b⁻¹ with hud
  set w := g b * b⁻¹ with hwd
  have hub : h b = u * b := by rw [hud]; field_simp
  have hwb : g b = w * b := by rw [hwd]; field_simp
  have hu1 : W.valuation u = 1 := valuation_map_mul_inv_eq_one hh.1 hb
  have hw1 : W.valuation w = 1 := valuation_map_mul_inv_eq_one hg.1 hb
  have hu0 : u ≠ 0 := by intro h0; rw [h0, map_zero] at hu1; exact zero_ne_one hu1
  have hw0 : w ≠ 0 := by intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hhw : h w ≠ 0 := by simpa using hw0
  have hgu : g u ≠ 0 := by simpa using hu0
  have e : g (h b) * a⁻¹ = (g u * u⁻¹) * (h w * w⁻¹)⁻¹ := by
    have e1 : g (h b) = g u * w * b := by rw [hub, map_mul, hwb]; ring
    have e2 : a = h w * u * b := by rw [ha', hwb, map_mul, hub]; ring
    rw [e1, e2]
    field_simp
  rw [hka, e]
  exact isCongruentOneAt_mul (isCongruentOneAt_map_mul_inv hg hu1) (isCongruentOneAt_inv (isCongruentOneAt_map_mul_inv hh hw1))

end G
end PadicSections
