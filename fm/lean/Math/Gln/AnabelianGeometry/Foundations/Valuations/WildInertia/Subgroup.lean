import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.CongruentToOne
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AutomorphismPeriods
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FiniteFormStatements

namespace PadicSections
namespace G

theorem wildInertiaNormalSubgroup_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : WildInertiaNormalSubgroup p ka E A := by
  intro _ W _
  refine ⟨⟨isInertiaElement_one W, fun a ha => by simp [ha]⟩, ?_, ?_, ?_⟩
  · intro u v hu hv
    refine ⟨isInertiaElement_mul hu.1 hv.1, fun a ha => ?_⟩
    have hva : v a ≠ 0 := by simpa using ha
    have e : (u * v) a * a⁻¹ = (u (v a) * (v a)⁻¹) * (v a * a⁻¹) := by
      rw [AlgEquiv.mul_apply]; field_simp
    rw [e]
    exact isCongruentOneAt_mul (hu.2 _ hva) (hv.2 a ha)
  · intro u hu
    refine ⟨isInertiaElement_inv hu.1, fun a ha => ?_⟩
    have hub : u (u⁻¹ a) = a := u.apply_symm_apply a
    have hb : u⁻¹ a ≠ 0 := by
      intro h0; apply ha; rw [← hub, h0, map_zero]
    have e : u⁻¹ a * a⁻¹ = (u (u⁻¹ a) * (u⁻¹ a)⁻¹)⁻¹ := by
      rw [hub]; field_simp
    rw [e]
    exact isCongruentOneAt_inv (hu.2 _ hb)
  · intro g u hg hu
    refine ⟨isInertiaElement_conj_of_fixes hu.1 hg.1, fun a ha => ?_⟩
    have hgb : g (g⁻¹ a) = a := g.apply_symm_apply a
    have hb : g⁻¹ a ≠ 0 := by
      intro h0; apply ha; rw [← hgb, h0, map_zero]
    have e : (g * u * g⁻¹) a * a⁻¹ = g (u (g⁻¹ a) * (g⁻¹ a)⁻¹) := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, map_mul, map_inv₀, hgb]
    rw [e]
    exact isCongruentOneAt_map hg.1 (hu.2 _ hb)

end G
end PadicSections
