import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem exists_algEquiv_apply_eq_lowerTower_image {L T M F : Type} [Field L] [Field T] [Field M] [Field F]
    [Algebra L T] [Algebra L F] [Algebra F M] [Normal L T] (io : T →+* M)
    (hio : ∀ a : L, io (algebraMap L T a) = algebraMap F M (algebraMap L F a))
    (σ : M ≃ₐ[F] M) (y : T) : ∃ y', σ (io y) = io y' := by
  set p := minpoly L y
  have hsp : Splits (p.map (algebraMap L T)) := Normal.splits inferInstance y
  have hp0 : p.map (algebraMap L T) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral y))
  have hc : io.comp (algebraMap L T) = (algebraMap F M).comp (algebraMap L F) := by
    ext a; exact hio a
  have h0 : p.eval₂ ((algebraMap F M).comp (algebraMap L F)) (io y) = 0 := by
    rw [← hc, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have h1 : p.eval₂ ((algebraMap F M).comp (algebraMap L F)) (σ (io y)) = 0 := by
    have hσc : (σ.toRingEquiv.toRingHom).comp ((algebraMap F M).comp (algebraMap L F)) =
        (algebraMap F M).comp (algebraMap L F) := by
      ext a; exact σ.commutes _
    have := Polynomial.hom_eval₂ p ((algebraMap F M).comp (algebraMap L F))
      σ.toRingEquiv.toRingHom (io y)
    rw [hσc, h0, map_zero] at this
    exact this.symm
  have hx : ((p.map (algebraMap L T)).map io).IsRoot (σ (io y)) := by
    rw [Polynomial.map_map, hc, Polynomial.IsRoot, Polynomial.eval_map]; exact h1
  obtain ⟨y', hy'⟩ := hsp.mem_range_of_isRoot hp0 hx
  exact ⟨y', hy'.symm⟩

theorem upper_galois_keeps_lower_tower_holds : GaloisPreservesTowerImage := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l _ _ _ _ _ S _ io hio σ y
  have := tower_isGalois k L A l S
  exact exists_algEquiv_apply_eq_lowerTower_image io hio σ y

end G
end PadicSections
