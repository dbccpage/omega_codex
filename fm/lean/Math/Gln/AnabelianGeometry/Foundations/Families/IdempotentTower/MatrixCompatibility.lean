import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.TransitionCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace MatrixCompatibility

open TruncatedWittModel IdempotentCornerMaps TransitionCompatibility

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem toMatrix_cornerMap_eq_red (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (Sl : Set Sg)
    (e e' g : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (he : IsWordEndomorphismFamily Md Sl e) (hg : IsWordEndomorphismFamily Md Sl g)
    (rh rh' : ℕ) (b : ∀ κ, Module.Basis (Fin rh) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))
    (b' : ∀ κ, Module.Basis (Fin rh') (PowerQuotientRing W p κ) (LinearMap.range (e' κ)))
    (hb : ∀ κ i, Md.ps κ ((b (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b κ i : Md.L κ) : Md.A κ))
    (hb' : ∀ κ i, Md.ps κ ((b' (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) =
      ((b' κ i : Md.L κ) : Md.A κ)) (κ : ℕ) (i : Fin rh) (j : Fin rh') :
    LinearMap.toMatrix (b' κ) (b κ) (cornerMap Md κ (e κ) (g κ) (e' κ)) i j =
      red W p κ (LinearMap.toMatrix (b' (κ + 1)) (b (κ + 1))
        (cornerMap Md (κ + 1) (e (κ + 1)) (g (κ + 1)) (e' (κ + 1))) i j) := by
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  set y := cornerMap Md (κ + 1) (e (κ + 1)) (g (κ + 1)) (e' (κ + 1)) (b' (κ + 1) j) with hydef
  set c := (b (κ + 1)).repr y
  have hy : y = ∑ i, c i • b (κ + 1) i := ((b (κ + 1)).sum_repr y).symm
  have hps : Md.ps κ ((y : Md.L (κ + 1)) : Md.A (κ + 1)) =
      ∑ i, red W p κ (c i) • ((b κ i : Md.L κ) : Md.A κ) := by
    rw [hy]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hAx.2.2.2.1, hb]
  have hz : cornerMap Md κ (e κ) (g κ) (e' κ) (b' κ j) = ∑ i, red W p κ (c i) • b κ i := by
    apply Subtype.ext; apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [← hps, hydef]
    exact (transition_cornerMap_compat Md hAx Sl e e' g he hg κ _ _ (hb' κ j)).symm
  rw [hz, Module.Basis.repr_sum_self]

end MatrixCompatibility
end G
end PadicSections
