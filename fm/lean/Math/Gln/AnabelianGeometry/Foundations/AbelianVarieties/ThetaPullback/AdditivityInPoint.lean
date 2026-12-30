import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ProductFunctionExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaPullback_add_of_finite_of_ratio (hH : ThetaZeroPlacesFinite) (hH1 : ThetaRatioIsValue) : Ktc := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ a a' D D' e e' c c' hc hc'
  have hex := fun b => exists_thetaLocalCondition_add hH hH1 p K k Ω hp hU C hC h T hT π hπ a a' D D' e e' c c' hc hc' b
  refine ⟨fun b => (hex b).choose, ?_⟩
  intro V y b τ hV hτ hb
  subst hτ
  obtain ⟨l, q⟩ := (hex b).choose_spec V y hV hb
  refine ⟨l, ?_⟩
  rw [q, Pi.mul_apply, Pi.mul_apply, Units.val_mul]

end PadicSections.G.Mv
