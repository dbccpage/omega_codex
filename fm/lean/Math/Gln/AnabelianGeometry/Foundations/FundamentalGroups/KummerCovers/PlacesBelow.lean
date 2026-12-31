import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.Statements

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem gLCovUnder : PlaceLiesOverPlace := by
  intro k F F₁ _ _ _ _ _ _ _ hfd W
  refine ⟨⟨W.1.comap (algebraMap F F₁), fun c => ?_, ?_⟩, fun f => Iff.rfl⟩
  · show algebraMap F F₁ (algebraMap k F c) ∈ W.1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.2.1 c
  · intro htop
    apply W.2.2
    have hall : ∀ f : F, algebraMap F F₁ f ∈ W.1 := fun f => by
      have : f ∈ W.1.comap (algebraMap F F₁) := by rw [htop]; trivial
      exact this
    let φ : F →+* W.1 := (algebraMap F F₁).codRestrict W.1.toSubring hall
    rw [eq_top_iff]
    intro x _
    have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    obtain ⟨p, hpm, hp⟩ := hx
    have hW : IsIntegral W.1 x := by
      refine ⟨p.map φ, hpm.map φ, ?_⟩
      rw [eval₂_map]
      have : (algebraMap W.1 F₁).comp φ = algebraMap F F₁ := RingHom.ext fun _ => rfl
      rw [this]
      exact hp
    obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W.1) (K := F₁)).1 hW
    rw [← hw]
    exact w.2

end G
end PadicSections
