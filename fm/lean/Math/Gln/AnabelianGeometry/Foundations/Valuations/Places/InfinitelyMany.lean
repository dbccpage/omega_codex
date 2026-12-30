import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.InfinitelyManyPlaces

namespace PadicSections
namespace G
namespace GoodPlacesInfinite
open Polynomial

theorem places_infinite {ka K Dd : Type} [Field ka] [Field K] [Algebra ka K] [Field Dd]
    (hF : B.IsFunField ka K) (ψ : K →+* Dd) : {s : ValuationSubring Dd | s ≠ ⊤}.Infinite := by
  classical
  obtain ⟨x, hx, -⟩ := hF.2.1
  let φ : ka[X] →+* Dd := ψ.comp (aeval x : ka[X] →ₐ[ka] K).toRingHom
  have hφ : Function.Injective φ :=
    ψ.injective.comp ((transcendental_iff_injective).1 hx)
  set S := {p : ka[X] | p.Monic ∧ Irreducible p}
  have key : ∀ p ∈ S, ∃ V : ValuationSubring Dd, (φ p)⁻¹ ∉ V ∧
      ∀ q : ka[X], q ∉ Ideal.span {p} → (φ q)⁻¹ ∈ V := fun p hp =>
    pgNpPlaces_key φ hφ p hp.2
  choose! F hF1 hF2 using key
  have hnot : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → q ∉ Ideal.span {p} := by
    intro p hp q hq hpq hmem
    rw [Ideal.mem_span_singleton] at hmem
    exact hpq (eq_of_monic_of_associated hp.1 hq.1 (hp.2.associated_of_dvd hq.2 hmem))
  have hinj : Set.InjOn F S := by
    intro p hp q hq hpq
    by_contra hne
    have := hF2 p hp q (hnot p hp q hq hne)
    rw [hpq] at this
    exact hF1 q hq this
  have himg : F '' S ⊆ {s : ValuationSubring Dd | s ≠ ⊤} := by
    rintro _ ⟨p, hp, rfl⟩ htop
    apply hF1 p hp
    rw [htop]
    exact ValuationSubring.mem_top _
  exact Set.Infinite.mono himg ((Set.infinite_image_iff hinj).2 (irr_infinite ka))

theorem good_infinite {ka K Dd : Type} [Field ka] [Field K] [Algebra ka K] [Field Dd]
    (hF : B.IsFunField ka K) (ψ : K →+* Dd) (S : Set (ValuationSubring Dd)) (hS : S.Finite) :
    {s : ValuationSubring Dd | s ≠ ⊤ ∧ s ∉ S}.Infinite := by
  have := (places_infinite hF ψ).sdiff hS
  exact this.mono (fun s hs => ⟨hs.1, hs.2⟩)

end GoodPlacesInfinite
end G
end PadicSections
