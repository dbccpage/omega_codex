import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.MinimalPolynomial

namespace PadicSections
namespace G

open Polynomial

theorem residueHom_eval_eq_zero_of_eval_eq_zero {ka K Om : Type} [Field ka] [Field K] [Field Om] [Algebra ka K]
    [Algebra K Om] [Algebra ka Om] [IsScalarTower ka K Om] [IsAlgClosed Om]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (V : ValuationSubring K) (hV : ∀ c : ka, algebraMap ka K c ∈ V) (ψ : V →+* Om)
    (hψ : ∀ c : ka, ψ ⟨algebraMap ka K c, hV c⟩ = algebraMap ka Om c) {b : Om}
    (hb : IsIntegral ka b) (f : V[X])
    (hf : f.eval₂ ((algebraMap K Om).comp V.subtype) b = 0) : f.eval₂ ψ b = 0 := by
  classical
  let j : ka →+* V := (algebraMap ka K).codRestrict V.toSubring hV
  have hj : V.subtype.comp j = algebraMap ka K := by ext c; rfl
  set g := minpoly ka b
  have hg : g.Monic := minpoly.monic hb
  have hgV : (g.map j).Monic := hg.map j
  have hmin := minpoly_eq_map_of_algebraicallyClosedIn (K := K) hK hb
  have hfK : aeval b (f.map V.subtype) = 0 := by
    rw [aeval_def, eval₂_map]; exact hf
  have hdvd : g.map (algebraMap ka K) ∣ f.map V.subtype := by
    rw [← hmin]; exact minpoly.dvd K b hfK
  have hmod : f %ₘ g.map j = 0 := by
    have h1 : (f %ₘ g.map j).map V.subtype = 0 := by
      rw [map_modByMonic _ hgV, map_map, hj]
      exact (modByMonic_eq_zero_iff_dvd (hg.map _)).2 hdvd
    exact (Polynomial.map_eq_zero_iff (f := V.subtype) Subtype.val_injective).1 h1
  obtain ⟨h, rfl⟩ := (modByMonic_eq_zero_iff_dvd hgV).1 hmod
  rw [eval₂_mul, eval₂_map]
  have hc : ψ.comp j = algebraMap ka Om := by ext c; exact hψ c
  rw [hc, ← aeval_def, minpoly.aeval, zero_mul]

end G
end PadicSections
