import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.ValuationUnits
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ Ω : Type} [Field k] [Field F] [Field K₁] [Field Ω] [Algebra k F] [Algebra k K₁]

theorem valuation_conjugate_eq_zpow_of_pullback (hK : IsFunField k K₁) (z : F →ₐ[k] K₁) {D : HDiv k F} {D' : HDiv k K₁}
    (hpull : IsDivisorPullback z D D') {g : K₁} (hg : g ≠ 0) (hgD : IsDivOf k K₁ g D') (σ : K₁ →+* Ω)
    (W : ValuationSubring Ω) (V : HPlace k F) (hW : W.comap (σ.comp z.toRingHom) = V.1)
    {t : F} (ht : IsUnif V t) :
    W.valuation (σ g) = W.valuation (σ (z t)) ^ D V := by
  have hc : ∀ c : k, algebraMap k K₁ c ∈ W.comap σ := by
    intro c
    have h1 : algebraMap k F c ∈ W.comap (σ.comp z.toRingHom) := by rw [hW]; exact V.2.1 c
    rw [ValuationSubring.mem_comap] at h1 ⊢
    simpa using h1
  have hne : W.comap σ ≠ ⊤ := by
    intro h
    apply V.2.2
    rw [← hW, ← ValuationSubring.comap_comap, h]
    exact eq_top_iff.2 fun x _ => ValuationSubring.mem_comap.2 (ValuationSubring.mem_top _)
  let Q : HPlace k K₁ := ⟨W.comap σ, hc, hne⟩
  obtain ⟨T, hT⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK Q
  have hVB : VBelow z Q V := by
    unfold VBelow VBs
    rw [← hW, ← ValuationSubring.comap_comap]
  have e1 := (hpull Q T hT).1 V t hVB ht
  have e2 := hgD Q T hT
  have ht0 : t ≠ 0 := by
    intro h0; apply Voc_unif_ne_zero V ht; rw [h0, map_zero]
  have hzt : z t ≠ 0 := (map_ne_zero z).2 ht0
  have u : Q.1.valuation (g / (z t) ^ D V) = 1 :=
    valuation_div_eq_one_of_eq _ (zpow_ne_zero _ hzt) (by rw [e2, ← e1, map_zpow₀])
  have u2 := valuation_map_eq_one_of_comap₅ σ W (div_ne_zero hg (zpow_ne_zero _ hzt)) u
  rw [map_div₀, map_zpow₀] at u2
  rw [valuation_eq_of_valuation_div_eq_one W (zpow_ne_zero _ ((map_ne_zero σ).2 hzt)) u2, map_zpow₀]

end G
end PadicSections
