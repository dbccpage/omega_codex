import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace RamificationValuationTransfer

open B V IntegralClosureFractions IntegralClosureCenter PlaceRestriction₂

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

omit [IsScalarTower k F E] in
theorem val_transfer {P : HPlace k F} {W : HPlace k E} (h : PlaceLiesOver₅ W P) {a b : F}
    (hb : b ≠ 0) (hab : P.1.valuation a = P.1.valuation b) :
    W.1.valuation (algebraMap F E a) = W.1.valuation (algebraMap F E b) := by
  have hb' : P.1.valuation b ≠ 0 := by simpa using hb
  have h1 : P.1.valuation (a / b) = 1 := by rw [map_div₀, hab, div_self hb']
  have h2 := (cmp_eq P.1 W.1 h (a / b)).2 h1
  have hbE : W.1.valuation (algebraMap F E b) ≠ 0 := by simpa using hb
  rw [map_div₀, map_div₀, div_eq_one_iff_eq hbE] at h2
  exact h2

omit [IsScalarTower k F E] in
theorem ram (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hunifE : ∀ W : HPlace k E, ∃ t : E, IsUnif W t)
    (hdivE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (W : HPlace k E) (P : HPlace k F) (h : PlaceLiesOver₅ W P) :
    ∃ e : ℕ, 0 < e ∧ LiesOverWithRamificationIndex W P e := by
  obtain ⟨t, ht⟩ := hunifF P
  obtain ⟨t', ht'⟩ := hunifE W
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero P ht (by simp [h0])
  have htE : algebraMap F E t ≠ 0 := (map_ne_zero _).2 ht0
  obtain ⟨DE, hDE⟩ := hdivE _ htE
  have hv := hDE W t' ht'
  have hlt : W.1.valuation (algebraMap F E t) < 1 := (cmp_lt P.1 W.1 h t).2 ht.1
  have hn : 0 < DE W := exp_pos ht' (hv ▸ hlt)
  refine ⟨(DE W).toNat, by omega, h, fun t1 t1' ht1 ht1' => ?_⟩
  rw [val_transfer h ht0 (unif_eq ht1 ht), hv, ← unif_eq ht' ht1', ← zpow_natCast,
    Int.toNat_of_nonneg hn.le]

end RamificationValuationTransfer
end G
end PadicSections
