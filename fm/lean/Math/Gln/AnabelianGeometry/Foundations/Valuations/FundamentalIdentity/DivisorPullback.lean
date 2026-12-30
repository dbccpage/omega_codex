import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.RamificationIndex

noncomputable section

namespace PadicSections
namespace G
namespace PlacesOverAndOff

open B V IntegralClosureFractions IntegralClosureCenter PlaceRestriction₂ RamificationValuationTransfer

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

omit [IsScalarTower k F E] in
theorem over_P (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hunifE : ∀ W : HPlace k E, ∃ t : E, IsUnif W t)
    {u : F} {D : HDiv k F} {m : ℕ} {P : HPlace k F} (hD : IsDivOf k F u D) (hm : D P = -(m : ℤ))
    {DE : HDiv k E} (hDE : IsDivOf k E (algebraMap F E u) DE)
    (W : HPlace k E) (e : ℕ) (he : LiesOverWithRamificationIndex W P e) : DE W = -((m * e : ℕ) : ℤ) := by
  obtain ⟨t, ht⟩ := hunifF P
  obtain ⟨t', ht'⟩ := hunifE W
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero P ht (by simp [h0])
  have hb : (t ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ht0)
  have hab : P.1.valuation u = P.1.valuation (t ^ m)⁻¹ := by
    rw [hD P t ht, hm, map_inv₀, map_pow, zpow_neg, zpow_natCast]
  have h1 := val_transfer he.1 hb hab
  rw [hDE W t' ht', map_inv₀, map_pow, map_inv₀, map_pow, he.2 t t' ht ht', ← pow_mul,
    ← zpow_natCast, ← zpow_neg] at h1
  have := exp_inj ht' h1
  rw [this, mul_comm]

theorem off_P [Algebra.IsAlgebraic F E] (hunifF : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hunifE : ∀ W : HPlace k E, ∃ t : E, IsUnif W t)
    {u : F} {D : HDiv k F} {P : HPlace k F} (hD : IsDivOf k F u D)
    (hoff : ∀ V, V ≠ P → 0 ≤ D V)
    {DE : HDiv k E} (hDE : IsDivOf k E (algebraMap F E u) DE)
    (W : HPlace k E) (hW : ¬ PlaceLiesOver₅ W P) : 0 ≤ DE W := by
  set Q : HPlace k F := res W
  have hQ : Q ≠ P := by
    rintro hQP
    exact hW (by rw [← hQP]; exact res_over W)
  obtain ⟨tQ, htQ⟩ := hunifF Q
  obtain ⟨t', ht'⟩ := hunifE W
  have h1 : Q.1.valuation u ≤ 1 := by
    rw [hD Q tQ htQ]; exact le_one_of_nonneg htQ (hoff Q hQ)
  have h2 := (cmp_le Q.1 W.1 (res_over W) u).2 h1
  rw [hDE W t' ht'] at h2
  exact exp_nonneg ht' h2

end PlacesOverAndOff
end G
end PadicSections
