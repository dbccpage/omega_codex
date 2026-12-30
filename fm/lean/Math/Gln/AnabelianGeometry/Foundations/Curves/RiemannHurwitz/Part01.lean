import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.DerivativeIntegral
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.DivisorPullback

namespace PadicSections.G.Mv.ValuationMapLocal

open PadicSections.B PadicSections.O PadicSections.V

variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E]

theorem val_map_le [Algebra.IsAlgebraic F E] (W : HPlace k E) {τ h : F}
    (hτ : IsUnif (PlaceBelow₂.bl (F := F) W) τ) {n : ℤ}
    (hh : (PlaceBelow₂.bl (F := F) W).1.valuation h ≤ (PlaceBelow₂.bl (F := F) W).1.valuation τ ^ n) :
    W.1.valuation (algebraMap F E h) ≤ W.1.valuation (algebraMap F E τ) ^ n := by
  set V := PlaceBelow₂.bl (F := F) W
  have hv0 := Voc_unif_ne_zero V hτ
  have hτ0 : τ ≠ 0 := fun h0 => hv0 (by rw [h0, map_zero])
  have hq : h * τ ^ (-n) ∈ V.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_zpow₀]
    calc V.1.valuation h * V.1.valuation τ ^ (-n) ≤ V.1.valuation τ ^ n * V.1.valuation τ ^ (-n) :=
          by gcongr
      _ = 1 := by rw [← zpow_add₀ hv0, add_neg_cancel, zpow_zero]
  have hq' : algebraMap F E (h * τ ^ (-n)) ∈ W.1 := hq
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_zpow₀, map_mul, map_zpow₀] at hq'
  have hw0 : W.1.valuation (algebraMap F E τ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hτ0
  have hc0 : W.1.valuation (algebraMap F E τ) ^ n ≠ 0 := zpow_ne_zero _ hw0
  rw [zpow_neg] at hq'
  have := (mul_inv_le_iff₀ (zero_lt_iff.2 hc0)).1 hq'
  rwa [one_mul] at this


theorem loc [Algebra.IsAlgebraic F E] (hF : IsFunField k F) (hE : IsFunField k E)
    (S : HPlace k F → Finset (HPlace k E)) (e : HPlace k F → HPlace k E → ℕ)
    (hS : ∀ V W, W ∈ S V ↔ PlaceLiesOver₅ W V)
    (hram : ∀ W : HPlace k E, LiesOverWithRamificationIndex W (PlaceBelow₂.bl (F := F) W) (e (PlaceBelow₂.bl W) W))
    (ω : KaehlerDifferential k F) (K : HDiv k F) (hK : FormIn (-K) ω) :
    FormIn (-(DivisorPullbackDegree.pb S e K)) (KaehlerDifferential.map k k F E ω) := by
  intro W s hs
  set V := PlaceBelow₂.bl (F := F) W with hVdef
  obtain ⟨-, hU, -⟩ := CBaseT_base k F hF
  obtain ⟨τ, hτ⟩ := hU V
  obtain ⟨h, hω, hh⟩ := hK V τ hτ
  simp only [Finsupp.neg_apply, neg_neg] at hh
  have hT := (hram W).2 τ s hτ hs
  obtain ⟨u, hu, hu1⟩ := DerivativeIntegral.deriv_integral_of_integral k E hE W s hs (algebraMap F E τ)
    (by rw [hT]; exact pow_le_one₀ zero_le hs.1.le)
  refine ⟨algebraMap F E h * u, ?_, ?_⟩
  · rw [hω, LinearMap.map_smul, KaehlerDifferential.map_D]
    change h • KaehlerDifferential.D k E (algebraMap F E τ) = _
    have hu' : KaehlerDifferential.D k E (algebraMap F E τ) = u • KaehlerDifferential.D k E s := hu
    show _ = (algebraMap F E h * u) • KaehlerDifferential.D k E s
    rw [hu', ← IsScalarTower.algebraMap_smul E h, smul_smul]
  · have hpb := DivisorPullbackDegree.divisorPullback_apply₂ S e hS K W
    rw [Finsupp.neg_apply, neg_neg, hpb, map_mul]
    have key := val_map_le W hτ hh
    rw [hT, ← zpow_natCast, ← zpow_mul] at key
    calc W.1.valuation (algebraMap F E h) * W.1.valuation u
        ≤ W.1.valuation s ^ (((e V W : ℕ) : ℤ) * K V) * 1 := by gcongr
      _ = _ := by rw [mul_one]

end PadicSections.G.Mv.ValuationMapLocal
