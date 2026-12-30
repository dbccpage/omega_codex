import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Part19

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem b2_val_of (v1 : ValuationLemmaFirst) (v2 : ValuationLemmaSecond) (v3 : ResidueFieldAtPointEqAlgClosure) (v4 : ValuationLemmaFourth) (v5 : ValuationRingUnitDenominator) : ValuationStatement₂ := by
  classical
  refine ⟨v1, v2, fun j V b hG hb => ?_⟩
  have ht := tt_mem_of_valuation_sub_lt_one hG hb
  let κ : Qb →+* V := (algebraMap Qb RatFuncClosure₂).codRestrict V hG
  let ρ := IsLocalRing.residue V
  have bij : Function.Bijective (ρ.comp κ) := ⟨RingHom.injective _, fun y => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨c, hc⟩ := v3 V b hG hb x x.2
    exact ⟨c, ((residue_eq_iff_valuation_sub_lt_one₇ V x (κ c)).2 hc).symm⟩⟩
  let e := RingEquiv.ofBijective _ bij
  let l : V →+* ℂ := (j.comp e.symm.toRingHom).comp ρ
  have lk : ∀ c, l (κ c) = j c := fun c => congrArg j (e.symm_apply_apply c)
  have le : ∀ x y : V, l x = l y ↔ V.valuation (x - y : RatFuncClosure₂) < 1 := fun x y =>
    (RingHom.injective (j.comp e.symm.toRingHom)).eq_iff.trans (residue_eq_iff_valuation_sub_lt_one₇ V x y)
  let L : RatFuncClosure₂ → ℂ := fun w => if h : w ∈ V then l ⟨w, h⟩ else 0
  have hL : ∀ x : V, L x = l x := fun x => dif_pos x.2
  have m := v4 V hG ht
  have D : ∀ (a : GeometricGaloisGroup₂), ∀ w ∈ IntegralOverRatPolynomial, L (a.1 w) = L w ↔ V.valuation (a.1 w - w) < 1 := fun a w hw => by
    rw [hL ⟨_, m _ (fixedFieldValuationFact3_holds _ _ hw)⟩, hL ⟨_, m _ hw⟩, le]
  refine ⟨L, ⟨fun c => (hL (κ c)).trans (lk c), fun v hv w hw => ?_⟩,
    (hL ⟨_, ht⟩).trans (((le _ (κ b)).2 hb).trans (lk b)), Set.ext fun a =>
      ⟨fun h w hw => (D a w hw).2 (h w (m w hw)), fun h v hv => ?_⟩⟩
  · rw [hL ⟨_, m _ hv⟩, hL ⟨_, m _ hw⟩, ← map_add, ← map_mul, ← hL, ← hL]
    exact ⟨rfl, rfl⟩
  · obtain ⟨s, s1, s2, s3⟩ := v5 V hG ht v hv
    have h1 := (D a s s1).1 (h s s1)
    have h2 := (D a _ s3).1 (h _ s3)
    have h3 : V.valuation (a.1 s) = 1 := by
      rw [← s2]; exact Valuation.map_eq_of_sub_lt _ (s2 ▸ h1)
    have : a.1 s * (a.1 v - v) = (a.1 (s * v) - s * v) - (a.1 s - s) * v := by rw [map_mul]; ring
    rw [← one_mul (V.valuation _), ← h3, ← map_mul, this, h3]
    refine Valuation.map_sub_lt _ h2 ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' (V.valuation_le_one ⟨v, hv⟩)).trans_lt h1

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
