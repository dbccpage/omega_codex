import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.ComapPlace

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem normResidueCongruence_holds : NormResidueCongruence := by
  intro p hp ka K _ _ _ _ _ hK H hO hI ka' _ hK' x y hxy a ha jumpPattern_of_ne f hf
  have : FiniteDimensional K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) := OpenSubgroupFixedField₄.finiteDimensional_fixedField_of_isOpen₃ H hO
  have : Algebra.IsSeparable K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) := OpenSubgroupFixedField₄.isSeparable_fixedField_subgroup H
  obtain ⟨w0, hw0⟩ := exists_valuationSubring_comap_eq₇ (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)) y.1
  have hb : HE.below w0 = x.1 := by
    rw [← hxy, ← hw0, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]; rfl
  have hu0 : w0 ≠ ⊤ := by
    intro h; apply x.2.2; rw [← hb, h]; ext z; simp [HE.below]
  have hx := FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hp hK x
  let _ : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hkn : Nat.card ka = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hk]
  have hxd : 0 < x.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK x
  have hcx : Nat.card (IsLocalRing.ResidueField x.1) = p ^ ((k : ℕ) * x.deg) := by
    rw [hx, hkn, ← pow_mul]
  have hcu : Nat.card (IsLocalRing.ResidueField (HE.below w0)) = p ^ ((k : ℕ) * x.deg) := by
    rw [ResidueCardinalityDegree.card_res_congr hb, hcx]
  set d := (k : ℕ) * x.deg with hddef
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero k.ne_zero hxd.ne')
  have hd : HE.DegIs p w0 d := hcu
  have : Finite (IsLocalRing.ResidueField (HE.below w0)) :=
    Nat.finite_of_card_ne_zero (by rw [hcu]; exact (pow_pos hp.pos _).ne')
  obtain ⟨F, hFs, hFv⟩ := exists_frobenius_algClosure_pow_card w0 1
  have hF : HE.Fr p F w0 d :=
    ⟨hd1, hFs, fun c hc => by have := hFv c hc; rwa [pow_one, hcu] at this⟩
  have : H.FiniteIndex := finiteIndex_of_isOpen_algEquiv H hO
  have : Finite (HE.GK K ⧸ H.normalCore) := Subgroup.finite_quotient_of_finiteIndex
  have hex : ∃ m, 1 ≤ m ∧ F ^ m ∈ H := by
    refine ⟨orderOf (QuotientGroup.mk F : HE.GK K ⧸ H.normalCore), orderOf_pos _, ?_⟩
    apply H.normalCore_le
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
  have hm := Nat.find_spec hex
  have hmin : ∀ f', 1 ≤ f' → f' < Nat.find hex → F ^ f' ∉ H :=
    fun f' h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  have hdeg := DegreeCardinality.uqadeg_holds p ka K hK H hO w0 hu0 (fun g hg => hI w0 hu0 g hg) d (Nat.find hex) F
    hd hF hm.1 hm.2 hmin
  rw [ResidueCardinalityDegree.card_res_congr hw0, hf, hcx, ← pow_mul] at hdeg
  have hmf : Nat.find hex = f := by
    have := Nat.pow_right_injective hp.two_le hdeg
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  rw [hmf] at hm hmin
  have key := NormResidueCongruence₂.prod_cong H hO w0 d F hF f hm.1 hm.2 hmin a
    (PlaceComapValuation.val_one_comap _ w0 a (by rw [hw0]; exact ha))
    (fun σ hσ => by
      let y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) :=
        ⟨w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K), fun c => PlaceComapValuation.comap_place _ w0 c, fun h => by
          apply x.2.2
          rw [← hb]
          ext z
          simp only [ValuationSubring.mem_top, iff_true]
          have : algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) z ∈ w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) := by
            rw [h]; exact ValuationSubring.mem_top _
          change σ (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) z) ∈ w0 at this
          rwa [AlgHom.commutes] at this⟩
      have hov : placeLiesOver₃ x y' := by
        show (w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K)).comap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) = x.1
        rw [← hb, ValuationSubring.comap_comap]
        congr 1
        ext z; simp
      have hne : y' ≠ y := by
        intro h; apply hσ
        rw [hw0]; exact congrArg Subtype.val h
      have := jumpPattern_of_ne y' hov hne
      have e := comap_valuation_lt_one_iff_map (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) w0 (a - 1)
      rw [e] at this
      simpa using this)
    (fun σ hσ => ValuationRingGaloisAction.emb_pow hp hK H hO hI w0 hu0 d F hd hF σ hσ)
  rw [← hw0, comap_valuation_lt_one_iff_map, map_sub, map_pow, ← IsScalarTower.algebraMap_apply,
    Algebra.norm_eq_prod_embeddings, hcx]
  convert key using 3
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
