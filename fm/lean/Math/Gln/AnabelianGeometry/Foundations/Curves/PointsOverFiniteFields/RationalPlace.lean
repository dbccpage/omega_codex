import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.FiniteSubfield

noncomputable section

namespace PadicSections
namespace G
namespace ResidueRationalPoint

theorem v_one {E : Type} [Field E] (P : ValuationSubring E) {a : E} (ha : a ≠ 0) :
    P.valuation a = 1 ↔ a ∈ P ∧ a⁻¹ ∈ P := by
  rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < P.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
  rw [inv_le_one₀ h0]
  constructor
  · intro h; rw [h]; exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2

theorem val_one_iff {F E : Type} [Field F] [Field E] (φ : F →+* E) {P : ValuationSubring F}
    {Q : ValuationSubring E} (h : Q.comap φ = P) {a : F} (ha : a ≠ 0) :
    P.valuation a = 1 ↔ Q.valuation (φ a) = 1 := by
  have ha' : φ a ≠ 0 := (map_ne_zero φ).2 ha
  rw [v_one P ha, v_one Q ha', ← map_inv₀, map_mem_iff_of_comap_eq φ h, map_mem_iff_of_comap_eq φ h]

theorem resid_eq {E : Type} [Field E] (P : ValuationSubring E) {a b : E} (ha : a ∈ P) (hb : b ∈ P)
    (h : P.valuation (a - b) < 1) : KummerReductionSourceData.resid P a = KummerReductionSourceData.resid P b := by
  unfold KummerReductionSourceData.resid
  rw [dif_pos ha, dif_pos hb, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have : ((⟨a, ha⟩ : P) - ⟨b, hb⟩ : P) = ⟨a - b, P.sub_mem ha hb⟩ := rfl
  rw [this, ValuationSubring.valuation_lt_one_iff]
  exact h

theorem resid_pow {E : Type} [Field E] (P : ValuationSubring E) {a : E} (ha : a ∈ P) (m : ℕ) :
    KummerReductionSourceData.resid P (a ^ m) = KummerReductionSourceData.resid P a ^ m := by
  unfold KummerReductionSourceData.resid
  have hm : a ^ m ∈ P := P.pow_mem ha m
  rw [dif_pos ha, dif_pos hm, ← map_pow]
  rfl

theorem rat_pt {k E : Type} [Field k] [Finite k] [Field E] [Algebra k E] (P : ValuationSubring E)
    (hP : P ∈ KummerReductionSourceData.PlacesOverSubfield (K := E) k) (hc : Nat.card (IsLocalRing.ResidueField P) = Nat.card k) :
    ∃ φ : IsLocalRing.ResidueField P →+* AlgebraicClosure k,
      (∀ a : k, φ (KummerReductionSourceData.resid P (algebraMap k E a)) = algebraMap k (AlgebraicClosure k) a) ∧
      (∀ (i : ℕ) (z : IsLocalRing.ResidueField P), φ z ^ (Nat.card k ^ i) = φ z) ∧
      ∀ ψ : IsLocalRing.ResidueField P →+* AlgebraicClosure k,
        (∀ a : k, ψ (KummerReductionSourceData.resid P (algebraMap k E a)) = algebraMap k (AlgebraicClosure k) a) → ψ = φ := by
  classical
  let ι0 : k →+* P := (algebraMap k E).codRestrict P.toSubring hP.2
  let ι : k →+* IsLocalRing.ResidueField P := (IsLocalRing.residue P).comp ι0
  have hι : ∀ a : k, KummerReductionSourceData.resid P (algebraMap k E a) = ι a := by
    intro a; unfold KummerReductionSourceData.resid; rw [dif_pos (hP.2 a)]; rfl
  have : Finite (IsLocalRing.ResidueField P) := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  have hbij : Function.Bijective ι := ι.injective.bijective_of_nat_card_le hc.le
  let e : k ≃+* IsLocalRing.ResidueField P := RingEquiv.ofBijective ι hbij
  refine ⟨(algebraMap k (AlgebraicClosure k)).comp e.symm.toRingHom, ?_, ?_, ?_⟩
  · intro a
    rw [hι]
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    congr 1
    exact e.symm_apply_apply a
  · intro i z
    simp only [RingHom.coe_comp, Function.comp_apply]
    letI : Fintype k := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  · intro ψ hψ
    ext z
    obtain ⟨a, rfl⟩ := hbij.2 z
    rw [← hι, hψ]
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    congr 1
    rw [hι]
    exact (e.symm_apply_apply a).symm

end ResidueRationalPoint
end G
end PadicSections
