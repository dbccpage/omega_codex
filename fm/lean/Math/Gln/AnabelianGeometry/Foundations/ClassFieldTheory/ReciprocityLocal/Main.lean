import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.LocalProduct

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem tameCharacterFrobeniusValue_holds : TameCharacterFrobeniusValue := by
  intro p hp ka K _ _ _ _ _ hK et n hn0 hpn hn ph hph y hy0 hyn hyg u hu x hyx g hgL hFr T hT c hc
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  set q := Nat.card ka with hqdef
  set d := x.deg with hddef
  obtain ⟨w0, hb0, hF0⟩ := hFr
  have hw0t : w0 ≠ ⊤ := by
    intro h; apply x.2.2; rw [← hb0]; exact below_eq_top_of_eq_top w0 h
  have h0 := PlaceBelowFiniteField.card_ne_zero_of_frob w0 _ hF0
  rw [hb0] at h0
  have hQ := card_residueField_eq_card_pow_deg₂ x h0
  have hq : 1 < q := Finite.one_lt_card
  have hd1 : 1 ≤ d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    have : Finite (IsLocalRing.ResidueField x.1) := Nat.finite_of_card_ne_zero h0
    have h2 := Finite.one_lt_card (α := IsLocalRing.ResidueField x.1)
    rw [hQ, ← hddef, hd0, pow_zero] at h2
    exact lt_irrefl _ h2
  have hy1 := hyx w0 hw0t hb0
  have hyw : y ∈ w0 := (w0.valuation_le_one_iff _).1 hy1.le
  have hQ' : Nat.card (IsLocalRing.ResidueField (below w0)) = q ^ d := by
    have h0' := PlaceBelowFiniteField.card_ne_zero_of_frob w0 _ hF0
    rw [hb0] at h0' ⊢
    exact card_residueField_eq_card_pow_deg₂ x h0'
  have hfr := hF0.2 y hyw
  rw [hQ'] at hfr
  have hUL := frobeniusTwistedProduct_mem_constantExtension ph u.2 q d
  have hspec := pow_apply_eq_frobeniusCocycleProduct_mul ph hu d
  set U := frobeniusCocycleProduct ph (u : Cl K) q d with hUdef
  have hgU : g U = U := hgL U hUL
  have hFy : (g * ph ^ d) y = U * (et g : Cl K) ^ (q ^ d) * y ^ (q ^ d) := by
    rw [AlgEquiv.mul_apply, hspec, map_mul, hgU, map_pow, hyg g hgL, mul_pow]; ring
  rw [hFy] at hfr
  have hr1 : w0.valuation (U * (et g : Cl K) ^ (q ^ d) - 1) < 1 := by
    have e : U * (et g : Cl K) ^ (q ^ d) * y ^ (q ^ d) - y ^ (q ^ d) =
        (U * (et g : Cl K) ^ (q ^ d) - 1) * y ^ (q ^ d) := by ring
    rw [e, map_mul, map_pow, hy1, one_pow, mul_one] at hfr
    exact hfr
  obtain ⟨Pl, hPl, hPlT, hprod⟩ :=
    frobeniusOrbitPlaces_prod hp hK ph hph x w0 hw0t hb0 hQ T hT (fun P => (c P : Cl K))
  set ci : ℕ → Cl K := fun i => (c (Pl i) : Cl K) with hcidef
  have hcikb : ∀ i, ci i ∈ ClosureConstantField (K := K) p := fun i => (c (Pl i)).2
  have hcong : ∀ i, w0.valuation ((ph ^ i) (u : Cl K) - ci i ^ (q ^ i)) < 1 := by
    intro i
    have h1 := (valuation_algebraMap_lt_one_iff_of_comap_eq₃ (hPl i) (u - algebraMap _ _ (c (Pl i)))).2 (hc _ (hPlT i))
    rw [algebraMap_constantExtensionSubfield_apply, Subfield.coe_sub, coe_algebraMap_closureConstantField₂] at h1
    unfold frobeniusTranslateValuation at h1
    have h2 := (valuation_comap_galois_lt_one_iff (ph ^ i) w0 _).1 h1
    rw [map_sub, frobenius_pow_apply_constant ph hph i _ (mem_constants_of_mem_closureConstantField hp (hcikb i))] at h2
    exact h2
  have hcint : ∀ i, w0.valuation (ci i ^ (q ^ i)) ≤ 1 := fun i => by
    by_cases h : ci i = 0
    · rw [h, zero_pow (by positivity), map_zero]; exact zero_le
    · rw [map_pow, valuation_eq_one_of_mem_closureConstantField₂ hp w0 (hcikb i) h, one_pow]
  have huint : ∀ i, w0.valuation ((ph ^ i) (u : Cl K)) ≤ 1 := fun i =>
    valuation_le_one_of_valuation_sub_lt_one₂ (hcint i) (hcong i)
  have hUc : w0.valuation (U - ∏ i ∈ Finset.range d, ci i ^ (q ^ (d - 1))) < 1 := by
    rw [hUdef, frobeniusTwistedProduct_eq_prod]
    have e : ∏ i ∈ Finset.range d, ci i ^ (q ^ (d - 1)) =
        ∏ i ∈ Finset.range d, (ci i ^ (q ^ i)) ^ (q ^ (d - 1 - i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [← pow_mul, ← pow_add]
      congr 2
      omega
    rw [e]
    refine valuation_prod_sub_prod_lt_one₃ _ _ _ (fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (huint i))
      (fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (hcint i))
      (fun i _ => valuation_pow_sub_pow_lt_one₁₁ (huint i) (hcint i) (hcong i) _)
  set N := ∏ i ∈ Finset.range d, ci i with hNdef
  have hNkb : N ∈ ClosureConstantField (K := K) p := Subfield.prod_mem _ fun i _ => hcikb i
  have hroot : (et g : Cl K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one]
  have hetkb : (et g : Cl K) ∈ ClosureConstantField (K := K) p :=
    Subfield.subset_closure (frobeniusQuotientMemConstantExt_root hp hn0 hpn hroot)
  have hE1 : w0.valuation ((et g : Cl K) ^ (q ^ d)) = 1 := by
    rw [map_pow, valuation_eq_one_of_mem_closureConstantField₂ hp w0 hetkb (Units.ne_zero _), one_pow]
  have hN' : ∏ i ∈ Finset.range d, ci i ^ (q ^ (d - 1)) = N ^ (q ^ (d - 1)) := Finset.prod_pow _ _ _
  rw [hN'] at hUc
  have hE : w0.valuation (N ^ (q ^ (d - 1)) * (et g : Cl K) ^ (q ^ d) - 1) < 1 := by
    have e : N ^ (q ^ (d - 1)) * (et g : Cl K) ^ (q ^ d) - 1 =
        (U * (et g : Cl K) ^ (q ^ d) - 1) - (U - N ^ (q ^ (d - 1))) * (et g : Cl K) ^ (q ^ d) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hr1 ?_)
    rw [map_mul, hE1, mul_one]; exact hUc
  have heq1 := closureConstant_eq_of_congr_valuation hp w0
    (Subfield.mul_mem _ (Subfield.pow_mem _ hNkb _) (Subfield.pow_mem _ hetkb _))
    (Subfield.one_mem _) hE
  have hpow1 : (N * (et g : Cl K) ^ q) ^ (q ^ (d - 1)) = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hd1]; exact heq1
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hqk : q ^ (d - 1) = p ^ ((k : ℕ) * (d - 1)) := by
    rw [hqdef, Nat.card_eq_fintype_card, hk, ← pow_mul]
  rw [hqk] at hpow1
  have hfin := eq_one_of_pow_char_pow_eq_one_for_frobenius hp _ hpow1
  rw [hprod, mul_comm]
  exact hfin

end FunctionFieldLFunctionRoots
end G
end PadicSections
