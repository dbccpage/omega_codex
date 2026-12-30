import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.QuadraticFactor

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem map_coe_units_prod_zpow {R F ι : Type} [CommRing R] [Field F] (φ : R →* F) (A : Finset ι)
    (w : ι → Rˣ) (n : ι → ℤ) :
    φ ((∏ i ∈ A, w i ^ n i : Rˣ) : R) = ∏ i ∈ A, (φ (w i : R)) ^ n i := by
  have e : φ ((∏ i ∈ A, w i ^ n i : Rˣ) : R) = ((Units.map φ (∏ i ∈ A, w i ^ n i) : Fˣ) : F) :=
    (Units.coe_map φ _).symm
  rw [e, map_prod, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map]

theorem to_sign {Ω : Type} [Field Ω] (s : Sp Ω) (n : ℤ) :
    s.SpecializesTo₂ ((-1 : Ω) ^ n) ((-1 : Ω) ^ n) := by
  have hm : s.SpecializesTo₂ (-1 : Ω) (-1) := ⟨s.w.neg_mem _ s.w.one_mem, by
    have : (⟨-1, s.w.neg_mem _ s.w.one_mem⟩ : s.w) = -1 := rfl
    rw [this, map_neg, map_one]⟩
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow]; exact specializesTo_one s
  · rw [h.neg_one_zpow]; exact hm

theorem placeValue_zpow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F} (hf : f ∈ V.1)
    (h0 : C.vl V f ≠ 0) (n : ℤ) : f ^ n ∈ V.1 ∧ C.vl V (f ^ n) = (C.vl V f) ^ n := by
  have hpow : ∀ (g : C.F), g ∈ V.1 → ∀ m : ℕ, g ^ m ∈ V.1 ∧ C.vl V (g ^ m) = (C.vl V g) ^ m := by
    intro g hg m
    induction m with
    | zero => simp [C.placeValue_one_eq_one hF hΩ V, V.1.one_mem]
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact ⟨V.1.mul_mem _ _ ih.1 hg, by rw [C.placeValue_mul₃ hF hΩ V ih.1 hg, ih.2]⟩
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hpow f hf m
  · have hu := C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ V hf h0
    have := hpow f⁻¹ hu.1 m
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
    rw [hu.2] at this
    exact this

theorem placeValue_prod_zpow {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) (A : Finset ι) (f : ι → C.F)
    (n : ι → ℤ) (hf : ∀ i ∈ A, f i ∈ V.1 ∧ C.vl V (f i) ≠ 0) :
    (∏ i ∈ A, f i ^ n i) ∈ V.1 ∧ C.vl V (∏ i ∈ A, f i ^ n i) = ∏ i ∈ A, (C.vl V (f i)) ^ n i := by
  induction A using Finset.induction_on with
  | empty => simp [C.placeValue_one_eq_one hF hΩ V, V.1.one_mem]
  | insert i A hi ih =>
    have hi' := hf i (Finset.mem_insert_self i A)
    have ih' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hz := placeValue_zpow C hF hΩ V hi'.1 hi'.2 (n i)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨V.1.mul_mem _ _ hz.1 ih'.1, by rw [C.placeValue_mul₃ hF hΩ V hz.1 ih'.1, hz.2, ih'.2]⟩

theorem mapDomain_apply_eq_add_sum_fibre {α : Type} (rp : α → α) (Z : α →₀ ℤ) (x : α) :
    Finsupp.mapDomain rp Z (rp x) = Z x + ∑ W ∈ (Z.support.filter (fun W => rp W = rp x)).erase x, Z W := by
  rw [mapDomain_apply_eq_sum_filter]
  by_cases hx : x ∈ Z.support.filter (fun W => rp W = rp x)
  · rw [Finset.add_sum_erase _ _ hx]
  · rw [Finset.erase_eq_of_notMem hx]
    have : Z x = 0 := by
      rw [Finset.mem_filter] at hx
      exact Finsupp.notMem_support_iff.1 (fun h => hx ⟨h, rfl⟩)
    rw [this, zero_add]

theorem ite_prod {α Ω : Type} [Field Ω] (Z : α →₀ ℤ) (P : α → Prop) (g : α → Ω) :
    ∏ W ∈ Z.support, (if P W then g W else 1) ^ Z W = ∏ W ∈ Z.support.filter P, g W ^ Z W := by
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro W _
  split_ifs <;> simp

end PadicSections.G.ThetaVarieties
