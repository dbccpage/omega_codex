import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.IntegralCoefficients

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open NumberField

theorem mem_valuationSubring_of_isIntegral_int (u : ValuationSubring (HE.Cl ℚ)) {y : HE.Cl ℚ} (hy : IsIntegral ℤ y) :
    y ∈ u := by
  have h2 : IsIntegral u y := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  rw [← hz]
  exact z.2

theorem valuation_le_one_of_isIntegral_int (u : ValuationSubring (HE.Cl ℚ)) {y : HE.Cl ℚ} (hy : IsIntegral ℤ y) :
    u.valuation y ≤ 1 :=
  (u.valuation_le_one_iff y).mpr (mem_valuationSubring_of_isIntegral_int u hy)

theorem isIntegral_coe_ringOfIntegers_Fx (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (x : 𝓞 (Fx W)) :
    IsIntegral ℤ (((x : Fx W) : HE.Cl ℚ)) := by
  have hx : IsIntegral ℤ (x : Fx W) := x.2
  exact hx.map (IsScalarTower.toAlgHom ℤ (Fx W) (HE.Cl ℚ))

def ValuationLtOneIdeal (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ)) :
    Ideal (𝓞 (Fx W)) where
  carrier := {x | u.valuation (((x : Fx W) : HE.Cl ℚ)) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    push_cast
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    push_cast
    rw [Valuation.map_mul]
    calc u.valuation ((c : Fx W) : HE.Cl ℚ) * u.valuation ((x : Fx W) : HE.Cl ℚ)
        ≤ 1 * u.valuation ((x : Fx W) : HE.Cl ℚ) :=
          mul_le_mul_of_nonneg_right (valuation_le_one_of_isIntegral_int u (isIntegral_coe_ringOfIntegers_Fx W c)) zero_le
      _ < 1 := by rw [one_mul]; exact hx

theorem pu_eq_valuationLtOneIdeal (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ)) :
    pu W u = ValuationLtOneIdeal W u := by
  unfold pu
  exact Ideal.span_eq (ValuationLtOneIdeal W u)

theorem mem_pu_iff_valuation_lt_one (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (x : 𝓞 (Fx W)) : x ∈ pu W u ↔ u.valuation (((x : Fx W) : HE.Cl ℚ)) < 1 := by
  rw [pu_eq_valuationLtOneIdeal]; rfl

theorem exists_natCast_valuation_lt_one (u : ValuationSubring (HE.Cl ℚ)) (hu : u ≠ ⊤) :
    ∃ n : ℕ, n ≠ 0 ∧ u.valuation ((n : HE.Cl ℚ)) < 1 := by
  by_contra h
  push Not at h
  apply hu
  refine eq_top_iff.mpr fun y _ => ?_
  have hA : Algebra.IsAlgebraic ℚ (HE.Cl ℚ) := by unfold HE.Cl; convert @AlgebraicClosure.isAlgebraic ℚ _ <;> rfl
  have halg : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ (HE.Cl ℚ)).mpr (hA.isAlgebraic y)
  obtain ⟨m, hm, hint⟩ := halg.exists_integral_multiple
  have hv1 : u.valuation ((m : HE.Cl ℚ)) = 1 := by
    have hn : (m.natAbs : ℕ) ≠ 0 := Int.natAbs_ne_zero.mpr hm
    have hge := h m.natAbs hn
    have hle : u.valuation ((m.natAbs : ℕ) : HE.Cl ℚ) ≤ 1 :=
      valuation_le_one_of_isIntegral_int u (by simpa using (isIntegral_algebraMap (R := ℤ) (A := HE.Cl ℚ) (x := ((m.natAbs : ℕ) : ℤ))))
    have heq : u.valuation ((m.natAbs : ℕ) : HE.Cl ℚ) = 1 := le_antisymm hle hge
    rcases Int.natAbs_eq m with h' | h'
    · rw [h']; push_cast; simpa using heq
    · rw [h']; push_cast; rw [Valuation.map_neg]; simpa using heq
  have hmy : u.valuation ((m : HE.Cl ℚ) * y) ≤ 1 := by
    have := valuation_le_one_of_isIntegral_int u hint
    rwa [zsmul_eq_mul] at this
  rw [Valuation.map_mul, hv1, one_mul] at hmy
  exact (u.valuation_le_one_iff y).mp hmy

theorem pu_ne_bot (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (hu : u ≠ ⊤) : pu W u ≠ ⊥ := by
  obtain ⟨n, hn, hv⟩ := exists_natCast_valuation_lt_one u hu
  intro hb
  have hmem : ((n : 𝓞 (Fx W))) ∈ pu W u := by
    rw [mem_pu_iff_valuation_lt_one]; simpa using hv
  rw [hb, Ideal.mem_bot] at hmem
  exact hn (by exact_mod_cast hmem)

theorem pu_isPrime (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ)) :
    (pu W u).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_pu_iff_valuation_lt_one]; simp
  · intro a b hab
    rw [mem_pu_iff_valuation_lt_one, mem_pu_iff_valuation_lt_one]
    rw [mem_pu_iff_valuation_lt_one] at hab
    push_cast at hab
    rw [Valuation.map_mul] at hab
    by_contra hc
    push Not at hc
    have ha := le_antisymm (valuation_le_one_of_isIntegral_int u (isIntegral_coe_ringOfIntegers_Fx W a)) hc.1
    have hb := le_antisymm (valuation_le_one_of_isIntegral_int u (isIntegral_coe_ringOfIntegers_Fx W b)) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem pu_isMaximal (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ))
    (hu : u ≠ ⊤) : (pu W u).IsMaximal :=
  (pu_isPrime W u).isMaximal (pu_ne_bot W u hu)

end RealQuadraticModularity
end G
end PadicSections
