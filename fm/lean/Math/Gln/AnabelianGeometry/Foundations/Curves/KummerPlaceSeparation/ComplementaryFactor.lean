import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.UnitEigenvalue
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.PolynomialRing
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.DiscreteDenominators
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.LinearFactors

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra F F'] [Algebra K F']
  [IsScalarTower K F F']

theorem valuation_const_eq_one_of_comap_eq_place (P : HPlace K F) {Q : ValuationSubring F'}
    (hQ : Q.comap (algebraMap F F') = P.1) {c : K} (hc : c ≠ 0) :
    Q.valuation (algebraMap K F' c) = 1 := by
  rw [IsScalarTower.algebraMap_apply K F F']
  exact valuation_algebraMap_eq_one_of_comap_eq hQ (place_valuation_algebraMap_const_eq_one P hc)

theorem kummerLinearFactor_factor (P : HPlace K F) {Q : ValuationSubring F'}
    (hQ : Q.comap (algebraMap F F') = P.1) {z : F'} {w c : K} (hwc : w ≠ c)
    (hz : Q.valuation (z - algebraMap K F' w) < 1) : Q.valuation (z - algebraMap K F' c) = 1 := by
  have e : z - algebraMap K F' c = (z - algebraMap K F' w) + algebraMap K F' (w - c) := by
    rw [map_sub]; ring
  have h1 : Q.valuation (algebraMap K F' (w - c)) = 1 := valuation_const_eq_one_of_comap_eq_place P hQ (sub_ne_zero.2 hwc)
  rw [e, Valuation.map_add_eq_of_lt_right _ (h1 ▸ hz), h1]

def OtherLinearFactorsProd (l : ℕ) (ζ w : K) : K[X] :=
  ∏ i ∈ Finset.range (l - 1), (X - C (ζ ^ (i + 1) * w))

theorem unramified_kummer_division_step (P : HPlace K F) {Q₁ Q₂ : ValuationSubring F'}
    (h₁ : Q₁.comap (algebraMap F F') = P.1) (h₂ : Q₂.comap (algebraMap F F') = P.1) {t : F}
    (ht0 : t ≠ 0) (htmax : ∀ a : F, P.1.valuation a < 1 → P.1.valuation a ≤ P.1.valuation t)
    {l : ℕ} (hl : 0 < l) {ζ w : K} (hζ : IsPrimitiveRoot ζ l) (hw : w ≠ 0) {u : F}
    (hu : P.1.valuation (u - algebraMap K F (w ^ l)) < 1) {z : F'} (hz : z ^ l = algebraMap F F' u)
    (hz1 : Q₁.valuation (z - algebraMap K F' w) < 1) (hz2 : Q₂.valuation (z - algebraMap K F' w) < 1)
    (hzQ1 : z ∈ Q₁) :
    ∀ r ∈ ValuationCoeffPolySubring P.1 z, Q₁.valuation r < 1 →
      ∃ s ∈ ValuationCoeffPolySubring P.1 z, Q₂.valuation s = 1 ∧
        ∃ r' ∈ ValuationCoeffPolySubring P.1 z, s * r = algebraMap F F' t * r' := by
  rintro r ⟨p, hp, rfl⟩ hr
  obtain ⟨q, e, hq, he, hpq⟩ := exists_div_X_sub_C_coeff_mem P.1 p hp (algebraMap K F w) (P.2.1 w)
  have hr_eq : aeval z p = algebraMap F F' e + (z - algebraMap K F' w) * aeval z q := by
    rw [hpq, map_add, map_mul, map_sub, aeval_C, aeval_C, aeval_X,
      ← IsScalarTower.algebraMap_apply]
  have hq1 : aeval z q ∈ Q₁ := valuationCoeffPolySubring_sub P.1 Q₁ h₁ hzQ1 ⟨q, hq, rfl⟩
  have he1 : Q₁.valuation (algebraMap F F' e) < 1 := by
    have ee : algebraMap F F' e = aeval z p - (z - algebraMap K F' w) * aeval z q := by
      rw [hr_eq]; ring
    rw [ee]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hr ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((Q₁.valuation_le_one_iff _).2 hq1)).trans_lt hz1
  have hvt : P.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hdiv : ∀ a : F, P.1.valuation a < 1 → a / t ∈ P.1 := by
    intro a ha
    rw [← P.1.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (htmax _ ha) zero_le
  have hb := hdiv e ((valuation_algebraMap_lt_one_iff₂ h₁ e).1 he1)
  have hb2 := hdiv _ hu
  set S := OtherLinearFactorsProd l ζ w with hS
  have hSc : ∀ i, (S.map (algebraMap K F)).coeff i ∈ P.1 := fun i => by
    rw [coeff_map]; exact P.2.1 _
  have hSz : aeval z (S.map (algebraMap K F)) =
      ∏ i ∈ Finset.range (l - 1), (z - algebraMap K F' (ζ ^ (i + 1) * w)) := by
    rw [aeval_map_algebraMap, hS]
    unfold OtherLinearFactorsProd
    rw [map_prod]
    simp only [map_sub, aeval_X, aeval_C]
  refine ⟨aeval z (S.map (algebraMap K F)), ⟨_, hSc, rfl⟩, ?_,
    aeval z (C (e / t) * S.map (algebraMap K F) + C ((u - algebraMap K F (w ^ l)) / t) * q),
    ⟨_, fun i => ?_, rfl⟩, ?_⟩
  · rw [hSz, map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    have hi' : i + 1 < l := by simp only [Finset.mem_range] at hi; omega
    have hne : w ≠ ζ ^ (i + 1) * w := by
      intro h
      have : ζ ^ (i + 1) = 1 := mul_right_cancel₀ hw (by rw [one_mul]; exact h.symm)
      exact hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i) hi' this
    exact kummerLinearFactor_factor P h₂ hne hz2
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    exact P.1.add_mem _ _ (P.1.mul_mem _ _ hb (hSc i)) (P.1.mul_mem _ _ hb2 (hq i))
  · have hprod := mul_prod_sub_primitiveRoot_pow_mul_eq (F' := F') hl hζ (w := w) z
    rw [hr_eq, hSz, map_add, map_mul, map_mul, aeval_C, aeval_C, hSz, map_div₀, map_div₀]
    have hzl : z ^ l - algebraMap K F' (w ^ l) = algebraMap F F' (u - algebraMap K F (w ^ l)) := by
      rw [hz, map_sub, ← IsScalarTower.algebraMap_apply]
    have ht'0 : algebraMap F F' t ≠ 0 := (map_ne_zero_iff _ (algebraMap F F').injective).2 ht0
    rw [← hzl, ← hprod]
    field_simp
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun x _ => by ring_nf

end G
end PadicSections
