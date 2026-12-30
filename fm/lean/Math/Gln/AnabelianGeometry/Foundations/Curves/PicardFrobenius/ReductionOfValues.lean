import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.PoleBound
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section RVa
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem exists_place_reduction_map (hy : IsConstantFieldExtension₂ κ F K L) (hCR : ConstantReductionOfDivisors) {V : ValuationSubring K}
    (hV : IsRationalValuationSubring (k := κ) V) : ∃ r : HPlace K L → HPlace κ F, (∀ R P, IsCompositePlace V R P ↔ r R = P) ∧
      ∀ E : HDiv K L, IsDivisorReduction₂ V E (E.mapDomain r) := by
  obtain ⟨hk, hK, hF, hL, hCS, hc, -, -⟩ := hy
  have h1 := (hCR κ K F L hk hK hF hL hCS hc V hV.1 hV.2.1 hV.2.2).1
  let r : HPlace K L → HPlace κ F := fun R => (h1 R).exists.choose
  have hr : ∀ R P, IsCompositePlace V R P ↔ r R = P := fun R P =>
    ⟨fun h => (h1 R).unique (h1 R).exists.choose_spec h, fun h => h ▸ (h1 R).exists.choose_spec⟩
  exact ⟨r, hr, fun E => (divisor_reduction_iff_eq_mapDomain V r hr E _).2 rfl⟩

omit [Algebra κ K] in
theorem isCompositePlace_of_embedding {V : ValuationSubring K} (ι' : F →+* K) (R : HPlace K L) (hR : ∀ z, Val R (algebraMap F L z) (ι' z))
    (P : HPlace κ F) (hP : P.1 = V.comap ι') : IsCompositePlace V R P := by
  intro z
  rw [hP, ValuationSubring.mem_comap]
  constructor
  · intro h; exact ⟨ι' z, h, hR z⟩
  · rintro ⟨a, ha, h⟩
    rw [PadicSections.G.LtL_T0_A.val_uniq R (hR z) h]; exact ha

theorem val_of_isCompositePlace (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    {V : ValuationSubring K} {R : HPlace K L} {P : HPlace κ F} (hRP : IsCompositePlace V R P) {z : F} {a : K} {c : κ}
    (hz : Val R (algebraMap F L z) a) (ha : a ∈ V) (hcV : algebraMap κ K c ∈ V)
    (hac : V.valuation (a - algebraMap κ K c) < 1) : Val P z c := by
  set w := z - algebraMap κ F c
  have hw : Val R (algebraMap F L w) (a - algebraMap κ K c) := by
    have := PadicSections.G.LtL_T0_A.val_sub R hz (PadicSections.G.LtL_T0_A.val_const R (algebraMap κ K c))
    simpa [w, map_sub, hc] using this
  have hwP : w ∈ P.1 := (hRP w).2 ⟨_, V.sub_mem ha hcV, hw⟩
  show P.1.valuation w < 1
  by_cases hw0 : w = 0
  · rw [hw0, map_zero]; exact zero_lt_one
  by_contra hlt
  have hle : P.1.valuation w ≤ 1 := (P.1.valuation_le_one_iff w).2 hwP
  have heq : P.1.valuation w = 1 := le_antisymm hle (not_lt.1 hlt)
  have hinv : w⁻¹ ∈ P.1 := (P.1.valuation_le_one_iff _).1 (by rw [map_inv₀, heq, inv_one])
  obtain ⟨b, hb, hvb⟩ := (hRP w⁻¹).1 hinv
  have hm := PadicSections.G.LtL_T0_A.val_mul R hw hvb
  rw [← map_mul, mul_inv_cancel₀ hw0, map_one] at hm
  have h1 := PadicSections.G.LtL_T0_A.val_uniq R hm (by simpa using PadicSections.G.LtL_T0_A.val_const R (1 : K))
  have hb1 : V.valuation b ≤ 1 := (V.valuation_le_one_iff b).2 hb
  have : V.valuation ((a - algebraMap κ K c) * b) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hac hb1
  rw [h1, map_one] at this
  exact lt_irrefl _ this

end RVa
end PadicSections.G.LocalCurveModels
