import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UnipotentRadical
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.DefiniteGroupStatements
open scoped NumberField Matrix TensorProduct
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix UnitarySimilitudeShimura.B1
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem exists_conj_dominant_corner (m : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)) (hm : IsBlockDiagonal₂ m)
    (hs : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (m i j) < Valued.v (m 0 0)) (κ : GLw w (n + 1)) (hκ : Par κ)
    (hm0 : m 0 0 ≠ 0) : ∃ h : GLw w (n + 1), Par h ∧ IsBlockDiagonal₂ ((h⁻¹).val * (m * κ.val) * h.val) ∧
      ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (((h⁻¹).val * (m * κ.val) * h.val) i j) <
        Valued.v (((h⁻¹).val * (m * κ.val) * h.val) 0 0) := by
  set T := m 0 0 with hT
  have hvT : Valued.v T ≠ 0 := (_root_.map_ne_zero _).2 hm0
  have hlow : ∀ i, i ≠ 0 → ∀ j, Valued.v ((m * κ.val) i j) < Valued.v T := fun i hi j => by
    rw [mul_apply]
    refine Valuation.map_sum_lt _ hvT fun c _ => ?_
    by_cases hc : c = 0
    · subst hc; rw [hm.1 i hi, zero_mul, map_zero]; exact zero_lt_iff.2 hvT
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hκ.1 c j)) (hs i c hi hc)
  set G : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w) := T⁻¹ • (m * κ.val) with hG
  have hMG : m * κ.val = T • G := by rw [hG, smul_smul, mul_inv_cancel₀ hm0, one_smul]
  have hG0 : ∀ j, G 0 j = κ.val 0 j := fun j => by
    rw [hG, Matrix.smul_apply, row_mul _ _ hm.2, smul_eq_mul, ← hT, inv_mul_cancel_left₀ hm0]
  have hGr : ∀ i, i ≠ 0 → ∀ j, Valued.v (G i j) < 1 := fun i hi j => by
    rw [hG, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    calc (Valued.v T)⁻¹ * Valued.v ((m * κ.val) i j) < (Valued.v T)⁻¹ * Valued.v T :=
          mul_lt_mul_of_pos_left (hlow i hi j) (zero_lt_iff.2 (inv_ne_zero hvT))
      _ = 1 := inv_mul_cancel₀ hvT
  have hGI : IsIntegralLocalMatrix₂ G := fun i j => by
    by_cases hi : i = 0
    · subst hi; rw [hG0]; exact hκ.1 0 j
    · exact (hGr i hi j).le
  have hG00 : Valued.v (G 0 0) = 1 := by rw [hG0]; exact par_00 hκ
  obtain ⟨l, hl, hdet⟩ := ex_eig G hGI hG00 hGr
  obtain ⟨x, hx0, hx, he⟩ := ex_vec G hGr l hl hdet
  have hDcol := fromSplitPrimes_apply_col_zero hx0 he
  set D := G1 G x with hD
  have hD00 : D 0 0 = l := by rw [hDcol, one_apply_eq, mul_one]
  have hDc : ∀ i, i ≠ 0 → D i 0 = 0 := fun i hi => by rw [hDcol, one_apply_ne hi, mul_zero]
  have hDr := valued_fromSplitPrimes_lt_one hGI hGr hx
  have hDI := intM_fromSplitPrimes hGI hx
  obtain ⟨z, hz0, hzi, hz⟩ := ex_z D hDI (by rw [hD00]; exact hl) hDr
  obtain ⟨p1, p2, p3⟩ := P_props hDc hz0 hz
  refine ⟨lowerUnipotentUnit x hx0 * uG z hz0, ⟨?_, ?_, fun i hi => ?_⟩, ?_⟩
  · rw [Units.val_mul, lG_val_eq_Lo, firstRowUnipotentUnit_val]
    exact isIntegralLocalMatrix_mul (Lo_int x fun c => (hx c).le) (intM_Un_of_valuation_le_one z hzi)
  · rw [_root_.mul_inv_rev, Units.val_mul, firstRowUnipotentUnit_inv_val, lG_inv_val_eq_Lo_neg]
    exact isIntegralLocalMatrix_mul (intM_Un_of_valuation_le_one _ fun c => by rw [Pi.neg_apply, Valuation.map_neg]; exact hzi c)
      (Lo_int _ fun c => by rw [Pi.neg_apply, Valuation.map_neg]; exact (hx c).le)
  · rw [Units.val_mul, lG_val_eq_Lo, firstRowUnipotentUnit_val, mul_firstRowUnipotent_apply, hz0, mul_zero, add_zero, Lo_apply, if_pos rfl,
      one_apply_ne hi, zero_add]
    exact hx i
  · have hX : ((lowerUnipotentUnit x hx0 * uG z hz0)⁻¹).val * (m * κ.val) * (lowerUnipotentUnit x hx0 * uG z hz0).val =
        T • (FirstRowUnipotentMatrix (-z) * D * FirstRowUnipotentMatrix z) := by
      rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, firstRowUnipotentUnit_inv_val, lG_inv_val_eq_Lo_neg, lG_val_eq_Lo, firstRowUnipotentUnit_val, hMG, hD, G1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hX]
    refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, fun i j hi hj => ?_⟩
    · rw [Matrix.smul_apply, p1.1 i hi, smul_zero]
    · rw [Matrix.smul_apply, p1.2 j hj, smul_zero]
    · rw [Matrix.smul_apply, Matrix.smul_apply, p2, p3 i hi, hD00, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hl, mul_one]
      calc Valued.v T * Valued.v (D i j) < Valued.v T * 1 :=
            mul_lt_mul_of_pos_left (hDr i hi j) (zero_lt_iff.2 hvT)
        _ = _ := mul_one _
end

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}

theorem clause_eleven (J : Inc (C := C) ψ) (hG : GoodAt E₀ K ψ) {a b m : UnitarySimilitudeGroupType B C} (ha : a ∈ LineStabiliser K ψ) (hb : b ∈ LineStabiliser K ψ)
    (hm : m ∈ MM (C := C) ψ) (hsl : Slope ψ m) :
    ∃ c ∈ LineStabiliser K ψ, ∃ m' ∈ MM (C := C) ψ, Slope ψ m' ∧ a * m * b = c * m' * c⁻¹ := by
  have hB := (J.mem_levi_aux).1 hm
  obtain ⟨h, hp, hX1, hX2⟩ := exists_conj_dominant_corner (cw ψ m) hB hsl.2 (cwG ψ (b * a)) (par_cwG_of_mem_KP J hG (mul_mem hb ha))
    (isBlockUpperTriangular_of_mul_eq_one hB.1 (splitComponent_inv_mul ψ m)).2
  have hι : J.ι h ∈ LineStabiliser K ψ := Subgroup.subset_closure ⟨J.ι_K hG ⟨hp.1, hp.2.1⟩, fun i hi => by
    rw [J.splitComponent_inclusion]; exact hp.2.2 i hi⟩
  have hcw : cw ψ ((J.ι h)⁻¹ * (m * (b * a)) * J.ι h) = (h⁻¹).val * (cw ψ m * (cwG ψ (b * a)).val) * h.val := by
    rw [splitComponent_mul, splitComponent_mul, splitComponent_mul, ← map_inv, J.splitComponent_inclusion, J.splitComponent_inclusion, val_splitComponentGL, splitComponent_mul]
  refine ⟨a * J.ι h, mul_mem ha hι, (J.ι h)⁻¹ * (m * (b * a)) * J.ι h, ?_, ⟨?_, ?_⟩, by group⟩
  · rw [J.mem_levi_aux, hcw]; exact hX1
  · show IsBlockUpperTriangular₅ _
    rw [hcw]; exact hX1.1
  · rw [hcw]; exact hX2
end glob
end UnitarySimilitudeShimura.ParahoricSlopeMatrices

namespace UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
open UnitarySimilitudeShimura.ParahoricSlopeMatrices in
theorem loc (hS : StSoft) : Loc := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S K w ψ hH hKo hKc hs hG
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hH.one; omega⟩
  obtain ⟨-, -, hsp, hcz, -⟩ := hS k E₀ B (n + 1) C S hH
  have hw : conjPlace k w ≠ w := AdelicSimilitudeGroup.split_ne hs
  obtain ⟨a, hinc, -, hct, hcomm⟩ := hsp w ψ hw
  let J : Inc (C := C) ψ := ⟨a, hinc, hcomm, hw⟩
  have hCz : ∀ q : ℚ, q ≠ 0 → ∃ c : UnitarySimilitudeGroupType B C, IsOppositeCentral E₀ w q c := fun q hq => by
    obtain ⟨-, c, hc, -⟩ := hcz w q hs hq
    exact ⟨c, hc⟩
  have hb := hH.base
  refine ⟨fun m => J.mem_levi_aux, isOpen_KP₂ hKo hct, isCompact_KP hKo hKc hct, actsTriviallyOnIgusa_one₃,
    fun a b ha hb => ⟨actsTriviallyOnIgusa_mul₂ ha hb, actsTriviallyOnIgusa_inv₂ ha⟩, fun n m hn hm => actsTriviallyOnIgusa_conj₃ J hs hn hm,
    fun b hbK hP => cl6 J hs hG hbK hP,
    fun n hn hnM => ⟨mem_of_actsTriviallyOnIgusa_of_mem_MM J hG hb hs hKo hCz hn hnM, fun m hm => commute_of_actsTriviallyOnIgusa₂ J hb hs hn hnM hm⟩,
    fun δ n hδ hsl hn => cl8 J hs hδ hsl hn, fun x hx => cl9 J hG hb hs hKo hCz hx,
    fun δ m n hδ hsl hm hn hnM e => clause_ten J hb hs hδ hsl hm hn hnM e,
    fun a ha b hb m hm hsl => clause_eleven J hG ha hb hm hsl,
    fun c hc m m' hm hm' hsl hsl' e => levi_of_mem_lineStabiliser J hG hc hm hm' hsl hsl' e⟩
end UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
