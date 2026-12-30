import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnipotentQuotientIntegral₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def Tq (b0 ς : ℝ) (μ : LocalCocharacter n v) : ℝ := δHi μ * abA (tA μ) ^ (ς + (n : ℝ) / 2) *
  ∏ w, (δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|))
def nm (μ : LocalCocharacter n v) : ℝ := ∑ w, ∑ i, |(μ w i : ℝ)|
theorem cocharacterNorm_nonneg (μ : LocalCocharacter n v) : 0 ≤ nm μ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem majorant_eq_rpow_sum (b0 ς : ℝ) (μ : LocalCocharacter n v) : Tq b0 ς μ =
    residueCardAbove v ^ (∑ w, ∑ i : Fin n, (((n : ℝ) - i - 1 / 2 - ς) * μ w i + b0 * |(μ w i : ℝ)|)) := by
  have Q := residueCardAbove_pos₂ v
  simp only [Tq, δHi, δnh, absDet_torusElement, qv_placeOver_eq_qE, ← Real.rpow_intCast, ← Real.rpow_mul Q.le, ← Real.rpow_sum_of_pos Q,
    ← Real.rpow_add Q, Finset.prod_mul_distrib]
  congr 1
  push_cast
  simp only [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  ring
theorem q_half' (v : V E) {t : ℝ} (ht : 0 ≤ t) : residueCardAbove v ^ (-(3 / 2) * t) ≤ (1 / 2 : ℝ) ^ t := by
  have h2 := two_le_residueCardAbove v
  have h1 := one_lt_placeResidueCard v
  calc residueCardAbove v ^ (-(3 / 2) * t) ≤ residueCardAbove v ^ (-t) := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    _ = (residueCardAbove v)⁻¹ ^ t := by rw [Real.rpow_neg (residueCardAbove_pos₂ v).le, Real.inv_rpow (residueCardAbove_pos₂ v).le]
    _ ≤ _ := by rw [one_div]; gcongr
theorem Tq_le_rpow_of_nonneg {b0 ς : ℝ} (h : b0 + n + 1 < ς) {μ : LocalCocharacter n v} (h0 : ∀ w i, 0 ≤ μ w i) :
    Tq b0 ς μ ≤ residueCardAbove v ^ (-(3 / 2) * nm μ) := by
  rw [majorant_eq_rpow_sum]
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_placeResidueCard v).le ?_
  rw [nm, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : (0 : ℝ) ≤ μ w i := by exact_mod_cast h0 w i
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [abs_of_nonneg hm]
  nlinarith
theorem Tq_le_rpow_mul_half_pow {b0 ς : ℝ} (hb : 0 ≤ b0) (h : b0 + n + 1 < ς) (L : ℕ) {μ : LocalCocharacter n v}
    (h0 : ∀ w i, -(L : ℤ) ≤ μ w i) :
    Tq b0 ς μ ≤ residueCardAbove v ^ ((Fintype.card (Ov v) * n : ℝ) * (L * (|ς| + b0 + 2))) * (1 / 2 : ℝ) ^ nm μ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q_half' v (cocharacterNorm_nonneg μ)) (Real.rpow_nonneg (residueCardAbove_pos₂ v).le _))
  rw [majorant_eq_rpow_sum, ← Real.rpow_add (residueCardAbove_pos₂ v)]
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_placeResidueCard v).le ?_
  have : (Fintype.card (Ov v) * n : ℝ) * (L * (|ς| + b0 + 2)) = ∑ w : Ov v, ∑ i : Fin n, (L * (|ς| + b0 + 2) : ℝ) := by
    simp; ring
  rw [this, nm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast i.2.le
  have hL : -(L : ℝ) ≤ μ w i := by exact_mod_cast h0 w i
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hς := le_abs_self ς
  have hς0 := abs_nonneg ς
  rcases le_total 0 (μ w i : ℝ) with hm | hm
  · rw [abs_of_nonneg hm]
    nlinarith [mul_nonneg hL0 (add_nonneg (add_nonneg hς0 hb) (by norm_num : (0 : ℝ) ≤ 2))]
  · rw [abs_of_nonpos hm]
    have : (-(μ w i : ℝ)) * (ς + i + 2 - n + b0) ≤ L * (|ς| + b0 + 2) := by
      have e1 : ς + i + 2 - n + b0 ≤ |ς| + b0 + 2 := by linarith
      have e2 : 0 ≤ |ς| + b0 + 2 := by positivity
      calc _ ≤ (-(μ w i : ℝ)) * (|ς| + b0 + 2) := by gcongr; linarith
        _ ≤ _ := by gcongr; linarith
    nlinarith
theorem tsum_halfPowMulPoly_ne_top (D : ℕ) : ∑' μ : LocalCocharacter n v, ENNReal.ofReal (halfPowMulPoly D (nm μ)) ≠ ⊤ := by
  classical
  let e : (Ov v × Fin n) ≃ Fin (Fintype.card (Ov v × Fin n)) := Fintype.equivFin _
  let f : LocalCocharacter n v ≃ (Fin (Fintype.card (Ov v × Fin n)) → ℤ) :=
    (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl _))
  have hf : ∀ y, nm (f.symm y) = ∑ j, |(y j : ℝ)| := fun y => by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  rw [← Equiv.tsum_eq f.symm]
  simp only [hf]
  exact tsum_halfPowMulPoly_ne_top₂ D _
theorem card_placesOver_le_two (v : V E) : Fintype.card (Ov v) ≤ 2 := by
  classical
  have h : Function.Injective (fun w : Ov v => (if w = chosenPlaceAbove₂ v then 0 else 1 : Fin 2)) := by
    intro a b hab
    dsimp only at hab
    split_ifs at hab with h1 h2 h2
    · exact h1.trans h2.symm
    · simp at hab
    · simp at hab
    · have ha := (placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) a).resolve_left h1
      have hb := (placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) b).resolve_left h2
      exact ha.trans hb.symm
  simpa using Fintype.card_le_of_injective _ h
open Classical in
def box (m : ℕ) : Finset (LocalCocharacter n v) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) m
theorem card_box (m : ℕ) : (box m : Finset (LocalCocharacter n v)).card ≤ (m + 1) ^ (2 * n) := by
  classical
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : ((m : ℤ) + 1 - 0).toNat = m + 1 := by omega
  rw [this, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith [card_placesOver_le_two v])
theorem cst_summable (n : ℕ) : Summable fun m : ℕ => ((m : ℝ) + 2) ^ (n * n + n) * (1 / 2 : ℝ) ^ m := by
  have := ((summable_nat_add_iff 2).2 (summable_pow_mul_geometric_of_norm_lt_one (n * n + n)
    (r := (1 / 2 : ℝ)) (by norm_num))).mul_left 4
  refine this.congr fun k => ?_
  push_cast; ring
theorem sph_sum (b : LocalCocharacter n v → ℝ≥0∞) (hb0 : b 0 ≤ 1) (hb : ∀ μ, μ ≠ 0 → b μ ≠ 0 → (∀ w i, 0 ≤ μ w i) ∧
    b μ ≤ ENNReal.ofReal ((1 + nm μ) ^ (n * (n - 1)) * residueCardAbove v ^ (-(3 / 2) * nm μ))) :
    ∑' μ, b μ ≤ ENNReal.ofReal (1 + Cst n * residueCardAbove v ^ (-3 / 2 : ℝ)) := by
  classical
  set q := residueCardAbove v
  have Q : 0 < q := residueCardAbove_pos₂ v
  set h : ℕ → ℝ := fun m => ((m : ℝ) + 2) ^ (n * (n - 1)) * q ^ (-(3 / 2) * ((m : ℝ) + 1)) with hh
  have h0 : ∀ m, 0 ≤ h m := fun m => by positivity
  have key : ∀ μ : LocalCocharacter n v, b μ ≤ (if μ = 0 then 1 else 0) +
      ∑' m : ℕ, if μ ∈ box (m + 1) then ENNReal.ofReal (h m) else 0 := by
    intro μ
    by_cases e : μ = 0
    · subst e; simpa using hb0.trans le_self_add
    by_cases e' : b μ = 0
    · simp [e']
    obtain ⟨p, hl⟩ := hb μ e e'
    rw [if_neg e, zero_add]
    have hs0 : 0 ≤ ∑ w, ∑ i, μ w i := Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => p w i
    obtain ⟨M, hMz⟩ : ∃ M : ℕ, (M : ℤ) = ∑ w, ∑ i, μ w i := ⟨_, Int.toNat_of_nonneg hs0⟩
    have hle : ∀ w i, μ w i ≤ M := fun w i => by
      rw [hMz]
      exact (Finset.single_le_sum (f := fun i => μ w i) (fun i _ => p w i) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun w => ∑ i, μ w i) (fun w _ => Finset.sum_nonneg fun i _ => p w i)
          (Finset.mem_univ w))
    have hM1 : 1 ≤ M := by
      by_contra hc
      have hM0 : M = 0 := by omega
      refine e (funext fun w => funext fun i => ?_)
      have h1 := hle w i
      rw [hM0] at h1
      exact le_antisymm (by simpa using h1) (p w i)
    have hnm : nm μ = M := by
      have : (M : ℝ) = ∑ w, ∑ i, (μ w i : ℝ) := by exact_mod_cast hMz
      rw [this, nm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => abs_of_nonneg ?_
      exact_mod_cast p w i
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    refine le_trans ?_ (ENNReal.le_tsum m)
    rw [if_pos]
    · refine hl.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hnm, hh]; push_cast
      congr 2; ring
    · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun w i => ⟨p w i, hle w i⟩
  refine (ENNReal.tsum_le_tsum key).trans ?_
  rw [ENNReal.tsum_add, tsum_ite_eq, ENNReal.tsum_comm]
  have hq32 : 0 ≤ q ^ (-3 / 2 : ℝ) := by positivity
  have hS := cst_summable n
  have hC : 0 ≤ Cst n := tsum_nonneg fun m => by positivity
  rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hC hq32), ENNReal.ofReal_one]
  gcongr
  have e1 : ENNReal.ofReal (Cst n * q ^ (-3 / 2 : ℝ)) =
      ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 2) ^ (n * n + n) * (1 / 2 : ℝ) ^ m * q ^ (-3 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hS.mul_right _), tsum_mul_right]
    simp only [Cst, one_div]
  rw [e1]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [tsum_eq_sum (s := box (m + 1)) (fun μ hμ => if_neg hμ), Finset.sum_congr rfl fun μ hμ => if_pos hμ,
    Finset.sum_const, nsmul_eq_mul]
  have hc : ((box (m + 1) : Finset (LocalCocharacter n v)).card : ℝ≥0∞) ≤ ENNReal.ofReal (((m : ℝ) + 2) ^ (2 * n)) := by
    rw [show ((m : ℝ) + 2) ^ (2 * n) = (((m + 2) ^ (2 * n) : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    exact_mod_cast card_box (v := v) (n := n) (m + 1)
  refine (mul_le_mul_left hc _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : n * n + n = 2 * n + n * (n - 1) := by
    cases n with
    | zero => rfl
    | succ k => simp; ring
  have e3 : q ^ (-(3 / 2) * ((m : ℝ) + 1)) = q ^ (-3 / 2 : ℝ) * q ^ (-(3 / 2) * (m : ℝ)) := by
    rw [← Real.rpow_add Q]; congr 1; ring
  have e4 : q ^ (-(3 / 2) * (m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
    have := q_half' v (t := m) (Nat.cast_nonneg _)
    rwa [Real.rpow_natCast] at this
  rw [hh]
  simp only
  rw [e3, e2, pow_add]
  calc _ ≤ ((m : ℝ) + 2) ^ (2 * n) * (((m : ℝ) + 2) ^ (n * (n - 1)) * (q ^ (-3 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) := by gcongr
    _ = _ := by ring
end UnitaryLift.UnipotentQuotientIntegral₂
