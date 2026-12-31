import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.CoordinateDifferenceUnit
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.ChordIdentity
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.TopologicalNakayama
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem chordPointShift_holds (hL3 : L3) : ChordPointShift := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W
  haveI := S.C.um.1
  haveI := W.C.um.1
  have hρ0 := heightTwoPeriodRing_radius_nonneg P
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  set c := W.C.c with hc
  set X := W.ψ T.x with hX
  set Y := W.ψ T.y with hY
  set x0 := (T.p 0).1 with hx0
  set y0 := (T.p 0).2 with hy0
  set xc := ChordSumX T with hxc
  set yc := ChordSumY T with hyc
  set la := S.C.c E.la.1 with hla
  have hx0n : ‖x0‖ ≤ 1 := (T.on 0).1.1
  have hxc0 : ‖xc - x0‖ ≤ ρ := norm_chordSumX_sub_le_radius T
  have hxcn : ‖xc‖ ≤ 1 := by
    have : xc = x0 + (xc - x0) := by ring
    rw [this]; exact ultrametric_norm_add_le_of_le₁₁ hx0n (hxc0.trans hρ1.le)
  have hs0 : ∀ j, T.e j = 0 → ∃ v, (x0 - S.C.c (S'.C.co T.x j 0)) * v = 1 ∧ ‖v‖ ≤ 1 := by
    intro j hj
    obtain ⟨v, -, hv, hvn⟩ := (T.on 0).2.2.2.2 j hj
    exact ⟨v, hv, hvn⟩
  have hsc : ∀ j, T.e j = 0 → ∃ v, (xc - S.C.c (S'.C.co T.x j 0)) * v = 1 ∧ ‖v‖ ≤ 1 := by
    intro j hj
    obtain ⟨v, hv, hvn⟩ := hs0 j hj
    have ht : ‖(xc - x0) * v‖ < 1 := lt_of_le_of_lt (by rw [mul_comm]; exact norm_mul_le_of_le_one_of_le₄ hvn hxc0) hρ1
    obtain ⟨w, hw, hwn⟩ := exists_inv_one_add_norm_le_one (isCompleteUltrametricRing_of_ce S.C.toCe) _ ht
    refine ⟨v * w, ?_, norm_mul_le_of_le_one_of_le₄ hvn hwn⟩
    linear_combination w * hv + hw
  obtain ⟨I0, hI0, -⟩ := exists_inv_psi_x_sub_const T W x0 hx0n hs0
  obtain ⟨Ic, hIc, -⟩ := exists_inv_psi_x_sub_const T W xc hxcn hsc
  obtain ⟨v, hv, hvn⟩ := exists_inverse_add_yc_norm_le_one T
  have hg0 : T.g W 0 = (Y + c y0) * I0 := by
    show (W.ψ T.y + W.C.c (T.p 0).2) * Ring.inverse (W.ψ T.x - W.C.c (T.p 0).1) = _
    rw [ringInverse_eq_of_mul_eq_one₃ hI0]
  have hgc : ChordSumFunction T W = (Y + c yc) * Ic := by
    show (W.ψ T.y + W.C.c (ChordSumY T)) * Ring.inverse (W.ψ T.x - W.C.c (ChordSumX T)) = _
    rw [ringInverse_eq_of_mul_eq_one₃ hIc]
  have hmu : ChordShiftCoeff T = -(x0 - xc) * v := by
    show -((T.p 0).1 - ChordSumX T) * Ring.inverse ((T.p 0).2 + ChordSumY T) = _
    rw [ringInverse_eq_of_mul_eq_one₃ hv]
  have H1 : Y ^ 2 = X * (X - 1) * (X - c la) := by
    have h := congrArg W.ψ T.sh.1.2.2.2.2.1
    simp only [map_pow, map_mul, map_sub, map_one, psi_const_eq_const_const] at h
    exact h
  have H2 : c y0 ^ 2 = c x0 * (c x0 - 1) * (c x0 - c la) := by
    have h := congrArg c (T.on 0).2.2.1
    simp only [map_pow, map_mul, map_sub, map_one] at h
    exact h
  have H3 : c yc ^ 2 = c xc * (c xc - 1) * (c xc - c la) := by
    have h := congrArg c (chordSum_on_curve T)
    simp only [map_pow, map_mul, map_sub, map_one] at h
    exact h
  have Hv : (c y0 + c yc) * c v = 1 := by rw [← map_add, ← map_mul, hv, map_one]
  have Hmu : c (ChordShiftCoeff T) = -(c x0 - c xc) * c v := by rw [hmu]; simp [map_mul, map_neg, map_sub]
  have Hid := chord_shift_mul_function_eq X Y (c x0) (c y0) (c xc) (c yc) (c la) (c v) (c (ChordShiftCoeff T)) Ic I0 H1 H2 H3 Hv Hmu hIc hI0
  set c1 : W.K := c (ChordShiftCoeff T) * (X + c (T.m ^ 2 - (T.p 1).1 - (T.p 2).1 + x0)) with hc1
  have hug : ChordShiftUnit T W * T.g W 0 = ChordSumFunction T W + c1 := by
    have e : c xc + c x0 - 1 - c la = c (T.m ^ 2 - (T.p 1).1 - (T.p 2).1 + x0) := by
      rw [hxc]; unfold ChordSumX; simp only [map_add, map_sub, map_pow, map_one]; ring
    show (1 + W.C.c (ChordShiftCoeff T) * ChordSumFunction T W) * T.g W 0 = _
    rw [hg0, hgc, hc1, ← e]
    exact Hid
  have hmuA : c (ChordShiftCoeff T) ∈ W.C.A := doubleSeries_const_mem_A W hL3 _
  have hmun : ‖c (ChordShiftCoeff T)‖ ≤ ρ := (norm_laurent_const_le W.C.toLr _).trans (norm_chordShiftCoeff_le_radius T)
  have hZn : ‖X + c (T.m ^ 2 - (T.p 1).1 - (T.p 2).1 + x0)‖ ≤ 1 := by
    refine ultrametric_norm_add_le_of_le₁₁ ((norm_psi_le₂ W _).trans T.sh.1.2.2.1) ((norm_laurent_const_le W.C.toLr _).trans ?_)
    have hm := norm_chord_slope_le_one T
    refine ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ ?_ (T.on 1).1.1) (T.on 2).1.1) hx0n
    rw [pow_two]; exact norm_mul_le_of_le_one_of_le₄ hm hm
  have hc1A : c1 ∈ W.C.A := mul_mem hmuA (add_mem (psi_mem_A_of_mem W hL3 T.sh.1.1) (doubleSeries_const_mem_A W hL3 _))
  have hc1n : ‖c1‖ ≤ ρ := by rw [hc1, mul_comm]; exact norm_mul_le_of_le_one_of_le₄ hZn hmun
  let e : Fin 2 → W.K := ![1, ChordSumFunction T W]
  let M : Matrix (Fin 2) (Fin 2) W.K := !![0, c (ChordShiftCoeff T); c1, 0]
  have hM : ∀ i j, M i j ∈ W.C.A ∧ ‖M i j‖ < 1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨zero_mem _, by simp [M]⟩
    · exact ⟨hmuA, lt_of_le_of_lt hmun hρ1⟩
    · exact ⟨hc1A, lt_of_le_of_lt hc1n hρ1⟩
    · exact ⟨zero_mem _, by simp [M]⟩
  have hN := span_one_add_matrix_eq_span W.C.toCe e M hM
  have hf : (fun i => e i + ∑ j, M i j * e j) = ![ChordShiftUnit T W, ChordShiftUnit T W * T.g W 0] := by
    funext i
    fin_cases i
    · simp only [e, M, Fin.sum_univ_two]
      simp
      rfl
    · simp only [e, M, Fin.sum_univ_two]
      simp
      rw [hug]
  rw [hf] at hN
  simp only [e, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at hN
  exact hN

end PadicSections.G.LocalCurveModels
