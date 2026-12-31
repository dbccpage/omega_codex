import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.LastRow.Recurrences
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction)
open GeneralLinearForms.Arcs (intAt muAt IsLocal pol Mv ft zl yl IsLocalZetaExpansion InClass ordAt s_haar)
open GeneralLinearForms.Arcs.LocalZetaIntegralTheory (uk isStep_localZetaCoeff hasSum_localZetaCoeff)
open RamanujanBound.Change (IsStep localAdditiveCharacter₂ SelfDual)
variable {r n : ℕ} {v : Pl ℚ}

theorem q2 (v : Pl ℚ) : (2 : ℝ) ≤ q v := Arcs.LocalZetaIntegralTheory.q_two v
theorem q1 (v : Pl ℚ) : (1 : ℝ) < q v := by linarith [q2 v]
theorem q0 (v : Pl ℚ) : (0 : ℝ) < q v := by linarith [q2 v]
theorem norm_det (x : AdicGeneralLinear v n) : ‖x.val.det‖ = q v ^ (-ordDet x) := Arcs.LocalZetaIntegralTheory.norm_det x
theorem ord_nonneg {x : AdicGeneralLinear v n} (h : IsIntegralAt₂ x) : 0 ≤ ordDet x := by
  have := Arcs.LocalHaarMeasure.norm_det_le _ h
  rw [norm_det, zpow_le_one_iff_right₀ (q1 v)] at this; omega
theorem small {m : ℕ} {x : v.adicCompletion ℚ} (h : ‖x‖ * q v ^ m ≤ 1) : ‖x‖ ≤ 1 :=
  (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (q1 v).le)).trans h
theorem add_le {c : ℝ} (hc : 0 ≤ c) {x y : v.adicCompletion ℚ} (hx : ‖x‖ * c ≤ 1) (hy : ‖y‖ * c ≤ 1) : ‖x + y‖ * c ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max x y) hc).trans ?_
  rw [max_mul_of_nonneg _ _ hc]; exact max_le hx hy

variable (v) in
def IsLastRowCongruent (m : ℕ) (x : Mv (r + 1) v) : Prop := (∀ i j, ‖x i j‖ ≤ 1) ∧ ∀ b, ‖(of x - 1) (Fin.last r) b‖ * q v ^ m ≤ 1
variable (v) in
def LastRowIndicator (m : ℕ) (x : Mv (r + 1) v) : ℂ := if IsLastRowCongruent v m x then 1 else 0

theorem rw_add {m : ℕ} {x d : Mv (r + 1) v} (hd : ∀ i j, ‖d i j‖ * q v ^ m ≤ 1) (h : IsLastRowCongruent v m x) : IsLastRowCongruent v m (x + d) := by
  refine ⟨fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.1 i j) (small (hd i j))), fun b => ?_⟩
  have := add_le (pow_pos (q0 v) m).le (h.2 b) (hd (Fin.last r) b)
  convert this using 3
  simp only [Matrix.sub_apply, of_apply, Pi.add_apply]; ring
theorem ps_add {m : ℕ} (x : Mv (r + 1) v) {d : Mv (r + 1) v} (hd : ∀ i j, ‖d i j‖ * q v ^ m ≤ 1) : LastRowIndicator v m (x + d) = LastRowIndicator v m x := by
  have : IsLastRowCongruent v m (x + d) ↔ IsLastRowCongruent v m x := ⟨fun h => by simpa using rw_add (d := -d) (by simpa using hd) h, rw_add hd⟩
  simp only [LastRowIndicator, this]
theorem ps_le (m : ℕ) (x : Mv (r + 1) v) : ‖LastRowIndicator v m x‖ ≤ (Metric.closedBall (0 : Mv (r + 1) v) 1).indicator 1 x := by
  unfold LastRowIndicator
  split_ifs with h
  · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 (h.1 i)))]
    simp
  · rw [norm_zero]; exact Set.indicator_nonneg (by simp) _
theorem step_ps (m : ℕ) : IsStep (LastRowIndicator (r := r) v m) := by
  have := pow_pos (q0 v) m
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx => ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds x (inv_pos.2 this)] with y hy
    rw [← ps_add x (d := y - x) fun i j => ?_, add_sub_cancel]
    rw [← le_div_iff₀ this, one_div]
    exact ((norm_le_pi_norm ((y - x) i) j).trans (norm_le_pi_norm _ i)).trans (mem_closedBall_iff_norm.1 hy)
  · have := ps_le m x
    rwa [Set.indicator_of_notMem hx, norm_le_zero_iff] at this

theorem rowKer_eq (m j : ℕ) : rowKer (r := r) v m j = uk (LastRowIndicator v m) j := by
  funext x
  unfold rowKer uk LastRowIndicator
  by_cases h : ordDet x = j
  · rw [if_pos (show ordAt x.1.det = j from h)]
    by_cases h' : IsLastRowCongruent v m (of.symm x.1)
    · rw [if_pos h', if_pos ⟨h'.1, h, h'.2⟩, one_mul, norm_det, h, ← Real.rpow_intCast, ← Real.rpow_mul (q0 v).le]
      congr 2; push_cast; ring
    · rw [if_neg h', if_neg fun c => h' ⟨c.1, c.2.2⟩, zero_mul]
  · rw [if_neg (show ¬ordAt x.1.det = j from h), if_neg fun c => h c.2.1]
theorem step_row (m : ℕ) (e : ℤ) : Step (uk (LastRowIndicator (r := r) v m) e) := ⟨(isStep_localZetaCoeff (step_ps m) e).1, (isStep_localZetaCoeff (step_ps m) e).2⟩
theorem uk_Ps_of_neg (m : ℕ) {e : ℤ} (he : e < 0) : uk (LastRowIndicator (r := r) v m) e = 0 := by
  funext x
  unfold uk LastRowIndicator
  split_ifs with h h'
  · have : 0 ≤ ordAt x.1.det := ord_nonneg h'.1
    omega
  · simp
  · rfl

theorem ord_eq {x : AdicGeneralLinear v n} {y : AdicGeneralLinear v r} (h : ‖x.val.det‖ = ‖y.val.det‖) : ordDet x = ordDet y := by
  rw [norm_det, norm_det] at h
  exact neg_injective (zpow_right_injective₀ (q0 v) (q1 v).ne' h)
theorem mem_K {x : AdicGeneralLinear v n} : x ∈ KO v n ↔ IsIntegralAt₂ x ∧ ‖x.val.det‖ = 1 := Arcs.LocalHaarMeasure.mem_K
theorem mem_maximalCompact_iff_ordDet {x : AdicGeneralLinear v n} : x ∈ KO v n ↔ IsIntegralAt₂ x ∧ ordDet x = 0 := by
  rw [mem_K, norm_det, zpow_eq_one_iff_right₀ (q0 v).le (q1 v).ne', neg_eq_zero]
theorem sum_int {ι : Type} [Fintype ι] {c : ℝ} (hc : 0 < c) {a b : ι → v.adicCompletion ℚ} (ha : ∀ i, ‖a i‖ * c ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) : ‖∑ i, a i * b i‖ * c ≤ 1 := by
  rw [← le_div_iff₀ hc]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb l)).trans ((le_div_iff₀ hc).2 (ha l))
theorem isIntegralAt_mul_of_integral {x y : AdicGeneralLinear v n} (hx : IsIntegralAt₂ x) (hy : IsIntegralAt₂ y) : IsIntegralAt₂ (x * y) := fun i j => by
  have := sum_int one_pos (a := x.val i) (b := fun l => y.val l j) (fun l => by simpa using hx i l) fun l => hy l j
  rwa [mul_one] at this

theorem tri (H : HilbertSpaceProperties n) {σ : Class n} (A : CuspidalClassProperties σ) : (∀ (c : ℂ) f f', σ.Has f → σ.Has f' → σ.Has (c • f + f') ∧ nrm (c • f + f') ≤ ‖c‖ * nrm f + nrm f') ∧
    σ.Has 0 ∧ nrm (0 : Fn n) = 0 := by
  obtain ⟨V, hV⟩ := A.sub
  obtain ⟨e, he⟩ := H.emb
  refine ⟨fun c f f' h h' => ⟨(hV _).1 (add_mem (V.smul_mem c ((hV _).2 h)) ((hV _).2 h')), ?_⟩, (hV _).1 (zero_mem _), by simp [nrm]⟩
  obtain ⟨a1, a2, -, a3⟩ := he c f f' h.toFa h'.toFa
  rw [(he 0 _ _ a1 a1).2.2.2, a2, a3, (he 0 _ _ h'.toFa h'.toFa).2.2.2, ← norm_smul]
  exact norm_add_le _ _

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row
