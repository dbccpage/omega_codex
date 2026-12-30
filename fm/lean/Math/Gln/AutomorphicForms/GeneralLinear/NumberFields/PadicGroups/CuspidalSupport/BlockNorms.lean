import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.LaurentSeriesUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.CompactWhittakerSpace

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)
open GeneralLinearForms.Pairs (extendByZero_val)
open GeneralLinearForms.Main.Top

namespace StandardInductionStep
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {m m₁ m₂ : ℕ} (L : Place v) (r : ℝ) (c : GLv v m → ℂ)

def ord (x : Mx m (kv v)) : ℤ := -WithZero.log (Valued.v (of x).det)
def base (x : Mx m (kv v)) : ℂ := if ‖x‖ ≤ r then L.ψ (-(of x).trace) * ex0 c x * (‖(of x).det‖ ^ (-((m : ℝ) + 1) / 2) : ℝ) else 0
def term (e : ℤ) (x : Mx m (kv v)) : ℂ := if ord x = e then base L r c x else 0
def shellInt (e : ℤ) : ℂ := ∫ x, term L r c e x ∂muM L.μ m m

omit [AdeleTopologyProperties K] in
theorem cases (x : Mx m (kv v)) : (¬IsUnit (of x)) ∨ ∃ g : GLv v m, x = of.symm g.val := (em' _).imp_right fun h => ⟨h.unit, rfl⟩
omit [AdeleTopologyProperties K] in
theorem extendByZero_eq_zero_of_not_isUnit {x : Mx m (kv v)} (h : ¬IsUnit (of x)) : ex0 c x = 0 := dite_eq_right h
theorem ord_iff {x : Mx m (kv v)} (h : (of x).det ≠ 0) (e : ℤ) : (ord x = e ↔ Valued.v (of x).det = WithZero.exp (-e)) ∧ (ord x = e ↔ ‖(of x).det‖ = q v ^ (-e)) := by
  have : ord x = e ↔ Valued.v (of x).det = WithZero.exp (-e) := ⟨fun a => by rw [← a, ord, neg_neg, WithZero.exp_log (by simpa)], fun a => by simp [ord, a]⟩
  exact ⟨this, this.trans (((adelic_analysis_basis_statement K).nrm v _).2.1 e)⟩
theorem shell_eq (e : ℤ) : ∫ x in {x : Mx m (kv v) | ‖x‖ ≤ r}, ex0 (fun h : GLv v m => if degree h = e then L.ψ (-h.val.trace) * c h * absDet h (-((m : ℝ) + 1) / 2) else 0) x ∂muM L.μ m m =
    shellInt L r c e := by
  rw [shellInt, ← integral_indicator (isClosed_le continuous_norm continuous_const).measurableSet]
  congr 1 with x
  obtain h | ⟨g, rfl⟩ := cases x
  · simp [term, base, extendByZero_eq_zero_of_not_isUnit _ h, Set.indicator]
  · simp only [term, base, extendByZero_val, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> first | rfl | contradiction
theorem integrable {c : GLv v m → ℂ} (hc : Continuous c) (e : ℤ) : Integrable (term L r c e) (muM L.μ m m) := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L m m
  let S := {x : Mx m (kv v) | ‖x‖ ≤ r} ∩ {x | ‖(of x).det‖ = q v ^ (-e)}
  have cS : IsCompact S := (isCompact_ball r).inter_right (isClosed_eq WeightedShifting.continuous_det.norm continuous_const)
  have d (x : S) : (of x.1).det ≠ 0 := norm_pos_iff.1 (x.2.2 ▸ zpow_pos (one_pos.trans Pairs.one_lt_q) _)
  have : ContinuousOn (fun x : Mx m (kv v) => L.ψ (-(of x).trace) * c (WeightedShifting.gl x) * ((q v ^ (-e)) ^ (-((m : ℝ) + 1) / 2) : ℝ)) S := continuousOn_iff_continuous_domRestrict.2
    (((L.self.continuous.comp ((Continuous.matrix_trace (A := fun x : Mx m (kv v) => of x) continuous_id).comp continuous_subtype_val).neg).mul (hc.comp (WeightedShifting.continuous_gl continuous_subtype_val d))).mul continuous_const)
  refine ((this.integrableOn_compact cS).integrable_indicator cS.measurableSet).congr (.of_forall fun x => .symm ?_)
  obtain h | ⟨g, rfl⟩ := cases x
  · rw [Set.indicator_of_notMem fun a => h (WeightedShifting.isUnit_iff.2 (d ⟨x, a⟩))]; simp [term, base, extendByZero_eq_zero_of_not_isUnit _ h]
  · simp only [term, base, extendByZero_val, Set.indicator, S, Set.mem_inter_iff, Set.mem_ofPred_eq, (ord_iff (WeightedShifting.det_mx_ne_zero g) e).2, WeightedShifting.gl_toMatrix]
    split_ifs <;> simp_all
theorem shellInt_add {c c' : GLv v m → ℂ} (hc : Continuous c) (hc' : Continuous c') : shellInt L r (c + c') = shellInt L r c + shellInt L r c' := funext fun e => by
  rw [Pi.add_apply, shellInt, shellInt, shellInt, ← integral_add (integrable L r hc e) (integrable L r hc' e)]
  congr 1 with x
  simp only [term, base, ex0]
  split_ifs <;> simp [add_mul, mul_add]
theorem exists_radius (R : ℝ) : ∀ᶠ r : ℝ in atTop, ∃ ρ : (kv v)ˣ, R ≤ ‖ρ.val‖ ∧ ∀ m (c : GLv v m → ℂ), shellInt L r c = shellInt L ‖ρ.val‖ c := by
  have q1 := Pairs.one_lt_q (v := v)
  filter_upwards [eventually_ge_atTop (q v * R), eventually_gt_atTop 0] with r h r0
  obtain ⟨j, a, b⟩ := exists_mem_Ico_zpow r0 q1
  have n : ‖(L.ϖ ^ (-j)).val‖ = q v ^ j := by rw [Pairs.Cell.norm_pow, neg_neg]
  have e (x : kv v) : ‖x‖ ≤ r ↔ ‖x‖ ≤ q v ^ j := ⟨fun s => by
    by_cases z : x = 0
    · rw [z, norm_zero]; positivity
    · obtain ⟨i, hi⟩ := Pairs.norm_zpow (Units.mk0 x z)
      rw [show ‖x‖ = _ from hi] at s ⊢
      exact zpow_le_zpow_right₀ q1.le (Int.lt_add_one_iff.1 ((zpow_lt_zpow_iff_right₀ q1).1 (s.trans_lt b))), fun s => s.trans a⟩
  refine ⟨L.ϖ ^ (-j), n ▸ le_of_mul_le_mul_left (h.trans (b.le.trans_eq ?_)) (one_pos.trans q1), fun m c => ?_⟩
  · rw [zpow_add_one₀ (by positivity), mul_comm]
  · unfold shellInt term base
    simp only [n, WeightedShifting.norm_le_iff r0.le, e, WeightedShifting.norm_le_iff (zpow_pos (one_pos.trans q1) j).le]

theorem append_preserving {X : Type} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν] : MeasurePreserving (fun p : (Fin m₁ → X) × (Fin m₂ → X) => Fin.append p.1 p.2)
    ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  convert (measurePreserving_piCongrLeft (fun _ => ν) finSumFinEquiv).comp (measurePreserving_sumPiEquivProdPi_symm fun _ => ν) using 1
  funext p i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [Function.comp, MeasurableEquiv.piCongrLeft_apply_apply]
  cases i <;> simp <;> rfl
def blocks (a : Mx m₁ (kv v)) (b : Fin m₁ → Fin m₂ → kv v) (z : Fin m₂ → Fin m₁ → kv v) (d : Mx m₂ (kv v)) : Mx (m₁ + m₂) (kv v) :=
  Fin.append (fun i => Fin.append (a i) (b i)) fun j => Fin.append (z j) (d j)
theorem preserving_blocks : MeasurePreserving (fun p : (_ × _) × _ × _ => blocks p.1.1 p.1.2 p.2.1 p.2.2)
    (((muM L.μ m₁ m₁).prod (muM L.μ m₁ m₂)).prod ((muM L.μ m₂ m₁).prod (muM L.μ m₂ m₂))) (muM L.μ _ _) := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := L.self.haar
  have : SigmaFinite L.μ := inferInstance
  have c (k) := (measurePreserving_pi (ι := Fin k) _ _ fun _ => append_preserving (m₁ := m₁) (m₂ := m₂) L.μ).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => Measure.pi fun _ => L.μ) fun _ => Measure.pi fun _ => L.μ).symm
  exact (append_preserving _).comp ((c m₁).prod (c m₂))
omit [AdeleTopologyProperties K]
variable (a : Mx m₁ (kv v)) (b : Fin m₁ → Fin m₂ → kv v) (z : Fin m₂ → Fin m₁ → kv v) (d : Mx m₂ (kv v))
theorem of_blocks : of (blocks a b z d) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (of a) (of b) (of z) (of d)) := by
  refine Matrix.ext fun i j => ?_
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [blocks]
theorem norm_blocks {r : ℝ} (h : 0 ≤ r) : ‖blocks a b z d‖ ≤ r ↔ (‖a‖ ≤ r ∧ ‖b‖ ≤ r) ∧ ‖z‖ ≤ r ∧ ‖d‖ ≤ r := by
  simp [pi_norm_le_iff_of_nonneg h, Fin.forall_fin_add, blocks, forall_and, and_and_and_comm]
theorem trace_blocks : (of (blocks a b z d)).trace = (of a).trace + (of d).trace := by simp [trace, Fin.sum_univ_add, blocks]
theorem upper_val : (put (m₁ + m₂) 0 m₁ b).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of b) 0 1) := by
  refine Matrix.ext fun i j => ?_
  rw [offDiagBlock_apply (by omega)]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [one_apply, Fin.ext_iff]
  omega
theorem norm_mul_le' {i j k : ℕ} (x : Fin i → Fin j → kv v) (y : Fin j → Fin k → kv v) : ‖of.symm (of x * of y)‖ ≤ ‖x‖ * ‖y‖ := by
  simp only [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact Pairs.entry_mul (norm_nonneg _) (norm_nonneg _) (norm_entry x) (norm_entry y)
end StandardInductionStep

end GeneralLinearForms.Deligne
