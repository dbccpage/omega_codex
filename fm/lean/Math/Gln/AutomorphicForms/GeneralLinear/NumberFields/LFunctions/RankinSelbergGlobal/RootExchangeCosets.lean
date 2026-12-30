import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant iteratedLocalOperators)
open GeneralLinearForms.Growth.RootExchange₄ (el cl HeisenbergExchange)
namespace Exchange

theorem reps {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y] [IsUltrametricDist Y] {t B : ℝ} (ht : 0 < t) (h : t ≤ B) :
    ∃ R : Finset Y, ∀ y, (∑ b ∈ R, if ‖y - b‖ ≤ t then (1 : ℂ) else 0) = if ‖y‖ ≤ B then 1 else 0 := by
  let U : AddSubgroup Y := (IsUltrametricDist.closedBall_openAddSubgroup Y ht).toAddSubgroup
  have hU : ∀ x, x ∈ U ↔ ‖x‖ ≤ t := fun x => mem_closedBall_zero_iff
  have := QuotientAddGroup.discreteTopology (N := U) (IsUltrametricDist.closedBall_openAddSubgroup Y ht).isOpen
  have hf := ((isCompact_closedBall (0 : Y) B).image (QuotientAddGroup.continuous_mk (N := U))).finite_of_discrete
  refine ⟨hf.toFinset.image Quotient.out, fun y => ?_⟩
  have e : ∀ c : Y ⧸ U, ‖y - c.out‖ ≤ t ↔ (y : Y ⧸ U) = c := fun c => by
    rw [← hU, ← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq']
  rw [Finset.sum_image Quotient.out_injective.injOn]
  simp only [e, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
  congr 1
  refine propext ⟨fun ⟨x, hx, e'⟩ => ?_, fun hy => ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩⟩
  have := (hU _).1 (QuotientAddGroup.eq_iff_sub_mem.1 e'.symm)
  rw [← sub_add_cancel y x]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this.trans h) (mem_closedBall_zero_iff.1 hx))

theorem peel {X Y I : Type} [DecidableEq I] [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd X] (μ : Measure X) [μ.IsAddLeftInvariant] [NormedAddCommGroup Y]
    (N : I → X → ℝ) (β : I → ℝ) (r : I) (B : ℝ) (π : X → Y) (c : Y → X) (R : Finset Y)
    (hR : ∀ y, (∑ b ∈ R, if ‖y - b‖ ≤ β r then (1 : ℂ) else 0) = if ‖y‖ ≤ B then 1 else 0)
    (h0 : ∀ x, N r x = ‖π x‖) (h1 : ∀ b x, π (c b + x) = b + π x) (h2 : ∀ i ≠ r, ∀ b x, N i (c b + x) = N i x)
    (hm : MeasurableSet {x | ∀ i, N i x ≤ β i}) (hm' : MeasurableSet {x | ∀ i, N i x ≤ Function.update β r B i}) (F : X → ℂ)
    (hF : ∀ b, IntegrableOn (fun x => F (c b + x)) {x | ∀ i, N i x ≤ β i} μ) :
    IntegrableOn F {x | ∀ i, N i x ≤ Function.update β r B i} μ ∧
      ∫ x in {x | ∀ i, N i x ≤ Function.update β r B i}, F x ∂μ = ∑ b ∈ R, ∫ x in {x | ∀ i, N i x ≤ β i}, F (c b + x) ∂μ := by
  set A := {x | ∀ i, N i x ≤ β i} with hA
  have e : {x | ∀ i, N i x ≤ Function.update β r B i}.indicator F = fun x => ∑ b ∈ R, A.indicator (fun x => F (c b + x)) (-c b + x) := by
    funext x
    have a : ∀ b, -c b + x ∈ A ↔ (∀ i ≠ r, N i x ≤ β i) ∧ ‖π x - b‖ ≤ β r := fun b => by
      have a1 := h1 b (-c b + x)
      have a2 := fun i hi => h2 i hi b (-c b + x)
      rw [add_neg_cancel_left] at a1 a2
      rw [a1, add_sub_cancel_left, ← h0]
      refine ⟨fun h => ⟨fun i hi => (a2 i hi).trans_le (h i), h r⟩, fun h i => ?_⟩
      by_cases hi : i = r
      · exact hi ▸ h.2
      · exact (a2 i hi).symm.trans_le (h.1 i hi)
    simp only [Set.indicator_apply, a, add_neg_cancel_left, Set.mem_ofPred_eq, Function.forall_update_iff β (fun i y => N i x ≤ y), h0]
    by_cases h : ∀ i ≠ r, N i x ≤ β i
    · have := congrArg (· * F x) (hR (π x))
      simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul] at this
      simpa [eq_true h] using this.symm
    · simp [eq_false h]
  have i1 : ∀ b ∈ R, Integrable (fun x => A.indicator (fun x => F (c b + x)) (-c b + x)) μ := fun b _ => ((integrable_indicator_iff hm).2 (hF b)).comp_add_left _
  rw [← integrable_indicator_iff hm', ← integral_indicator hm', e, integral_finsetSum _ i1]
  refine ⟨integrable_finsetSum _ i1, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [integral_add_left_eq_self, integral_indicator hm]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {u : Pl K}
theorem proper (u : Pl K) : ProperSpace (kv u) := (s_GodementJacquet_St_lcF K u).1
theorem ultra (u : Pl K) : IsUltrametricDist (kv u) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement K).nrm u x).2.2 y).2
theorem mul_ap (A B : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n) (φ) : (A * B) φ = A (B φ) := rfl
theorem rightTranslate_mul₁₀ (a b : G K n) : RightTranslationOperator₂ (a * b) = RightTranslationOperator₂ a * RightTranslationOperator₂ b := by
  ext w g; exact congrArg w (mul_assoc _ _ _).symm
theorem rightTranslate_one₁₆ : RightTranslationOperator₂ (1 : G K n) = 1 := by
  ext w g; exact congrArg w (mul_one _)
theorem comm_jFin {a : G K n} (h : gv u a = 1) (y) : Commute a (finitePlaceEmbedding u y) := by
  have C := adelicAnalysis_aux_three_holds K n
  refine C.ext _ _ (by simp [(C.jF u y).1]) fun w => ?_
  by_cases e : w = u
  · subst e; simp [h]
  · simp [(C.jF u y).2.2 w e]
def T (u : Pl K) (ν : GLv u n →₀ ℂ) : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n := ν.sum fun y c => c • RightTranslationOperator₂ (finitePlaceEmbedding u y)
theorem T_apply (ν : GLv u n →₀ ℂ) (φ : AdelicBoundedContinuous K n) (g y) : T u ν φ (g * finitePlaceEmbedding u y) = act ν (fun x => φ (g * finitePlaceEmbedding u x)) y := by
  simp only [T, Finsupp.sum, act, _root_.sum_apply, BoundedContinuousFunction.sum_apply, map_mul, ← mul_assoc]; rfl
theorem T_apply' (ν : GLv u n →₀ ℂ) (φ : AdelicBoundedContinuous K n) (g) : T u ν φ g = act ν (fun x => φ (g * finitePlaceEmbedding u x)) 1 := by
  rw [← T_apply, map_one, mul_one]
theorem T_coe (ν : GLv u n →₀ ℂ) (φ : AdelicBoundedContinuous K n) : ⇑(T u ν φ) = act (ν.mapDomain (finitePlaceEmbedding u)) φ := by
  funext g; rw [T_apply', act_mapDomain]; simp [act]
theorem T_mul {ρ ν ν' : GLv u n →₀ ℂ} (h : ∀ W, act ρ W = act ν (act ν' W)) : T u ρ = T u ν * T u ν' := by
  ext φ g
  rw [T_apply', h, mul_ap, T_apply']
  simp only [T_apply]
theorem T_smul (a : ℂ) (ν : GLv u n →₀ ℂ) : T u (a • ν) = a • T u ν := by
  ext φ g
  rw [T_apply', act_smul]; simp [T_apply']
theorem comm_T {A : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n} (h : ∀ y, Commute A (RightTranslationOperator₂ (finitePlaceEmbedding u y))) (ν) : Commute A (T u ν) :=
  Commute.sum_right _ _ _ fun y _ => (h y).smul_right _
theorem commute_rightTranslate_T {a : G K n} (h : gv u a = 1) (ν) : Commute (RightTranslationOperator₂ a) (T u ν) := comm_T (fun y => by
  rw [Commute, SemiconjBy, ← rightTranslate_mul₁₀, ← rightTranslate_mul₁₀, comm_jFin h]) ν
theorem T_T {w : Pl K} (h : u ≠ w) (ν ν') : Commute (T (n := n) u ν) (T w ν') := comm_T (fun y => (commute_rightTranslate_T (((adelicAnalysis_aux_three_holds K n).jF w y).2.2 u h) ν).symm) ν'
def TranslationOperatorProduct (S : Finset (Pl K)) (ν : ∀ u : Pl K, GLv u n →₀ ℂ) : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n := S.noncommProd (fun u => T u (ν u)) fun _ _ _ _ h => T_T h _ _
variable {S : Finset (Pl K)} {ν ν' ρ : ∀ u : Pl K, GLv u n →₀ ℂ}
theorem coe_Tp_eq_actL (φ : AdelicBoundedContinuous K n) : ⇑(TranslationOperatorProduct S ν φ) = iteratedLocalOperators S ν φ := by
  have : TranslationOperatorProduct S ν = (S.toList.map fun u => T u (ν u)).prod := by
    rw [← Finset.noncommProd_toFinset _ _ (fun _ _ _ _ h => T_T h _ _) S.nodup_toList]
    exact Finset.noncommProd_congr S.toList_toFinset.symm (fun _ _ => rfl) _
  rw [this, iteratedLocalOperators]
  induction S.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.prod_cons, mul_ap, T_coe, ih]; rfl
theorem Tp_insert_eq_mul (h : u ∉ S) : TranslationOperatorProduct (insert u S) ν = T u (ν u) * TranslationOperatorProduct S ν := Finset.noncommProd_insert_of_notMem _ _ _ _ h
theorem prodOperator_mul (h : ∀ u ∈ S, ∀ W, act (ρ u) W = act (ν u) (act (ν' u) W)) : TranslationOperatorProduct S ρ = TranslationOperatorProduct S ν * TranslationOperatorProduct S ν' := by
  refine Eq.trans ?_ (Finset.noncommProd_mul_distrib (fun u => T u (ν u)) (fun u => T u (ν' u)) _ _ fun _ _ _ _ h => T_T h _ _)
  exact Finset.noncommProd_congr rfl (fun u hu => T_mul (h u hu)) _
theorem Tp_smul_eq_prod_smul (a : Pl K → ℂ) : TranslationOperatorProduct S (fun u => a u • ν u) = (∏ u ∈ S, a u) • TranslationOperatorProduct S ν := by
  induction S using Finset.induction_on with
  | empty => exact (one_smul _ _).symm
  | insert u S h ih => rw [Tp_insert_eq_mul h, Tp_insert_eq_mul h, ih, T_smul, Finset.prod_insert h, smul_mul_smul_comm]
theorem commute_rightTranslate_Tp {a : G K n} (h : ∀ u ∈ S, gv u a = 1) : Commute (RightTranslationOperator₂ a) (TranslationOperatorProduct S ν) := Finset.noncommProd_commute _ _ _ _ fun u hu => commute_rightTranslate_T (h u hu) _
theorem invariant_prodOperator {p : ℕ} {φ : AdelicBoundedContinuous K n} (h : IsInvariantRationalUnipotentFromRow p φ) : IsInvariantRationalUnipotentFromRow p (TranslationOperatorProduct S ν φ) := by
  induction S using Finset.induction_on with
  | empty => exact h
  | insert u S hu ih => intro γ g e; rw [Tp_insert_eq_mul hu]; simp only [mul_ap, T_apply', mul_assoc, ih γ _ e]
open scoped Matrix.Norms.Operator in
theorem near_jFin {M : (Ad K)ˣ} {κ : GLv u n} (h : κ ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)) : Near Set.univ 0 M (finitePlaceEmbedding u κ) := by
  have C := (adelicAnalysis_aux_three_holds K n).jF u κ
  refine ⟨by rw [C.1, Units.val_one, sub_self]; exact (norm_zero (E := Matrix (Fin n) (Fin n) (EE K))).le, fun _ h => absurd trivial h, fun w => ?_⟩
  by_cases e : w = u
  · subst e; rw [C.2.1]; exact h
  · rw [C.2.2 w e]; exact ⟨one_mem _, by simp⟩
theorem rightTranslate_prodOperator_eq_self {M : (Ad K)ˣ} {φ : AdelicBoundedContinuous K n} (hφ : Lev Set.univ M φ) (hu : u ∈ S) {y : GLv u n} (h : ∀ W, IsCongruenceRightInvariant u (pv u M.val) W → ∀ g, act (ν u) W (g * y) = act (ν u) W g) :
    RightTranslationOperator₂ (finitePlaceEmbedding u y) (TranslationOperatorProduct S ν φ) = TranslationOperatorProduct S ν φ := by
  ext g
  rw [← Finset.insert_erase hu, Tp_insert_eq_mul (S.notMem_erase u)]
  show T u _ _ (g * _) = T u _ _ g
  rw [T_apply, T_apply', ← h _ _ 1, one_mul]
  refine smoothOfLevel_iff.2 fun κ hκ x => ?_
  have := commute_rightTranslate_Tp (S := S.erase u) (ν := ν) (a := finitePlaceEmbedding u κ) fun w hw => ((adelicAnalysis_aux_three_holds K n).jF u κ).2.2 w (Finset.ne_of_mem_erase hw)
  have e : RightTranslationOperator₂ (finitePlaceEmbedding u κ) φ = φ := by ext z; exact hφ _ _ (near_jFin hκ)
  have := congrArg (fun A : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n => A φ (g * finitePlaceEmbedding u x)) this
  simp only [mul_ap, e] at this
  rw [(finitePlaceEmbedding u).map_mul, ← mul_assoc]; exact this
theorem fix_Tp' {M : (Ad K)ˣ} {φ : AdelicBoundedContinuous K n} (hφ : Lev Set.univ M φ) {a : G K n} (h : ∀ u ∈ S, gv u a = 1) (h' : Near Set.univ 0 M a) : RightTranslationOperator₂ a (TranslationOperatorProduct S ν φ) = TranslationOperatorProduct S ν φ := by
  have e : RightTranslationOperator₂ a φ = φ := by ext z; exact hφ _ _ h'
  have := congrArg (fun A : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n => A φ) (commute_rightTranslate_Tp (ν := ν) h)
  simpa only [mul_ap, e] using this

end Exchange
end GeneralLinearForms.Pairs
