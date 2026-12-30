import Gln.ForMathlib.Elimination.Polynomial.Homogenize
import Gln.ForMathlib.Growth.Magnitudes
import Gln.GaussianModel.AbcAndZeta.WittVanishing.Atlas.Basic
import Gln.GaussianModel.AbcAndZeta.WittVanishing.Gluing.PartitionOfUnity
import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial NumberField Real Size Fintype

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) (x : ι ⊕ δ → F)

structure InVanishingRange : Prop where
  vanishing : HasVanishing R.toSubring a s n (Y ^ 15) Λ H
  depth_pos : 0 < n
  two_pow_le : 2 ^ (n + 8) ≤ Y
  width_le : a ≤ Y
  coeffSize_nonneg : 0 ≤ Λ
  coeffSize_le : Y ^ 15 * (Λ + 1) ≤ H
  minkowskiThreshold_le : R.minkowskiThreshold ≤ H
  hasBasesInIntervals : HasBasesInIntervals F

structure Gluing : Prop extends InVanishingRange R a s n Y Λ H where
  size : 𝒜.SizeLE Y (R.logHouseBall Λ) a
  hasLargeMultipliers : 𝒜.HasLargeMultipliers R H (R.minkowskiThreshold + H / Y ^ 2) x

namespace Gluing

scoped instance {η : Type} (ρ : ChartFamily (𝓞 F) η) : Fintype ρ.ChartIndex := .ofFinite _

abbrev ExtendedIndex : Type := (ι ⊕ 𝒜.J) ⊕ δ ⊕ 𝒜.J

def extendedDen : δ ⊕ 𝒜.J → MvPolynomial (ι ⊕ 𝒜.J) (𝓞 F) :=
  Sum.elim (fun i ↦ rename .inl (𝒜.den i)) fun j ↦ X (.inr j)

variable {𝒜} {j : 𝒜.J}

def homogenizedDen (I : Finset (δ ⊕ 𝒜.J)) : MvPolynomial (Option (ι ⊕ 𝒜.J)) (𝓞 F) :=
  homogenize none some (Y ^ 2) (∏ i ∈ I, extendedDen 𝒜 i)

def logQuotientBound : Option (Option (𝒜.chartFamily j).CoordIndex) → ℝ
  | none => -((𝒜.chartFamily j).γ + H / Y ^ 2)
  | some o => o.elim 0 (𝒜.chartFamily j).coordWeight

def partitionExponent : ℕ := Y ^ 10 * (Y ^ 2 + 1) + 1

variable {R a s n Y Λ H x} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢

theorem depth_le : 16 * (n + 3) ^ 2 ≤ Y :=
  𝒢.two_pow_le.trans' (n.rec (by simp) fun m ih ↦ by grind)

theorem one_lt_size : 1 < Y := 𝒢.two_pow_le.trans_lt' (Nat.one_lt_two_pow (by omega))

theorem add_one_le : Λ + 1 ≤ H / Y ^ 15 :=
  (le_div_iff₀' (by positivity [𝒢.one_lt_size.pos])).2 𝒢.coeffSize_le

def magnitudes : Magnitudes ![3, 16, 1] where
  var := ![n + 3, Y / (n + 3) ^ 2, H / Y ^ 15]
  le_var
    | 0 => by simp
    | 1 => (le_div_iff₀ (by positivity)).2 (mod_cast 𝒢.depth_le)
    | 2 => by simpa using show (1 : ℝ) ≤ H / Y ^ 15 by linarith [𝒢.add_one_le, 𝒢.coeffSize_nonneg]

instance : 𝒢.magnitudes.IsMonomial (n + 3) ⟨1, Pi.single 0 1⟩ := 𝒢.magnitudes.isMonomial_var 0

instance : 𝒢.magnitudes.IsBoundedBy n ⟨|1|, Pi.single 0 1⟩ :=
  𝒢.magnitudes.boundedBy_of_nonneg_of_le (x := n + 3) (by linarith)

instance : 𝒢.magnitudes.IsMonomial Y ⟨1, ![2, 1, 0]⟩ :=
  𝒢.magnitudes.isMonomial_of_var_eq 1 ((n + 3) ^ 2)

instance : 𝒢.magnitudes.IsMonomial H ⟨1, ![30, 15, 1]⟩ :=
  𝒢.magnitudes.isMonomial_of_var_eq 2 (Y ^ 15)

theorem le_partitionExponent : 3 * Y + 3 ≤ partitionExponent Y :=
  calc 3 * Y + 3 ≤ Y ^ 10 := mod_cast (𝒢.magnitudes.le_monomial : (3 * Y + 3 : ℝ) ≤ Y ^ 10)
    _ ≤ _ := by grind [partitionExponent]

theorem height_pos : 0 < H := 𝒢.magnitudes.pos_of_isMonomial

theorem card_le : card (ι ⊕ δ) ≤ Y ∧ card (δ ⊕ 𝒜.J) ≤ Y ∧ ∀ j, (𝒜.chartFamily j).width ≤ Y := by
  have width_le := 𝒢.size.width_le.trans 𝒢.width_le
  have rounds := Finset.univ.card_nsmul_le_sum (𝒜.chartFamily · |>.width) 1 fun _ _ ↦ Nat.succ_pos _
  have charts (j) :=
    Finset.single_le_sum (f := (𝒜.chartFamily · |>.width)) (by simp) (Finset.mem_univ j)
  grind [Atlas.width, card_sum, Finset.card_univ]

variable (j) in
theorem card_chartIndex_le : card (𝒜.chartFamily j).ChartIndex ≤ Y := by
  grind [𝒢.card_le.2.2 j, ChartFamily.width, Nat.card_eq_fintype_card]

theorem X_mem {η : Type} (l : η) : X l ∈ smallPolysOver Y (R.logHouseBall Λ) η :=
  smallPolysOver_mono 𝒢.one_lt_size.le subset_rfl (X_mem_smallPolysOver l)

theorem coord_mem_smallPolysOver (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o : Option _, o.elim 1 ((𝒜.chartFamily j).coord f) ∈ smallPolysOver Y (R.logHouseBall Λ) _
  | none => one_mem_smallPolyValues
  | some i => 𝒢.size.coord j f i

variable (j) in
def chart : Place F → (𝒜.chartFamily j).ChartIndex := (𝒢.hasLargeMultipliers.chartFamily j).choose

variable (j) in
theorem chartFamily :
    (𝒜.chartFamily j).HasLargeMultipliers R H (R.minkowskiThreshold + H / Y ^ 2) x (𝒢.chart j) :=
  (𝒢.hasLargeMultipliers.chartFamily j).choose_spec

local notation "λ(" f ")" => aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)

variable (j) in
theorem exists_ne_zero_abs_div_multiplier_le : ∃ ϑ ≠ 0, ∀ v : Place F,
    v.abs (ϑ / λ(𝒢.chart j v)) ≤ exp
    (v.arch * logQuotientBound Y H (j := j) none - R.modulusSize v) := by
  let r (v : Place F) := log (v.abs λ(𝒢.chart j v)) + v.arch * logQuotientBound Y H (j := j) none
  have finite := hasFiniteSupport_log_abs_apply (λ(·)) (𝒢.chart j)
  have volume : R.minkowskiThreshold ≤ placeAverage r := by
    rw [placeAverage_add, placeAverage_arch_mul, logQuotientBound]
    linarith [(𝒢.chartFamily j).le_placeAverage]
  obtain ⟨ϑ, ne_zero, ϑ_le⟩ : ∃ ϑ ≠ 0, ∀ v : Place F, v.abs ϑ ≤ exp (r v - R.modulusSize v) :=
    have := 𝒢.hasBasesInIntervals
    R.exists_ne_zero_abs_le (by fun_prop) (by simp [r, add_mem]) volume
  refine ⟨ϑ, ne_zero, fun v ↦ ?_⟩
  have pos := v.abs.pos ((𝒢.chartFamily j).mult_ne_zero v)
  rw [map_div₀, div_le_iff₀' pos, ← exp_log pos, ← exp_add, ← add_sub_assoc]
  exact ϑ_le v

variable (j) in
def commonMultiple : F := (𝒢.exists_ne_zero_abs_div_multiplier_le j).choose

theorem commonMultiple_ne_zero : 𝒢.commonMultiple j ≠ 0 :=
  (𝒢.exists_ne_zero_abs_div_multiplier_le j).choose_spec.1

theorem abs_commonMultiple_div_le (v : Place F) :
    v.abs (𝒢.commonMultiple j / λ(𝒢.chart j v)) ≤ exp
    (v.arch * logQuotientBound Y H (j := j) none - R.modulusSize v) :=
  (𝒢.exists_ne_zero_abs_div_multiplier_le j).choose_spec.2 v

def extendedPoint : ExtendedIndex 𝒜 → F
  | .inl (.inl l) => x (.inl l)
  | .inr (.inl i) => x (.inr i)
  | .inl (.inr j) => 𝒢.commonMultiple j
  | .inr (.inr j) => (𝒢.commonMultiple j)⁻¹

theorem extendedDen_mul_ratio :
    ∀ i, aeval (𝒢.extendedPoint ∘ .inl) (extendedDen 𝒜 i) * 𝒢.extendedPoint (.inr i) = 1
  | .inl i => by simpa [extendedDen, aeval_rename] using! 𝒢.hasLargeMultipliers.isPoint i
  | .inr j => by simp [extendedDen, extendedPoint, 𝒢.commonMultiple_ne_zero]

def chartValue (f : (𝒜.chartFamily j).ChartIndex) : Option (Option (𝒜.chartFamily j).CoordIndex) → F
  | none => 𝒢.commonMultiple j / λ(f)
  | some o => aeval x (o.elim 1 ((𝒜.chartFamily j).coord f))

theorem isNear_chartValue (v : Place F) :
    ∀ o, R.IsNear (logQuotientBound Y H o) (𝒢.chartValue (𝒢.chart j v) o) v
  | none => .of_abs_le (𝒢.abs_commonMultiple_div_le v)
  | some none => by
    have one_near : R.IsNear 0 (1 : 𝓞 F) v := .of_mem (one_mem _) (by simp)
    simpa [chartValue] using! one_near
  | some (some _) => (𝒢.chartFamily j).isNear ..

theorem abs_logQuotientBound_le : ∀ o :
    Option (Option (𝒜.chartFamily j).CoordIndex), |logQuotientBound Y H o| ≤ 2 * H
  | none => by
    grw [logQuotientBound, abs_neg, abs_add_le, (𝒢.chartFamily j).abs_γ_le]
    exact 𝒢.magnitudes.le_monomial
  | some none => abs_zero.trans_le 𝒢.magnitudes.pos_of_isMonomial.le
  | some (some i) => ((𝒢.chartFamily j).abs_τ_le i).trans 𝒢.magnitudes.le_monomial

theorem abs_commonMultiple_le (v : Place F) :
    v.abs (𝒢.commonMultiple j) ≤ exp (2 * H) ^ v.arch * v.abs λ(𝒢.chart j v) := by
  grw [← div_le_iff₀ (v.abs.pos ((𝒢.chartFamily j).mult_ne_zero v)), ← map_div₀,
    𝒢.abs_commonMultiple_div_le, le_of_abs_le (𝒢.abs_logQuotientBound_le none),
    ← R.modulusSize_nonneg, sub_zero, exp_nat_mul]

theorem affineLogHeight_point_le : affineLogHeight x ≤ Y * (2 * Y ^ 2 * H) := by
  have card_le : card (ι ⊕ δ) ≤ Y := 𝒢.card_le.1
  have pos := 𝒢.height_pos
  have coords_le : affineLogHeight (fun l ↦ x (.inl l)) ≤ Y * H := by
    grw [affineLogHeight_le_sum, 𝒢.hasLargeMultipliers.height_le, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, (card_le_of_embedding .inl).trans card_le]
  have entry_le : ∀ l, absLogHeight₁ (x l) ≤ 2 * Y ^ 2 * H
    | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
    | .inr i =>
      calc _ = absLogHeight₁ (aeval (fun l ↦ x (.inl l)) (𝒜.den i)) := by
            rw [eq_inv_of_mul_eq_one_right (𝒢.hasLargeMultipliers.isPoint i), absLogHeight₁_inv]
            rfl
        _ ≤ Y * (Y * H + H / Y ^ 15) := by
            grw [absLogHeight₁_eq_affineLogHeight, affineLogHeight_aeval_le_of_mem_smallPolysOver
              𝒢.coeffSize_nonneg fun _ ↦ 𝒢.size.den i, coords_le, 𝒢.add_one_le]
        _ ≤ _ := 𝒢.magnitudes.le_monomial
  grw [affineLogHeight_le_sum, entry_le, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_le]

theorem affineLogHeight_aeval_le {η : Type} [Finite η] {P : η → MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (hP : ∀ l, P l ∈ smallPolysOver Y (R.logHouseBall Λ) _) :
    affineLogHeight (fun l ↦ aeval x (P l)) ≤ 3 * Y ^ 4 * H := by
  grw [affineLogHeight_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg hP,
    𝒢.affineLogHeight_point_le,
    𝒢.add_one_le]
  exact 𝒢.magnitudes.le_monomial

theorem affineLogHeight_extendedPoint_le :
    affineLogHeight (𝒢.extendedPoint ∘ .inl) ≤ 4 * Y ^ 4 * H := by
  let P : ι ⊕ (Σ j, (𝒜.chartFamily j).ChartIndex) → MvPolynomial (ι ⊕ δ) (𝓞 F) :=
    Sum.elim (fun l ↦ X (.inl l)) fun f ↦ (𝒜.chartFamily f.1).multiplier f.2
  have values_le : affineLogHeight (fun l ↦ aeval x (P l)) ≤ 3 * Y ^ 4 * H :=
    𝒢.affineLogHeight_aeval_le (Sum.forall.2 ⟨fun _ ↦ 𝒢.X_mem _, fun _ ↦ 𝒢.size.mult _ _⟩)
  have one_le : 1 ≤ exp (2 * H) := one_le_exp (by positivity [𝒢.height_pos])
  have compare : affineLogHeight (𝒢.extendedPoint ∘ .inl) ≤
      (1 : ℕ) * affineLogHeight (fun l ↦ aeval x (P l)) + log⁺ (exp (2 * H)) := by
    refine affineLogHeight_le_of_forall_place (exp_nonneg _) 1 fun v M hM le ↦ ?_
    rintro (l | j)
    · grw [← one_le]
      simpa [P, extendedPoint] using le (.inl l)
    · grw [pow_one, ← le (.inr ⟨j, 𝒢.chart j v⟩)]
      exact 𝒢.abs_commonMultiple_le v
  grw [compare, values_le, posLog_eq_log (by rwa [abs_exp]), log_exp, Nat.cast_one]
  exact 𝒢.magnitudes.le_monomial

theorem absLogHeight₁_chartValue_le (f : (𝒜.chartFamily j).ChartIndex) (o) :
    absLogHeight₁ (𝒢.chartValue f o) ≤ 7 * Y ^ 4 * H := by
  have value_le {P} (hP : P ∈ smallPolysOver Y (R.logHouseBall Λ) (ι ⊕ δ)) :
      absLogHeight₁ (aeval x P) ≤ 3 * Y ^ 4 * H :=
    (absLogHeight₁_eq_affineLogHeight _).trans_le (𝒢.affineLogHeight_aeval_le fun _ ↦ hP)
  have ϑ_le : absLogHeight₁ (𝒢.commonMultiple j) ≤ 4 * Y ^ 4 * H :=
    (absLogHeight₁_le_affineLogHeight (𝒢.extendedPoint ∘ .inl) (.inr j)).trans
      𝒢.affineLogHeight_extendedPoint_le
  match o with
  | none =>
    grw [chartValue, absLogHeight₁_div_le, ϑ_le, value_le (𝒢.size.mult j f)]
    exact 𝒢.magnitudes.le_monomial
  | some o => exact (value_le (𝒢.coord_mem_smallPolysOver f o)).trans 𝒢.magnitudes.le_monomial

theorem exists_projectiveCoord : ∃ y : Option (ι ⊕ 𝒜.J) → 𝓞 F, y none ≠ 0 ∧ ∀ o,
    y o = o.elim 1 (𝒢.extendedPoint ∘ .inl) * y none ∧ y o ∈ R.logHouseBall (5 * Y ^ 4 * H) := by
  have := 𝒢.hasBasesInIntervals
  refine R.exists_projective_coordinates _ ?_
  grw [𝒢.affineLogHeight_extendedPoint_le, 𝒢.minkowskiThreshold_le]
  exact 𝒢.magnitudes.le_monomial

def projectiveCoord : Option (ι ⊕ 𝒜.J) → 𝓞 F := 𝒢.exists_projectiveCoord.choose

theorem projectiveCoord_none_ne_zero : 𝒢.projectiveCoord none ≠ 0 :=
  𝒢.exists_projectiveCoord.choose_spec.1

theorem projectiveCoord_some (l) :
    𝒢.projectiveCoord (some l) = (𝒢.extendedPoint ∘ .inl) l * 𝒢.projectiveCoord none :=
  (𝒢.exists_projectiveCoord.choose_spec.2 (some l)).1

theorem projectiveCoord_mem (o) : 𝒢.projectiveCoord o ∈ R.logHouseBall (5 * Y ^ 4 * H) :=
  (𝒢.exists_projectiveCoord.choose_spec.2 o).2

theorem prod_extendedDen_mem (I : Finset (δ ⊕ 𝒜.J)) :
    ∏ i ∈ I, extendedDen 𝒜 i ∈ smallPolysOver (Y ^ 2) (R.logHouseBall Λ) _ :=
  have den_mem : ∀ i, extendedDen 𝒜 i ∈ smallPolysOver Y (R.logHouseBall Λ) _
    | .inl i => rename_mem_smallPolysOver (𝒢.size.den i) _
    | .inr _ => 𝒢.X_mem _
  smallPolysOver_mono (by grw [I.card_le_univ, 𝒢.card_le.2.1, sq]) subset_rfl
    (prod_mem_smallPolyValues_mul fun i _ ↦ den_mem i)

theorem homogenizedDen_mem (I : Finset (δ ⊕ 𝒜.J)) :
    homogenizedDen Y I ∈ smallPolysOver (2 * Y ^ 2) (R.logHouseBall Λ) _ :=
  homogenize_mem_smallPolysOver (𝒢.prod_extendedDen_mem I) _ _

theorem eval₂_homogenizedDen {B : Type} [CommRing B] (σ : 𝓞 F →+* B) {w : Option (ι ⊕ 𝒜.J) → B}
    {y : ι ⊕ 𝒜.J → B} (hw : ∀ l, w (some l) = y l * w none) (I) :
    eval₂ σ w (homogenizedDen Y I) = w none ^ Y ^ 2 * ∏ i ∈ I, eval₂ σ y (extendedDen 𝒜 i) := by
  rw [← eval₂_prod]
  exact eval₂_homogenize (totalDegree_le_of_mem_smallPolysOver (𝒢.prod_extendedDen_mem I)) σ hw

def integralDenProduct : 𝓞 F :=
  𝒢.projectiveCoord none * eval 𝒢.projectiveCoord (homogenizedDen Y .univ)

theorem coe_integralDenProduct : (𝒢.integralDenProduct : F) = 𝒢.projectiveCoord none ^ (Y ^ 2 + 1) *
    ∏ i, aeval (𝒢.extendedPoint ∘ .inl) (extendedDen 𝒜 i) := by
  rw [integralDenProduct, RingOfIntegers.coe_eq_algebraMap, map_mul, eval₂_comp,
    𝒢.eval₂_homogenizedDen _ 𝒢.projectiveCoord_some, pow_succ' _ (Y ^ 2), mul_assoc]
  rfl

theorem integralDenProduct_mem_logHouseBall :
    𝒢.integralDenProduct ∈ R.logHouseBall (Y ^ 7 * H) := by
  let B := 5 * Y ^ 4 * H
  have le : Λ ≤ B := (lt_add_one Λ).le.trans (𝒢.add_one_le.trans 𝒢.magnitudes.le_monomial)
  have subset : R.logHouseBall Λ ∪ Set.range 𝒢.projectiveCoord ⊆ R.logHouseBall B :=
    Set.union_subset (R.logHouseBall_mono le) (Set.range_subset_iff.2 𝒢.projectiveCoord_mem)
  have value_mem : eval 𝒢.projectiveCoord (homogenizedDen Y .univ) ∈
      R.logHouseBall ((2 * Y ^ 2 : ℕ) * (B + 1)) :=
    R.logHouseBall_logHouseBall_subset (𝒢.coeffSize_nonneg.trans le) <|
      smallPolyValues_mono le_rfl subset (eval_mem_smallPolyValues (𝒢.homogenizedDen_mem _) _)
  have size_le : 5 * Y ^ 4 * H + 2 * Y ^ 2 * (5 * Y ^ 4 * H + 1) ≤ Y ^ 7 * H :=
    𝒢.magnitudes.le_monomial
  exact R.logHouseBall_mono (by simpa [B] using size_le)
    (R.mul_mem_logHouseBall (𝒢.projectiveCoord_mem none) value_mem)

theorem exists_log_mem_and_systemsHaveVanishingChains : ∃ t :
    ℕ, log t ∈ Set.Icc (H / Y ^ 5) (2 * (H / Y ^ 5)) ∧
    SystemsHaveVanishingChains R.toSubring a s n (Y ^ 15) Λ 𝒢.integralDenProduct t := by
  have den_ne (i) : aeval (𝒢.extendedPoint ∘ .inl) (extendedDen 𝒜 i) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (𝒢.extendedDen_mul_ratio i)
  have M_ne : (𝒢.integralDenProduct : F) ≠ 0 := by
    simp [coe_integralDenProduct, 𝒢.projectiveCoord_none_ne_zero, Finset.prod_eq_zero_iff,
      den_ne, -Sum.exists,
      -Fintype.prod_sum_type]
  have H_le : H ≤ Y ^ 15 * (H / Y ^ 5) := 𝒢.magnitudes.le_monomial
  have size_le : Y ^ 7 * H ≤ Y ^ 15 * (H / Y ^ 5) := 𝒢.magnitudes.le_monomial
  exact 𝒢.vanishing (H / Y ^ 5) (mod_cast H_le) 𝒢.integralDenProduct
    (R.logHouseBall_mono (mod_cast size_le) 𝒢.integralDenProduct_mem_logHouseBall)
      (by simpa using M_ne)

def denomBase : ℕ := 𝒢.exists_log_mem_and_systemsHaveVanishingChains.choose

abbrev θ : ℝ := log 𝒢.denomBase

theorem θ_mem : 𝒢.θ ∈ Set.Icc (H / Y ^ 5) (2 * (H / Y ^ 5)) :=
  𝒢.exists_log_mem_and_systemsHaveVanishingChains.choose_spec.1

theorem one_le_θ : 1 ≤ 𝒢.θ := 𝒢.θ_mem.1.trans' 𝒢.magnitudes.le_monomial

theorem θ_pos : 0 < 𝒢.θ := one_pos.trans_le 𝒢.one_le_θ

theorem le_partitionExponent_sub_one_mul_θ : Y ^ 7 * H ≤ (partitionExponent Y - 1) * 𝒢.θ :=
  calc Y ^ 7 * H ≤ Y ^ 10 * Y ^ 2 * (H / Y ^ 5) := 𝒢.magnitudes.le_monomial
    _ ≤ Y ^ 10 * (Y ^ 2 + 1) * 𝒢.θ := by
        have pos := 𝒢.θ_pos
        grw [𝒢.θ_mem.1, ← zero_le_one, add_zero]
    _ = _ := by simp [partitionExponent]

theorem mul_θ_le_surplus : ((n + 1) * (n * Y ^ 2 + 1) + 1 : ℕ) * 𝒢.θ ≤ H / Y ^ 2 := by
  grw [𝒢.θ_mem.2]
  push_cast
  exact 𝒢.magnitudes.le_monomial

theorem integralDenProduct_mem :
    𝒢.integralDenProduct ∈ R.logHouseBall (partitionExponent Y * 𝒢.θ - 1) :=
  R.logHouseBall_mono (by linarith [𝒢.le_partitionExponent_sub_one_mul_θ, 𝒢.one_le_θ])
    𝒢.integralDenProduct_mem_logHouseBall

theorem abs_logQuotientBound_div_le (o : Option (Option (𝒜.chartFamily j).CoordIndex)) :
    |logQuotientBound Y H o / 𝒢.θ| ≤ partitionExponent Y - 1 := by
  grw [abs_div, abs_of_pos 𝒢.θ_pos, div_le_iff₀ 𝒢.θ_pos, 𝒢.abs_logQuotientBound_le,
    ← 𝒢.le_partitionExponent_sub_one_mul_θ]
  exact 𝒢.magnitudes.le_monomial

variable (j) in
structure Partition where
  term : (𝒜.chartFamily j).ChartIndex → Option (Option (𝒜.chartFamily j).CoordIndex) → 𝓞 F
  sum_eq : ∑ f, (term f (some none) : F) = 𝒢.denomBase ^ partitionExponent Y + 𝒢.integralDenProduct
  mul_eq (f o) :
    term f none * ((𝒢.commonMultiple j)⁻¹ * (λ(f) * 𝒢.chartValue f (some o))) = term f (some o)
  mem (f o) :
    term f o ∈ R.logHouseBall (partitionExponent Y * 𝒢.θ + 1 + logQuotientBound Y H o + 1)

variable (j) in
theorem nonempty_partition : Nonempty (𝒢.Partition j) := by
  have := 𝒢.hasBasesInIntervals
  have := Fintype.ofFinite (𝒜.chartFamily j).CoordIndex
  have pos := 𝒢.height_pos
  let Φ := (𝒜.chartFamily j).ChartIndex
  let η := Option (Option (𝒜.chartFamily j).CoordIndex)
  let heights := ∑ i : Φ × η, absLogHeight₁ (𝒢.chartValue i.1 i.2)
  have count : card (Φ × η) ≤ Y :=
    le_trans (by simp [Φ, η, ChartFamily.width]) (𝒢.card_le.2.2 j)
  have heights_le : heights ≤ Y * (7 * Y ^ 4 * H) :=
    calc heights ≤ card (Φ × η) • (7 * Y ^ 4 * H) :=
          Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ 𝒢.absLogHeight₁_chartValue_le i.1 i.2
      _ ≤ Y * (7 * Y ^ 4 * H) := by grw [nsmul_eq_mul, count]
  let W : 𝓞 F := 𝒢.denomBase ^ partitionExponent Y + 𝒢.integralDenProduct
  let B := partitionExponent Y * 𝒢.θ + 1
  have W_mem : W ∈ R.logHouseBall B := pow_add_mem_logHouseBall 𝒢.integralDenProduct_mem
  have le_B : Y ^ 7 * H ≤ B := by linarith [𝒢.le_partitionExponent_sub_one_mul_θ, 𝒢.θ_pos]
  have large (o : η) :
      card Φ + (R.minkowskiThreshold + 2 * heights) ≤ B + logQuotientBound Y H o :=
    calc _ ≤ Y + (H + 2 * (Y * (7 * Y ^ 4 * H))) := by
          grw [𝒢.card_chartIndex_le, 𝒢.minkowskiThreshold_le, heights_le]
      _ ≤ Y ^ 7 * H - 2 * H := le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial
      _ ≤ B + logQuotientBound Y H o :=
          add_le_add le_B (neg_le_of_abs_le (𝒢.abs_logQuotientBound_le o))
  obtain ⟨N, sum_eq, unused, integral⟩ : ∃ N : Φ → F, ∑ f, N f = W ∧
      (∀ f ∉ Set.range (𝒢.chart j), N f = 0) ∧ ∀ f o,
        ∃ y ∈ R.logHouseBall (B + logQuotientBound Y H o + 1), y = N f * 𝒢.chartValue f o :=
    R.exists_partition_of_unity (𝒢.chart j) 𝒢.isNear_chartValue W_mem large
  choose term mem term_eq using integral
  have cancel (f) : N f * (𝒢.commonMultiple j / λ(f)) * ((𝒢.commonMultiple j)⁻¹ * λ(f)) = N f := by
    obtain zero | ne := eq_or_ne λ(f) 0
    ·
      have unchosen : f ∉ Set.range (𝒢.chart j) :=
        fun ⟨v, hv⟩ ↦ (𝒢.chartFamily j).mult_ne_zero v (by rwa [hv])
      simp [unused f unchosen]
    · field_simp [𝒢.commonMultiple_ne_zero]
  exact ⟨{
    term, mem
    sum_eq := by simpa [term_eq, chartValue, W] using sum_eq
    mul_eq f o := by
      rw [term_eq, term_eq, chartValue]
      linear_combination 𝒢.chartValue f (some o) * cancel f }⟩

variable (j) in
def partition : 𝒢.Partition j := (𝒢.nonempty_partition j).some

end Gluing

end WittVanishing
