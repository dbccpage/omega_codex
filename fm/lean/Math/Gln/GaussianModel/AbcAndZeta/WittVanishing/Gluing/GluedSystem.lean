import Gln.GaussianModel.AbcAndZeta.WittVanishing.Gluing.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial NumberField Real Size Fintype

noncomputable section

namespace WittVanishing.Gluing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) {R : OrderWithModulus F} {a s n : ℕ} (Y : ℕ) {Λ H : ℝ} {x : ι ⊕ δ → F}

inductive Coord : Type
  | total
  | invDenom
  | clearedCoord (o : Option (ι ⊕ 𝒜.J))
  | partitionTerm (j : 𝒜.J) (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex))

instance : Fintype (Coord 𝒜) :=
  have : Finite (Coord 𝒜) := .of_equiv _ (proxy_equiv% (Coord 𝒜))
  .ofFinite _

inductive FractionVar : Type
  | coord (l : Coord 𝒜)
  | extended (l : ExtendedIndex 𝒜)
  | denom

open Coord FractionVar

local notation "P(" I ")" => rename (R := 𝓞 F) (clearedCoord (𝒜 := 𝒜)) (homogenizedDen Y I)

abbrev fractionDen :
    MvPolynomial (Coord 𝒜) (𝓞 F) := X invDenom * X (clearedCoord none) * P(.univ)

variable {𝒜}

open Classical in
def num : Option (FractionVar 𝒜) → MvPolynomial (Coord 𝒜) (𝓞 F)
  | none => fractionDen 𝒜 Y
  | some (coord l) => X l * fractionDen 𝒜 Y
  | some (.extended (.inl l)) => X invDenom * X (clearedCoord l) * P(.univ)
  | some (.extended (.inr i)) => X invDenom * X (clearedCoord none) * P(.erase .univ i)
  | some denom => X (clearedCoord none) * P(.univ)

variable {Y} (𝒢 : Gluing 𝒜 R a s n Y Λ H x) {B : Type} [CommRing B]
    {σ : 𝓞 F →+* B} {z : Coord 𝒜 → B}
include 𝒢

theorem num_mem_smallPolysOver (o : Option (FractionVar 𝒜)) :
    num Y o ∈ smallPolysOver (2 * Y ^ 2 + 3) (R.logHouseBall Λ) _ := by
  have form_mem (I) : P(I) ∈ smallPolysOver (2 * Y ^ 2) (R.logHouseBall Λ) (Coord 𝒜) :=
    rename_mem_smallPolysOver (𝒢.homogenizedDen_mem I) _
  have mul_mem (l l' I) : X l * X l' * P(I) ∈ smallPolysOver (1 + 1 + 2 * Y ^ 2)
    (R.logHouseBall Λ) (Coord 𝒜) :=
    mul_mem_smallPolyValues_add (mul_mem_smallPolyValues_add (X_mem_smallPolysOver l)
      (X_mem_smallPolysOver l')) (form_mem I)
  match o with
  | none | some (.extended (.inl _)) | some (.extended (.inr _)) =>
    exact smallPolyValues_mono (by omega) le_rfl (mul_mem ..)
  | some (coord l) =>
    exact smallPolyValues_mono
      (by omega) le_rfl (mul_mem_smallPolyValues_add (X_mem_smallPolysOver l) (mul_mem ..))
  | some denom =>
    exact smallPolyValues_mono
      (by omega) le_rfl (mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) (form_mem _))

theorem extendedDen_mul_num {y : ι ⊕ 𝒜.J → B}
    (hz : ∀ l, z (clearedCoord (some l)) = y l * z (clearedCoord none)) (i) :
    eval₂ σ y (extendedDen 𝒜 i) * eval₂ σ z (num Y (some (.extended (.inr i)))) = eval₂ σ z
    (fractionDen 𝒜 Y) := by
  classical
  simp only [num, eval₂_mul, eval₂_rename, 𝒢.eval₂_homogenizedDen σ (w := z ∘ clearedCoord) hz,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

def denomExponent : Coord 𝒜 → ℕ
  | total => partitionExponent Y
  | invDenom => 1
  | clearedCoord _ => Y ^ 10
  | partitionTerm _ _ o => ⌈partitionExponent Y + 1 + logQuotientBound Y H o / 𝒢.θ⌉₊

theorem denomExponent_mem : ∀ l, 𝒢.denomExponent l ∈ Set.Ioc 0 (2 * partitionExponent Y)
  | total | invDenom => by grind [denomExponent, partitionExponent]
  | clearedCoord _ => ⟨pow_pos 𝒢.one_lt_size.pos _, by grind [denomExponent, partitionExponent]⟩
  | partitionTerm _ _ o => by
    obtain ⟨lower, upper⟩ := abs_le.1 (𝒢.abs_logQuotientBound_div_le o)
    rw [Set.mem_Ioc, denomExponent, Nat.ceil_pos, Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> linarith

theorem denomExponent_partitionTerm_le {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    𝒢.denomExponent (partitionTerm j f o) ≤
      partitionExponent Y + 1 + logQuotientBound Y H o / 𝒢.θ + 1 :=
  (Nat.ceil_lt_add_one (Nat.ceil_pos.1 (𝒢.denomExponent_mem (partitionTerm j f o)).1).le).le

omit 𝒢 in
abbrev ofAtlas : MvPolynomial (ι ⊕ δ) (𝓞 F) → MvPolynomial (FractionVar 𝒜) (𝓞 F) :=
  rename (.extended ∘ Sum.map .inl .inl)

def chartProduct {j : 𝒜.J} (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex)) : MvPolynomial (FractionVar 𝒜) (𝓞 F) :=
  X denom ^ 𝒢.denomExponent (partitionTerm j f none) * X (coord (partitionTerm j f none)) *
    match o with
    | none => 1
    | some o => X (.extended (.inr (.inr j))) *
        ofAtlas ((𝒜.chartFamily j).multiplier f * o.elim 1 ((𝒜.chartFamily j).coord f))

def relation : Coord 𝒜 → MvPolynomial (FractionVar 𝒜) (𝓞 F)
  | clearedCoord (some (.inr j)) => X (coord total) - X (coord invDenom) ^ partitionExponent Y *
      ∑ f : (𝒜.chartFamily j).ChartIndex, 𝒢.chartProduct f (some none)
  | partitionTerm j f o => X (coord (partitionTerm j f o)) -
      X (coord invDenom) ^ 𝒢.denomExponent (partitionTerm j f o) * 𝒢.chartProduct f o
  | _ => 0

def clearedRel (l : Coord 𝒜) : MvPolynomial (Coord 𝒜) (𝓞 F) :=
  bind₁ (num Y) (homogenize none some (5 * partitionExponent Y) (𝒢.relation l))

abbrev gluedSystem : PolynomialSystem F (Coord 𝒜) where
  n := n
  s := s
  k := Y ^ 15
  g := n * Y ^ 2 + 1
  denomExponent := 𝒢.denomExponent
  u := total
  relation
    | total => X total - 1 - fractionDen 𝒜 Y
    | l => 𝒢.clearedRel l
  denomExponent_mem l :=
    have two_mul_le : 2 * partitionExponent Y ≤ Y ^ 15 := by
      rify [partitionExponent]
      exact 𝒢.magnitudes.le_monomial
    (𝒢.denomExponent_mem l).imp_right (·.trans two_mul_le)
  g_pos := Nat.succ_pos _
  mul_lt := by
    show (n * Y ^ 2 + 1) * partitionExponent Y + 1 ≤ Y ^ 15
    rify [partitionExponent]
    exact 𝒢.magnitudes.le_monomial

omit [NumberField F] 𝒢 in
theorem card_coord_le : card (Coord 𝒜) ≤ 𝒜.width + 1 := by
  rw [card_eq_nat_card, ← Nat.card_congr (proxy_equiv% (Coord 𝒜))]
  simp +arith [Nat.card_sigma, Nat.card_congr (Equiv.sigmaEquivProd ..), Finite.card_option,
    Atlas.width, ChartFamily.width, Finset.sum_add_distrib]

theorem relation_mem_smallPolysOver (l : Coord 𝒜) :
    𝒢.relation l ∈ smallPolysOver (5 * partitionExponent Y) (R.logHouseBall Λ) _ := by
  let P (g : ℕ) := smallPolysOver g (R.logHouseBall Λ) (FractionVar 𝒜)
  let c := partitionExponent Y
  let d := 2 * c + 1 + (1 + (Y + Y))
  have power_mem (i l) : X i ^ 𝒢.denomExponent l ∈ P (2 * c) :=
    smallPolysOver_mono (by simpa using (𝒢.denomExponent_mem l).2) subset_rfl
      (pow_mem_smallPolyValues_mul (X_mem_smallPolysOver _) _)
  have product_mem {j} (f : (𝒜.chartFamily j).ChartIndex) (o) : 𝒢.chartProduct f o ∈ P d := by
    refine mul_mem_smallPolyValues_add
      (mul_mem_smallPolyValues_add (power_mem ..) (X_mem_smallPolysOver _)) ?_
    match o with
    | none => exact one_mem_smallPolyValues
    | some o =>
      exact mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) <| rename_mem_smallPolysOver
        (mul_mem_smallPolyValues_add (𝒢.size.mult j f) (𝒢.coord_mem_smallPolysOver f o)) _
  have sub_mem (l) {Q m} (hm : m ≤ Y) (hQ : Q ∈ P (d + m)) :
      X (coord l) - X (coord invDenom) ^ 𝒢.denomExponent l * Q ∈ P (5 * c) :=
    smallPolysOver_mono (by lia [𝒢.le_partitionExponent]) subset_rfl <|
      sub_mem_smallPolyValues_succ
        (smallPolysOver_mono (by omega) subset_rfl (X_mem_smallPolysOver _))
        (mul_mem_smallPolyValues_add (power_mem ..) hQ)
  fun_cases relation
  · exact sub_mem total (𝒢.card_chartIndex_le _)
      (sum_mem_smallPolyValues_add_card fun f _ ↦ product_mem f _)
  · exact sub_mem _ Y.zero_le (product_mem ..)
  · exact zero_mem_smallPolyValues

theorem eval₂_clearedRel {w : FractionVar 𝒜 → B}
    (hw : ∀ i, eval₂ σ z (num Y (some i)) = w i * eval₂ σ z (fractionDen 𝒜 Y)) (l) :
    eval₂ σ z (𝒢.clearedRel l) = eval₂ σ z (fractionDen 𝒜 Y) ^ (5 * partitionExponent Y) * eval₂ σ w
    (𝒢.relation l) :=
  (eval₂Hom_bind₁ ..).trans <| eval₂_homogenize
    (totalDegree_le_of_mem_smallPolysOver (𝒢.relation_mem_smallPolysOver l)) σ hw

def numeratorValue : Coord 𝒜 → 𝓞 F
  | total => 𝒢.denomBase ^ partitionExponent Y + 𝒢.integralDenProduct
  | invDenom => 1
  | clearedCoord o => 𝒢.projectiveCoord o
  | partitionTerm j f o => (𝒢.partition j).term f o

def value : FractionVar 𝒜 → F
  | coord l => (𝒢.denomBase : F)⁻¹ ^ 𝒢.denomExponent l * 𝒢.numeratorValue l
  | .extended l => 𝒢.extendedPoint l
  | denom => 𝒢.denomBase

local notation "z" => value 𝒢 ∘ coord

theorem numeratorValue_mem :
    ∀ l, 𝒢.numeratorValue l ∈ R.logHouseBall (𝒢.denomExponent l * 𝒢.θ + 1)
  | total => pow_add_mem_logHouseBall 𝒢.integralDenProduct_mem
  | invDenom => R.one_mem_logHouseBall (by positivity)
  | clearedCoord o => by
    refine R.logHouseBall_mono ?_ (𝒢.projectiveCoord_mem o)
    grw [denomExponent, Nat.cast_pow, ← 𝒢.θ_mem.1, ← zero_le_one, add_zero]
    exact 𝒢.magnitudes.le_monomial
  | partitionTerm j f o => by
    have le_exponent : (partitionExponent Y + 1) * 𝒢.θ + logQuotientBound Y H o ≤
        𝒢.denomExponent (partitionTerm j f o) * 𝒢.θ := by
      grw [← div_le_iff₀ 𝒢.θ_pos, add_div, mul_div_cancel_right₀ _ 𝒢.θ_pos.ne']
      exact Nat.le_ceil _
    exact R.logHouseBall_mono (by linarith [𝒢.one_le_θ]) ((𝒢.partition j).mem f o)

theorem denomBase_ne_zero : (𝒢.denomBase : F) ≠ 0 :=
  mod_cast fun zero ↦ by simpa [θ, zero] using 𝒢.θ_pos

theorem pow_mul_value (l) :
    (𝒢.denomBase : F) ^ 𝒢.denomExponent l * 𝒢.value (coord l) = 𝒢.numeratorValue l := by
  simp [value, 𝒢.denomBase_ne_zero]

theorem value_point (l) :
    (z) (clearedCoord (some l)) = (𝒢.extendedPoint ∘ .inl) l * (z) (clearedCoord none) := by
  simp only [value, numeratorValue, denomExponent, projectiveCoord_some, Function.comp]
  ring

theorem aeval_fractionDen :
    aeval z (fractionDen 𝒜 Y) =
    (𝒢.denomBase : F)⁻¹ ^ partitionExponent Y * 𝒢.integralDenProduct := by
  simp only [coe_integralDenProduct, aeval_def, eval₂_mul, eval₂_X, eval₂_rename,
    𝒢.eval₂_homogenizedDen _ (w := (z) ∘ clearedCoord) 𝒢.value_point]
  simp only [value, numeratorValue, denomExponent, Function.comp, partitionExponent, map_one]
  ring

theorem aeval_num : ∀ i, aeval z (num Y (some i)) = 𝒢.value i * aeval z (fractionDen 𝒜 Y)
  | coord l => by rw [num, map_mul, aeval_X, Function.comp]
  | .extended (.inl l) => by
    have coord_eq : (z) (clearedCoord (some l)) =
        𝒢.value (.extended (.inl l)) * (z) (clearedCoord none) :=
      𝒢.value_point l
    simp only [num, map_mul, aeval_X, coord_eq]
    ring
  | .extended (.inr i) => by
    let d := aeval (𝒢.extendedPoint ∘ .inl) (extendedDen 𝒜 i)
    set N := aeval z (num Y (some (.extended (.inr i))))
    have inverse : d * 𝒢.value (.extended (.inr i)) = 1 := 𝒢.extendedDen_mul_ratio i
    have D_eq : d * N = aeval z (fractionDen 𝒜 Y) := 𝒢.extendedDen_mul_num 𝒢.value_point i
    linear_combination 𝒢.value (.extended (.inr i)) * D_eq - N * inverse
  | denom => by
    have inverse : 𝒢.value denom * (z) invDenom = 1 := by
      simpa [numeratorValue, denomExponent] using! 𝒢.pow_mul_value invDenom
    simp only [num, map_mul, aeval_X, ← mul_assoc, inverse, one_mul]

theorem aeval_relation_eq_zero (l) : aeval 𝒢.value (𝒢.relation l) = 0 := by
  have point_eq : 𝒢.value ∘ .extended ∘ Sum.map .inl .inl = x := by
    ext (_ | _) <;> rfl
  have atlas_eq (φ) : aeval 𝒢.value (ofAtlas φ) = aeval x φ := by rw [aeval_rename, point_eq]
  have product_eq {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
      aeval 𝒢.value (𝒢.chartProduct f o) = (𝒢.partition j).term f o := by
    have t_eq : 𝒢.value denom = 𝒢.denomBase := rfl
    simp only [chartProduct, map_mul, map_pow, aeval_X, t_eq, pow_mul_value]
    cases o with
    | none => simp [numeratorValue]
    | some o => simpa only [map_mul, atlas_eq, aeval_X] using! (𝒢.partition j).mul_eq f o
  fun_cases relation <;> simp [product_eq, value, numeratorValue, denomExponent, Partition.sum_eq]

theorem isSolution_gluedSystem :
    𝒢.gluedSystem.IsSolution R.toSubring 𝒢.denomBase Λ 𝒢.integralDenProduct z where
  relation_mem l := by
    have size_le : 2 * (5 * partitionExponent Y) * (2 * Y ^ 2 + 3 + 1) ≤ Y ^ 15 := by
      rify [partitionExponent]
      exact 𝒢.magnitudes.le_monomial
    let P (g : ℕ) := smallPolysOver g (R.logHouseBall Λ) (Coord 𝒜)
    have cleared_mem (l) :
        𝒢.clearedRel l ∈ P (2 * (5 * partitionExponent Y) * (2 * Y ^ 2 + 3 + 1)) :=
      have homogenized_mem : homogenize none some (5 * partitionExponent Y) (𝒢.relation l) ∈
          smallPolysOver (2 * (5 * partitionExponent Y)) (R.logHouseBall Λ) _ :=
        homogenize_mem_smallPolysOver (𝒢.relation_mem_smallPolysOver l) _ _
      bind₁_mem_smallPolysOver homogenized_mem (by omega) 𝒢.num_mem_smallPolysOver
    refine smallPolysOver_mono size_le subset_rfl ?_
    match l with
    | total =>
      have sub_mem : X total - 1 ∈ P (2 * Y ^ 2 + 3) := smallPolysOver_mono (by omega) subset_rfl
        (sub_mem_smallPolyValues_succ (X_mem_smallPolysOver _) one_mem_smallPolyValues)
      have total_mem : X total - 1 - fractionDen 𝒜 Y ∈ P (2 * Y ^ 2 + 3 + 1) :=
        sub_mem_smallPolyValues_succ sub_mem (𝒢.num_mem_smallPolysOver none)
      exact smallPolysOver_mono (Nat.le_mul_of_pos_left _ (by simp [partitionExponent])) subset_rfl
        total_mem
    | invDenom | clearedCoord _ | partitionTerm .. => exact cleared_mem _
  numerator l := ⟨_, 𝒢.numeratorValue_mem l, 𝒢.pow_mul_value l⟩
  aeval_relation l := by
    have cleared_eq (l) : aeval z (𝒢.clearedRel l) = 0 :=
      (𝒢.eval₂_clearedRel 𝒢.aeval_num l).trans (mul_eq_zero_of_right _ (𝒢.aeval_relation_eq_zero l))
    match l with
    | total =>
      have total_eq : (z) total = 1 + aeval z (fractionDen 𝒜 Y) := by
        simp [aeval_fractionDen, value, numeratorValue, denomExponent, mul_add,
          𝒢.denomBase_ne_zero, -map_mul]
      show aeval z (X total - 1 - fractionDen 𝒜 Y) = 0
      rw [map_sub, map_sub, aeval_X, map_one, total_eq]
      ring
    | invDenom | clearedCoord _ | partitionTerm .. => exact cleared_eq _
  mem_ball := 𝒢.integralDenProduct_mem
  mul_u := by simpa [numeratorValue] using! 𝒢.pow_mul_value total

theorem hasVanishingChain : ∀ N, 𝒢.gluedSystem.HasVanishingChain N :=
  have tubes : SystemsHaveVanishingChains R.toSubring a s n
      (Y ^ 15) Λ 𝒢.integralDenProduct 𝒢.denomBase :=
    𝒢.exists_log_mem_and_systemsHaveVanishingChains.choose_spec.2
  tubes (Coord 𝒜) 𝒢.gluedSystem (by grw [card_coord_le, 𝒢.size.width_le]) rfl rfl rfl z
    𝒢.isSolution_gluedSystem

end WittVanishing.Gluing
