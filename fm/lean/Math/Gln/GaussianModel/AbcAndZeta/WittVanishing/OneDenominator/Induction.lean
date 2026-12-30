import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetElimination.Line
import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.ClearingDenominators
import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.IntegralDependence
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet NumberField Finset
open Subalgebra (part mem_part part_le part_sup part_mono coeffIdeal mem_coeffIdeal part_coeffIdeal_le)
open scoped Pointwise

attribute [local instance] gradedMonoid_weightLE

noncomputable section

namespace WittVanishing.PolynomialSystem

variable {F ι : Type} [Field F] [NumberField F] {D : PolynomialSystem F ι} [Fintype ι]
  {R : Subring (𝓞 F)} (S : ScaledSolution D R) {i j : ℕ}

namespace ScaledSolution

abbrev gridSide : ℕ := S.errorRatio ^ (4 * D.n)

theorem lt_gridSide : 3 * (D.n * (D.k * S.errorRatio) + 2) ^ (D.n + 1) < S.gridSide := by
  have le_size := S.thousand_le_errorRatio
  set x := D.n * (D.k * S.errorRatio) + 2 with x_eq
  have base_le : 5 * x ≤ S.errorRatio ^ 2 := by nlinarith [S.mul_degree_le_errorRatio]
  calc 3 * x ^ (D.n + 1) < 5 * x ^ (D.n + 1) := by gcongr; norm_num
    _ ≤ (S.errorRatio ^ 2) ^ (D.n + 1) := by
      grw [← base_le, mul_pow, ← Nat.le_self_pow (by omega) 5]
    _ ≤ S.gridSide := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by linarith [S.depth_pos])

theorem gridSide_le : S.gridSide ≤ S.Q :=
  have le_card : D.n ≤ Fintype.card (WittIndex D.depth) :=
    D.card_wittIndex ▸ Nat.le_mul_of_pos_left _ (by positivity [Fintype.card_pos_iff.2 ⟨D.u⟩])
  S.errorRatio_pow_le (by omega)

end ScaledSolution

variable [DecidableEq ι]

structure SolutionWithLevels (corner : S.Corner) extends SpecializedSolution S,
    DualityLevels S.toJetScales corner S.solutionPoint where
  reductionNumber_le : toSpecializedSolution.reductionNumber ≤ unit

namespace SolutionWithLevels

open SpecializedSolution

variable {S} {corner : S.Corner} (Y : SolutionWithLevels S corner)

local notation "𝔟" => Fintype.card (WittIndex (depth D))

def graphOrder : ℕ := 6 * D.k * 𝔟 * Y.unit

def exponent (i : ℕ) : ℕ := D.exponentRatio ^ i * (2 * Y.graphOrder)

local notation "m" => exponent Y

theorem two_mul_le_exponent (i : ℕ) : 2 * Y.graphOrder ≤ m i :=
  Nat.le_mul_of_pos_left _ (by positivity)

local notation "M" => exponent Y (s D + 1)

omit [DecidableEq ι] in
variable (S) in
theorem pow_mul_le_N : (D.exponentRatio ^ (D.s + 2) * 𝔟 : ℕ) ≤ S.N :=
  (le_div_iff₀ (by positivity)).2 (mod_cast by linarith [S.le_errorRatio])

theorem exists_exponent_eq (hi : i ≤ D.s) : ∃ f, M = m i * D.generatorDegree + f := by
  have degree_le : D.generatorDegree ≤ D.exponentRatio := by
    lia [S.two_mul_le_formDegree, D.mul_lt]
  refine Nat.exists_eq_add_of_le <| calc m i * D.generatorDegree
    _ ≤ m D.s * D.exponentRatio := by
      grw [degree_le, exponent, exponent, Nat.pow_le_pow_right (by lia) hi]
    _ = M := by rw [exponent, mul_right_comm, ← pow_succ, exponent]

theorem part_le_lowDegree (I : Ideal Y.formRing) : part I M ≤ Y.toDualityLevels.lowDegree := by
  refine (part_le I).trans (normalizedWeightLE_mono (fun c ↦ (D.weight_mem_Icc c).1) ?_)
  set E := D.exponentRatio
  have degree_le := calc M + 𝔟 * Y.unit
    _ ≤ M + E ^ (D.s + 1) * (𝔟 * Y.unit) := by grw [← Nat.le_mul_of_pos_left _ (by positivity)]
    _ = E ^ (D.s + 1) * (12 * D.k + 1) * 𝔟 * Y.unit := by
        rw [exponent, graphOrder]
        ring
    _ ≤ E ^ (D.s + 2) * 𝔟 * Y.unit := by
        grw [pow_succ E (D.s + 1), show 12 * D.k + 1 ≤ E by lia [S.two_mul_le_formDegree]]
  grw [sub_mul, ← pow_mul_le_N S, le_sub_iff_add_le]
  exact mod_cast degree_le

omit [DecidableEq ι] in
theorem card_mul_mem : (Fintype.card ι * 3 : ℝ) ∈ Set.Icc 0 S.N := by
  have le := calc Fintype.card ι * 3
    _ ≤ D.exponentRatio := by lia [S.card_le, S.two_mul_le_formDegree]
    _ ≤ D.exponentRatio ^ (D.s + 2) := Nat.le_self_pow (by omega) _
    _ ≤ D.exponentRatio ^ (D.s + 2) * 𝔟 :=
        Nat.le_mul_of_pos_right _ (@Fintype.card_pos _ _ S.nonempty_wittIndex)
  exact ⟨by positivity, (pow_mul_le_N S).trans' (mod_cast le)⟩

theorem padicEval_eq_zero_of_line (b y l) {G}
    (degree : G ∈ normalizedWeightLE Y.prime.p _ D.depth 1 (S.N * Y.unit))
    (order : ∀ a < S.gridSide,
    G ∈ vanishingOrderGE (.ofPadicInt Y.prime.p _ ∘ D.graphPoint _ b (Function.update y l a))
      (normalizedWeight Y.prime.p) (2 * Y.unit)) :
      padicEval Y.ConstantField _ (D.graphPoint _ b y) G = 0 := by
  let e := D.k * S.errorRatio
  have le_mul : D.k * (S.N * Y.unit) ≤ e * Y.unit := by
    grw [Nat.cast_mul, mul_assoc, JetScales.N, div_le_self (by positivity) (by norm_num)]
  have weight_le : G ∈ normalizedWeightLE _ _ D.depth (fun _ ↦ D.k) (e * Y.unit) :=
    weightLE_mono le_mul
      (normalizedWeightLE_le_normalizedWeightLE_mul D.k.cast_nonneg (by simp) degree)
  have e_pos : 0 < e := mul_pos D.k_pos (by linarith [S.thousand_le_errorRatio])
  have degree_le (c) : (Y.wittGraph b c).totalDegree ≤ D.k :=
    (Finset.sup_mono (support_map_subset ..)).trans (S.degree_le b c)
  rw [padicEval, ofPadicInt_graphPoint]
  refine eval_eq_zero_of_vanishingOrderGE_on_line S.depth_pos e_pos (mod_cast Y.unit_pos)
    S.lt_gridSide (S.gridSide_le.trans Y.Q_le_prime) degree_le weight_le (l := l) fun a ha ↦ ?_
  simpa only [ofPadicInt_graphPoint, Function.comp_update, map_natCast] using order a ha

local notation "𝔤[" b ", " i "]" => graphIdeal (toSpecializedSolution Y) b i (graphOrder Y)

theorem part_graphIdeal_le (b y) :
    part 𝔤[b, i] M ≤ orderGEAt _ (D.graphPoint _ b y) (D.activeBlocks i)
      ((#(D.activeBlocks i) * (Fintype.card ι * 3) + 2 * 𝔟) * Y.unit) := by
  have order_le : ((#(D.activeBlocks i) * (Fintype.card ι * 3) + 2 * 𝔟) * Y.unit : ℝ) ≤
      Y.graphOrder := mod_cast by
    grw [graphOrder, card_le_univ, S.card_le]
    exact Nat.mul_le_mul_right _ (by nlinarith [D.k_pos])
  have weight_eq :
      (D.activeBlocks i : Set (WittIndex D.depth)).indicator (normalizedWeight Y.prime.p) =
      WittJet.coordWeight Y.prime.p _ (Y.activeWeight i) :=
    funext fun β ↦ by by_cases β.1 ∈ D.activeCoords i <;> simp [WittJet.coordWeight, baseWeight, *]
  rw [orderGEAt, ofPadicInt_graphPoint, weight_eq]
  exact part_coeffIdeal_le.trans (iInf_le_of_le _ (vanishingOrderGE_anti (by simpa using order_le)))

theorem distributionsAt_le_of_grid (b) {T U}
    (heavy : (S.window corner Y.stage).weightGE 1 S.N ≤ U)
    (grid : ∀ a : ι → Fin S.gridSide, (S.window corner Y.stage).distributionsAt
      (D.graphPoint _ b fun l ↦ (a l : ℕ)) T (Fintype.card ι * 3) ≤ U) :
    (S.window corner Y.stage).distributionsAt Y.solutionPoint T 0 ≤ U := by
  let θ (s : Finset ι) : ℝ := (Fintype.card ι - #s) * 3
  suffices ∀ s (y : ι → ℤ_[Y.prime.p]), (∀ l ∉ s, ∃ a : Fin S.gridSide, y l = (a : ℕ)) →
      (S.window corner Y.stage).distributionsAt (D.graphPoint _ b y) T (θ s) ≤ U by
    simpa [θ, Y.graphPoint_base b] using this univ Y.specialization
  intro s y hy
  induction s using Finset.induction generalizing y with
  | empty =>
    choose a eq using (hy · (notMem_empty _))
    simpa [θ, funext eq] using grid a
  | insert l s hl ih =>
    have order_eq : θ (insert l s) + 2 + 1 = θ s := by
      simp only [θ, card_insert_of_notMem hl, Nat.cast_succ]
      ring
    have line (a : Fin S.gridSide) := ih (Function.update y l (a : ℕ)) fun l' hl' ↦ by
      obtain rfl | ne := eq_or_ne l' l
      · exact ⟨a, by simp⟩
      · simpa [ne] using hy l' (by simp [*])
    rw [← order_eq] at line
    refine Y.jetDuality.distributionsAt_le (fun G degree order ↦ ?_) heavy line
    exact Y.padicEval_eq_zero_of_line b _ l degree fun a ha ↦ order ⟨a, ha⟩

abbrev IsNegligibleInRound (i j : ℕ) (I : ∀ Y : SolutionWithLevels S corner, Ideal Y.formRing) :
    Prop :=
  DualityLevels.IsNegligible toDualityLevels (D.activeBlocks i) j fun Y ↦ part (I Y)
    (Y.exponent (D.s + 1))

variable (windows : ∀ᶠ k in FiltrationCone.stageUltrafilter F,
  ∃ Y : SolutionWithLevels S corner, Y.stage = k)

include windows in
theorem isNegligibleInRound_graphIdeal (b) (hj : 2 * 𝔟 < j) :
    IsNegligibleInRound i j fun Y : SolutionWithLevels S corner ↦
      Y.graphIdeal b i Y.graphOrder := by
  let P := S.window corner
  let 𝒦 (Y : SolutionWithLevels S corner) :=
    part (Y.graphIdeal b i Y.graphOrder) (Y.exponent (D.s + 1))
  let Kills (U) := DualityLevels.SmallHeightAnnihilator toDualityLevels S.baseError U 𝒦
  have low (Y) : 𝒦 Y ≤ Y.toDualityLevels.lowDegree := Y.part_le_lowDegree _
  have heavy : Kills fun k ↦ (P k).weightGE 1 S.N :=
    .mono (.weightGE JetScales.N_mem (τ := 1) le_rfl) le_rfl fun Y ↦ le_inf (low Y) (low Y)
  have lower : IsLowerSet (D.activeBlocks i : Set (WittIndex D.depth)) := by
    rintro _ _ ⟨⟩
    simp
  have grid (a : ι → Fin S.gridSide) : Kills fun k ↦ (P k).distributionsAt
      (D.graphPoint k.2 b fun l ↦ (a l : ℕ)) (D.activeBlocks i) (Fintype.card ι * 3) :=
    have small := hasPoleOrderLE_graphPoint b fun l ↦ (a l).2.trans_le S.gridSide_le
    .mono (.distributionsAt card_mul_mem lower small) le_rfl
      fun Y ↦ le_inf (Y.part_graphIdeal_le b _) (low Y)
  obtain ⟨U, kills, heavy_le, grid_le⟩ := heavy.exists_ge grid univ
  have few : Fintype.card (ι → Fin S.gridSide) < S.errorRatio ^ j := by
    simpa [← pow_mul] using
      Nat.pow_lt_pow_right (by linarith [S.thousand_le_errorRatio]) (by lia [D.card_wittIndex])
  refine ⟨U, kills.mono (Nat.mul_le_mul_right _ few) fun _ ↦ le_rfl, windows.mono ?_⟩
  rintro _ ⟨Y, rfl⟩
  rw [MetricLattice.relVal_eq_zero_iff.2
    (Y.distributionsAt_le_of_grid b (heavy_le _) (grid_le · (mem_univ _) _)), mul_zero]
  positivity

local notation "β" => formDegree D
local notation "τ" => infinityForm (toSpecializedSolution Y)
local notation "υ" => uBarForm (toSpecializedSolution Y) ^ PolynomialSystem.g D
local notation "𝔳" => clearedIdeal (toSpecializedSolution Y)

abbrev infinityIdeal (i : ℕ) : ℝ → Ideal Y.formRing :=
  coeffIdeal (normalizedWeightLE Y.prime.p _ _ ((D.activeCoords i).indicator D.weight))
    (Nat.castAddMonoidHom ℝ)
    fun _ ↦ normalizedWeightLE_mono (Set.indicator_le_self' fun _ _ ↦ Nat.cast_nonneg _) le_rfl

local notation "𝔭" => infinityIdeal Y

abbrev powerIdeal (i : ℕ) : Ideal Y.formRing := (.span {Y.clearingFactor} * 𝔳 i) ^ m i

local notation "𝔫" => powerIdeal Y

theorem powerIdeal_zero_le : 𝔫 0 ≤ 𝔤[true, 0] ⊔ 𝔤[false, 0] := by
  grw [powerIdeal, Ideal.mul_le_right, exponent, pow_zero, one_mul, show 𝔳 0 = _ from iSup_bool_eq,
    two_mul, Ideal.sup_pow_add_le_pow_sup_pow, Submodule.graded_pow_le, Submodule.graded_pow_le,
    nsmul_one]

local notation "a[" i "]" => 32 * β * exponent Y i

theorem exponent_succ (i : ℕ) : m (i + 1) = a[i] + 3 * m i := by
  simp only [exponent]
  ring

local notation "γ[" i "]" => (g D * c D * a[i] - graphOrder Y : ℝ)

abbrev liouvilleIdeal (i : ℕ) : Ideal Y.formRing :=
  (𝔫 i ⊔ 𝔭 i (γ[i] - M)) ⊓ (𝔫 i ⊔ .span {υ} ^ a[i])

variable (D) in
abbrev slopeOrder (i : ℕ) : ℕ := 32 * β * (D.exponentRatio ^ i * (12 * D.k * 𝔟)) * D.g

theorem part_liouvilleIdeal_le_weightLE : part (Y.liouvilleIdeal i) M ≤
    part (𝔫 i) M ⊔ normalizedWeightLE Y.prime.p _ _ (D.activePoleWeight i ·)
      ((slopeOrder D i * D.activePoleWeight i (0, D.u) - 5 * 𝔟) * Y.unit) := by
  have weight_le := calc γ[i] / D.k
    _ = (slopeOrder D i * (D.c / D.k) - 6 * 𝔟) * Y.unit := by
        have k_pos := D.k_pos
        push_cast [exponent, graphOrder]
        field
    _ ≤ (slopeOrder D i * D.activePoleWeight i (0, D.u) - 5 * 𝔟) * Y.unit := by
        push_cast [activePoleWeight_u]
        gcongr
        norm_num
  refine le_trans ?_ (sup_le_sup_left (weightLE_mono weight_le) _)
  grw [liouvilleIdeal, inf_le_left, part_sup, part_coeffIdeal_le, Nat.coe_castAddMonoidHom,
    sub_add_cancel, div_eq_inv_mul _ (D.k : ℝ),
    normalizedWeightLE_le_normalizedWeightLE_mul (inv_nonneg.2 D.k.cast_nonneg)]
  intro c
  by_cases c ∈ D.activeCoords i <;> simp [activePoleWeight, weight, div_eq_inv_mul, *]

theorem part_liouvilleIdeal_le_orderGEAt : part (Y.liouvilleIdeal i) M ≤
    part (𝔫 i) M ⊔ orderGEAt _ 0 {S.firstWittCoord (0, D.u)} (slopeOrder D i * Y.unit) := by
  let 𝔲 : ℝ → Ideal Y.formRing :=
    coeffIdeal (orderGEAt _ 0 {S.firstWittCoord (0, D.u)}) 0 fun _ _ _ ↦
      mem_vanishingOrderGE_zero (Set.indicator_nonneg fun v _ ↦ (normalizedWeight_pos v).le)
  have mem : Y.uBarForm ∈ 𝔲 1 := mem_coeffIdeal rfl (by simpa using Y.uBar_mem_orderGEAt)
  have order_eq : a[i] • D.g • (1 : ℝ) = slopeOrder D i * Y.unit := by
    push_cast [nsmul_eq_mul, exponent, graphOrder]
    ring
  have power_le := calc .span {υ} ^ a[i]
    _ ≤ 𝔲 (D.g • 1) ^ a[i] := by
        grw [(Ideal.span_singleton_le_iff_mem _).2 (SetLike.pow_mem_graded D.g mem)]
    _ ≤ 𝔲 (a[i] • D.g • 1) := Submodule.graded_pow_le ..
    _ = 𝔲 (slopeOrder D i * Y.unit) := by rw [order_eq]
  calc part (Y.liouvilleIdeal i) M
      ≤ part (𝔫 i ⊔ 𝔲 (slopeOrder D i * Y.unit)) M := by
        grw [liouvilleIdeal, inf_le_right, power_le]
    _ = part (𝔫 i) M ⊔ part (𝔲 (slopeOrder D i * Y.unit)) M := part_sup
    _ ≤ part (𝔫 i) M ⊔ orderGEAt _ 0 {S.firstWittCoord (0, D.u)} (slopeOrder D i * Y.unit) :=
        sup_le_sup_left (part_coeffIdeal_le.trans (by simp)) _

omit [DecidableEq ι] in
variable (S) in
theorem slopeOrder_bounds (hi : i < D.s) : slopeOrder D i ≤ S.N ∧
    (5 * 𝔟 : ℝ) ≤ slopeOrder D i * D.activePoleWeight i (0, D.u) := by
  have ⟨n_pos, k_pos⟩ := And.intro S.depth_pos D.k_pos
  set E := D.exponentRatio
  constructor
  ·
    have le_ratio : 12 * D.k * D.k ≤ E := by
      lia [Nat.le_mul_of_pos_left (2 * D.k ^ 2) (mul_pos n_pos k_pos)]
    grw [← pow_mul_le_N S, Nat.cast_le]
    calc slopeOrder D i
      _ ≤ E * (E ^ D.s * (12 * D.k * 𝔟)) * D.k := by
          grw [slopeOrder, D.g_le, le_self_add (a := 32 * β), Nat.pow_le_pow_right (by lia) hi.le]
      _ = E ^ (D.s + 1) * (12 * D.k * D.k) * 𝔟 := by ring
      _ ≤ E ^ (D.s + 2) * 𝔟 := by grw [le_ratio, ← pow_succ]
  ·
    have le := calc 5 * 𝔟 * D.k
      _ ≤ 32 * β * E ^ i * D.g * D.c * (12 * D.k * 𝔟) :=
          le_mul_of_one_le_of_le (Nat.succ_le_of_lt (by positivity [D.g_pos, D.c_pos])) (by lia)
      _ = slopeOrder D i * D.c := by ring
    push_cast [activePoleWeight_u, ← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).2 (mod_cast le)

variable {Y} (hi : i < D.s)
include hi

theorem mem_sup_of_mem_forms {f : ℕ} {g} (hg : g ∈ Y.formRing.forms f) :
    g ∈ 𝔭 i (D.k * Y.graphOrder - f) ⊔ 𝔤[false, i + 1] := by
  obtain ⟨P, eq : .single f P = g.1⟩ := hg
  have pole : P ∈ Y.poleLE f := part_le (⊤ : Ideal Y.formRing) (mem_part eq trivial)
  obtain ⟨P₁, ⟨degree, pole₁⟩, P₂, ⟨order, pole₂⟩, rfl⟩ :=
    Submodule.mem_sup.1 (Y.mem_sup_orderAlongGraph hi Y.graphOrder pole)
  have weight_le (c) :
      (D.activeCoords i).indicator D.weight c ≤ D.k * (D.activeCoords i).indicator 1 c := by
    by_cases c ∈ D.activeCoords i <;> simp [(D.weight_mem_Icc c).2, *]
  have at_infinity : Y.form f pole₁ ∈ 𝔭 i (D.k * Y.graphOrder - f) := mem_coeffIdeal rfl <| by
    simpa using normalizedWeightLE_le_normalizedWeightLE_mul D.k.cast_nonneg weight_le degree
  have on_diagonal : Y.form f pole₂ ∈ 𝔤[false, i + 1] := mem_coeffIdeal rfl (by simpa)
  exact Submodule.mem_sup.2 ⟨_, at_infinity, _, on_diagonal, Subtype.ext (by simp [form, ← eq])⟩

theorem span_mul_inf_le {f A : ℕ} {g} (hg : g ∈ Y.formRing.forms f)
    (weight_le : M - f - A + D.k * Y.graphOrder ≤ γ[i]) :
    .span {g} * (.span {τ} ^ A ⊓ (𝔫 i ⊔ .span {υ} ^ a[i])) ≤
      Y.liouvilleIdeal i ⊔ 𝔤[false, i + 1] := by
  set Q := .span {τ} ^ A ⊓ (𝔫 i ⊔ .span {υ} ^ a[i])
  let r : ℝ := D.k * Y.graphOrder - f
  have order_one : .span {τ} ≤ 𝔭 i (-1) := (Ideal.span_singleton_le_iff_mem _).2 <|
    mem_coeffIdeal rfl (by simpa using SetLike.one_mem_graded _)
  have at_infinity := calc 𝔭 i r * Q
    _ ≤ 𝔭 i r * 𝔭 i (A • -1) := by
      grw [show Q ≤ _ from inf_le_left, order_one, Submodule.graded_pow_le]
    _ ≤ 𝔭 i (r + A • -1) := Ideal.mul_le.2 fun _ hf _ ↦ SetLike.mul_mem_graded hf
    _ ≤ 𝔭 i (γ[i] - M) :=
      Subalgebra.coeffIdeal_mono (fun _ _ ↦ weightLE_mono) (by linarith [nsmul_eq_mul A (-1 : ℝ)])
  calc .span {g} * Q ≤ 𝔭 i r * Q ⊔ 𝔤[false, i + 1] * Q := by
        grw [(Ideal.span_singleton_le_iff_mem _).2 (mem_sup_of_mem_forms hi hg), Ideal.sup_mul]
    _ ≤ _ := sup_le_sup
        (le_inf (le_sup_of_le_right at_infinity) (Ideal.mul_le_right.trans inf_le_right))
        Ideal.mul_le_left

omit hi in
theorem part_powerIdeal_le {f e : ℕ} (eq : e = m (i + 1) * D.generatorDegree + f) {J}
    (mul_le : ∀ y ∈ Y.formRing.forms f, .span {y} * 𝔫 (i + 1) ≤ J) :
    part (𝔫 (i + 1)) e ≤ part J e := by
  rw [eq, show 𝔫 (i + 1) = .span _ ^ _ from congrArg (· ^ _) (Ideal.span_mul_span ..)] at *
  refine Subalgebra.part_span_pow_le ?_ mul_le
  rintro _ ⟨_, rfl, y, hy, rfl⟩
  exact Y.clearingFactor_mul_mem_forms hy.1

theorem part_powerIdeal_succ_le :
    part (𝔫 (i + 1)) M ≤ part (Y.liouvilleIdeal i ⊔ 𝔤[false, i + 1]) M := by
  obtain ⟨f, M_eq⟩ := Y.exists_exponent_eq hi
  refine part_powerIdeal_le M_eq fun y hy ↦ ?_
  let δ := Y.denForm ^ (D.n * D.k)
  let A := 4 * (3 * β) * (a[i] + 3 * m i) + a[i]
  let Q : Ideal Y.formRing := .span {τ} ^ A ⊓ (𝔫 i ⊔ .span {υ} ^ a[i])
  have order_le : 2 * Y.graphOrder ≤ m i := Y.two_mul_le_exponent i
  have cleared : 𝔫 (i + 1) ≤ 𝔫 i ⊔ .span {δ} ^ (3 * a[i]) * Q := by
    rw [powerIdeal, exponent_succ]
    have large : Y.reductionNumber ≤ m i := by
      grw [Y.reductionNumber_le, ← order_le, graphOrder, ← mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by positivity [D.k_pos, S.nonempty_wittIndex])
    exact Ideal.pow_le_of_reduction Y.infinityForm_pow_le_sup Y.span_mul_clearedIdeal_le
      ((le_sup (mem_range.2 hi)).trans large)
  let f' := f + 3 * a[i] * β
  have degree : y * δ ^ (3 * a[i]) ∈ Y.formRing.forms f' :=
    SetLike.mul_mem_graded hy (SetLike.pow_mem_graded _ Y.denForm_pow_mem_forms)
  have weight_eq : (M - f' - A : ℝ) = (D.g * D.c - 1) * a[i] + 3 * m i * (3 * β + D.g * D.c) := by
    push_cast [M_eq, Y.exponent_succ i, f', A]
    ring
  have small : (3 * m i * (3 * β + D.g * D.c) + (D.k + 1) * Y.graphOrder : ℝ) ≤ a[i] :=
    mod_cast by nlinarith only [D.mul_lt, S.two_mul_le_formDegree, order_le]
  calc _ ≤ 𝔫 i ⊔ .span {y * δ ^ (3 * a[i])} * Q := by
        grw [cleared, Ideal.mul_sup, Ideal.mul_le_right, ← mul_assoc, Ideal.span_singleton_pow,
          Ideal.span_singleton_mul_span_singleton]
    _ ≤ _ := sup_le (le_sup_of_le_left (le_inf le_sup_left le_sup_left))
        (span_mul_inf_le hi degree (by linarith))

omit hi

theorem evalAtSolution_eq_zero (vanish : ∀ P ∈ part (𝔫 D.s) M, padicEval _ _ Y.solutionPoint P = 0)
    {w} (hw : w ∈ Y.formRing.forms β) (null : w ∈ 𝔳 D.s) : Y.evalAtSolution w = 0 := by
  let j := m D.s
  obtain ⟨f, M_eq⟩ := Y.exists_exponent_eq le_rfl
  let z := (Y.clearingFactor * w) ^ j
  obtain ⟨P, eq : .single (j * D.generatorDegree) P = z.1⟩ :=
    SetLike.pow_mem_graded j (Y.clearingFactor_mul_mem_forms hw)
  have mem : z ∈ 𝔫 D.s :=
    Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) null) j
  have raised : .single M P = (z * Y.form f Y.one_mem_poleLE).1 := by
    rw [M_eq, ← mul_one P, ← AddMonoidAlgebra.single_mul_single, eq]
    rfl
  have zero : padicEval _ _ Y.solutionPoint P = 0 :=
    vanish P (mem_part raised (Ideal.mul_mem_right _ _ mem))
  have power_eq : (Y.evalAtSolution Y.clearingFactor * Y.evalAtSolution w) ^ j = 0 := by
    rw [← map_mul, ← map_pow, ← zero, ← evalAtSolution_single, eq]
    rfl
  have hu : padicEval _ _ Y.solutionPoint Y.uBar ≠ 0 := by
    simpa using Y.padicEval_firstCoordPow_ne_zero (f := X D.u) (by simp [Y.isUnit_specialization.1])
  have factor_ne : Y.evalAtSolution Y.clearingFactor ≠ 0 := by
    simp [form, hu, Y.padicEval_dBar_ne_zero]
  exact (mul_eq_zero_iff_left factor_ne).1 (eq_zero_of_pow_eq_zero power_eq)

include windows

theorem isNegligibleInRound_powerIdeal (hi : i ≤ D.s) : IsNegligibleInRound i (2 * 𝔟 + 3 * i + 2)
    fun Y : SolutionWithLevels S corner ↦ Y.powerIdeal i := by
  induction i with
  | zero =>
    have graph (b) := isNegligibleInRound_graphIdeal (i := 0) windows b (lt_add_one _)
    exact ((graph true).sup (graph false)).mono subset_rfl
      fun Y ↦ (part_mono Y.powerIdeal_zero_le).trans_eq part_sup
  | succ i ih =>
    have liouville :=
      (ih (by omega)).add_two_of_weightLE_of_orderGEAt windows (hasPolesAndNumerator i)
      (fun Y ↦ Y.part_le_lowDegree _) (slopeOrder_bounds S hi).1 (slopeOrder_bounds S hi).2
    have subset : D.activeBlocks i ⊆ D.activeBlocks (i + 1) := fun _ mem ↦
      D.mem_activeBlocks.2 (D.activeCoords_subset (D.mem_activeBlocks.1 mem))
    have slope : IsNegligibleInRound (i + 1) _ fun Y ↦ Y.liouvilleIdeal i :=
      liouville.mono subset fun Y ↦ le_inf (le_inf Y.part_liouvilleIdeal_le_weightLE
        Y.part_liouvilleIdeal_le_orderGEAt) (Y.part_le_lowDegree _)
    exact (slope.sup (isNegligibleInRound_graphIdeal windows false (by omega))).mono subset_rfl
      fun _ ↦ (part_powerIdeal_succ_le hi).trans_eq part_sup

theorem eventually_evalAtSolution_eq_zero : ∀ᶠ k in FiltrationCone.stageUltrafilter F,
    ∀ Y : SolutionWithLevels S corner, Y.stage = k →
      ∀ w ∈ Y.formRing.forms β, w ∈ Y.clearedIdeal D.s → Y.evalAtSolution w = 0 := by
  have lt_card : D.s < 𝔟 := by
    grw [D.card_wittIndex, ← S.depth_pos.nat_succ_le, ← (Fintype.card_pos_iff.2 ⟨D.u⟩).nat_succ_le]
    lia
  exact ((isNegligibleInRound_powerIdeal windows le_rfl).padicEval_eq_zero (by omega)).mono
    fun _ vanish Y eq _ ↦ Y.evalAtSolution_eq_zero (vanish Y eq)

end SolutionWithLevels

end WittVanishing.PolynomialSystem
