import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.TwistsTranslates
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.Main
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

abbrev FiniteCoverTheory.Shtuka₂.System.cellFlag (S : System) {B : Type} (q : Setoid B) : S.Flag B := (S.read q + S.whole B (-1))

namespace FiniteCoverTheory.DivisibilityMarkings
open Av Fibre Packing

structure Shape (B : Type) [AddCommGroup B] (r : ℕ) where
  pole : Setoid B
  cong : Setoid B
  isCell_pole : IsCell pole r
  isCell_cong : IsCell cong r
  le : pole ≤ cong

structure WeightedNestedPair (B : Type) [AddCommGroup B] (r : ℕ) extends Shape B r where
  up : ℝ
  down : ℝ
  up_nonneg : 0 ≤ up
  down_nonneg : 0 ≤ down

section
variable {B : Type} [AddCommGroup B] {r : ℕ} (S : System)

def WeightedNestedPair.flag (P : WeightedNestedPair B r) : S.Flag B := (((P.up : ℝ) • S.cellFlag P.pole) + ((P.down : ℝ) • S.cellFlag P.cong))

variable [Finite B]

@[simps] def Shape.ofCell {q : Setoid B} (h : IsCell q r) : Shape B r := ⟨⊥, q, isCell_bot.mono r.zero_le, h, bot_le⟩

instance : Zero (WeightedNestedPair B r) := ⟨.ofCell (isCell_bot.mono r.zero_le), 0, 0, le_rfl, le_rfl⟩

@[simp] theorem WeightedNestedPair.up_zero : (0 : WeightedNestedPair B r).up = 0 := rfl
@[simp] theorem WeightedNestedPair.down_zero : (0 : WeightedNestedPair B r).down = 0 := rfl
@[simp] theorem WeightedNestedPair.flag_zero : (0 : WeightedNestedPair B r).flag S = 0 := by simp [flag, dil_nonpos le_rfl]

theorem WeightedNestedPair.isChartFlag (P : WeightedNestedPair B r) : IsChartFlag S (P.flag S) := by
  obtain ⟨q, h, a, b⟩ := P.isCell_cong.isReading_of_isCell.exists_chart P.isCell_pole.isReading_of_isCell P.le
  simp only [flag, System.cellFlag, a, b, S.read_joint h, S.read_eq_chart h, S.whole_eq_chart h, S.chart_add_chart h,
    S.dil_chart h _ P.up_nonneg, S.dil_chart h _ P.down_nonneg]
  exact ⟨_, inferInstance, q, _, h, rfl⟩

end

structure ClassicalMarkFamily {I : Index} {G : Type} (W : Ground G) (B : FinAb I) where
  rank : I → ℕ
  pile (i) : ℕ × G → WeightedNestedPair (B i) (rank i)
  isMarking (i) : IsMarking W.Split (pile i)
  tame_rank : I.Tame fun i => rank i
  tame : I.Tame fun i => mass fun v => (pile i v).up + (pile i v).down

namespace ClassicalMarkFamily
variable {I : Index} {G : Type} {W : Ground G} {B : FinAb I} (P : ClassicalMarkFamily W B) (v : I → ℕ × G)

theorem isCells_pole : IsCells (A := B) fun i => (P.pile i (v i)).pole := isCells (fun _ => Shape.isCell_pole _) P.tame_rank
theorem isCells_cong : IsCells (A := B) fun i => (P.pile i (v i)).cong := isCells (fun _ => Shape.isCell_cong _) P.tame_rank

def pole : (W.generic I).State B := cells _ (P.isCells_pole v)
def cong : (W.generic I).State B := cells _ (P.isCells_cong v)

theorem pole_le : P.pole v ≤ P.cong v :=
  (spans_cells _).le (receives_cells _) (.of_forall fun _ _ ⟨x, y, h, e⟩ => ⟨x, y, Shape.le _ h, e⟩)

theorem is_smul_pole_add_smul_cong {s t : I → ℝ} {a b} (h : I.IsTameRepresentative s a) (k : I.IsTameRepresentative t b) : (a • P.pole v + b • P.cong v).RepresentsState fun i =>
    (((s i : ℝ) • W.cellFlag (P.pile i (v i)).pole) + ((t i : ℝ) • W.cellFlag (P.pile i (v i)).cong)) :=
  (Flag.RepresentsFlag.smul h (is_cells _)).add (Flag.RepresentsFlag.smul k (is_cells _))

@[simps] def marks : Marks W B where
  flag i v := (P.pile i v).flag W.toSystem
  weight := ⟨_, fun i v => add_nonneg (P.pile i v).up_nonneg (P.pile i v).down_nonneg,
    fun i => (P.isMarking i).map fun p => p.up + p.down, P.tame⟩
  isMarking i := (P.isMarking i).map (WeightedNestedPair.flag _)
  neutral := .of_forall fun i v => by
    obtain ⟨_, _, q, c, h, e⟩ := (P.pile i v).isChartFlag W.toSystem
    rw [e]
    exact W.neutral_chart c h
  state v := by
    have tame {x y : I → ℝ} (h : ∀ i, 0 ≤ x i) (k : ∀ i, x i ≤ y i) : I.Tame fun i => x i / y i :=
      (I.tame_const 1).of_le <| .of_forall fun i =>
        (abs_of_nonneg (div_nonneg (h i) ((h i).trans (k i)))).trans_le (div_le_one_of_le₀ (k i) ((h i).trans (k i)))
    have u (i) := (P.pile i (v i)).up_nonneg
    have d (i) := (P.pile i (v i)).down_nonneg
    have a := (tame u fun i => le_add_of_nonneg_right (d i)).is
    have b := (tame d fun i => le_add_of_nonneg_left (u i)).is
    refine ⟨_, _, ?_, P.is_smul_pole_add_smul_cong v a b, .of_forall fun i => ?_⟩
    · refine (State.add_le_add (State.smul_le_smul le_rfl (isSelfPairedNoise_cells _).le_one)
        (State.smul_le_smul le_rfl (isSelfPairedNoise_cells _).le_one)).trans ?_
      rw [← State.add_smul (I.is_zero.le a (.of_forall fun i => div_nonneg (u i) (add_nonneg (u i) (d i))))
        (I.is_zero.le b (.of_forall fun i => div_nonneg (d i) (add_nonneg (u i) (d i))))]
      exact (State.smul_le_smul ((a.add b).le I.is_one (.of_forall fun _ => (add_div ..).ge.trans (div_self_le_one _)))
        le_rfl).trans_eq State.one_smul
    · have := u i; have := d i
      dsimp only
      rw [flag_smul_add, GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), mul_div_cancel_of_imp' fun _ => by linarith,
        mul_div_cancel_of_imp' fun _ => by linarith]
      rfl

end ClassicalMarkFamily
end FiniteCoverTheory.DivisibilityMarkings
