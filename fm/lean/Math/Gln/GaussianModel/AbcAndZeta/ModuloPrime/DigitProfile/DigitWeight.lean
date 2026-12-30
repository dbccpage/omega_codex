import Gln.ForMathlib.Analysis.Integral.StepApproximation
import Gln.ForMathlib.ValuedLattice.RealFiltration.Action
import Gln.ForMathlib.ValuedLattice.RealFiltration.IntegerJumps
import Gln.ForMathlib.ValuedLattice.RealFiltration.Lovasz
import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.QuotientVolume
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Laws
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.Integral
import Gln.ForMathlib.Probability.Shear
later_mathlib

open ModP DigitProfile FiltrationCone Finset MeasureTheory
open scoped NNReal

noncomputable section

namespace DigitHeight

def bandProfile : ModP.Profile := (ModP.Profile.ramp 2).onArc 2⁻¹ (3 / 2)

theorem band_eq_indicator_Ioc (μ : ℝ) : (bandProfile μ : ℝ) = (Set.Ioc 2⁻¹ (3 / 2)).indicator id μ := by
  by_cases mem : μ ∈ Set.Ioc (2⁻¹ : ℝ) (3 / 2)
  · have bounds : 0 ≤ μ ∧ μ ≤ 2 := by grind
    simp [bandProfile, Profile.ramp, mem, bounds, -Set.mem_Ioc]
  · simp [bandProfile, mem, -Set.mem_Ioc]

theorem bandProfile_le_two (μ : ℝ) : bandProfile μ ≤ 2 := by
  rw [← NNReal.coe_le_coe, band_eq_indicator_Ioc, Set.indicator_apply]
  push_cast
  grind only [Set.mem_Ioc, id]

theorem integral_band_sq_div_eq_one : ∫ μ in Set.Ioi (0 : ℝ), (bandProfile μ : ℝ) ^ 2 / μ = 1 := by
  have inside : Set.Ioc (2⁻¹ : ℝ) (3 / 2) ⊆ Set.Ioi 0 := by grind
  calc _ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc 2⁻¹ (3 / 2)).indicator id μ := by
        congr! 2 with μ
        by_cases mem : μ ∈ Set.Ioc (2⁻¹ : ℝ) (3 / 2) <;> simp [band_eq_indicator_Ioc, mem, sq, -Set.mem_Ioc]
    _ = ∫ μ in (2⁻¹ : ℝ)..3 / 2, μ := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 inside,
          intervalIntegral.integral_of_le (by norm_num)]
        rfl
    _ = 1 := by norm_num

def DigitWeight (n : ℕ) : Submodule ℝ≥0 DigitProfile :=
  .span ℝ≥0 (.range fun j => onLowDigits (min j n) bandProfile)

namespace DigitWeight

variable {n i j : ℕ} {σ τ : Type} {B : Type*}

instance : IsBotZeroClass (DigitWeight n) := ⟨fun _ => zero_le (α := DigitProfile)⟩

@[gcongr] theorem smul_mono {s t : ℝ≥0} {a b : DigitWeight n} (le : s ≤ t) (le' : a ≤ b) :
    s • a ≤ t • b :=
  smul_le_smul' (β := DigitProfile) le le' zero_le zero_le

def low (n j : ℕ) : DigitWeight n := ⟨_, Submodule.subset_span ⟨j, rfl⟩⟩

theorem coe_low (hj : j ≤ n) : (low n j : DigitProfile) = onLowDigits j bandProfile :=
  congrArg (onLowDigits · bandProfile) (min_eq_left hj)

@[simp] theorem low_zero : low n 0 = 0 := by
  ext
  simp [low]

@[gcongr] theorem low_mono (le : i ≤ j) : low n i ≤ low n j :=
  onLowDigits_le_onLowDigits (min_le_min_right n le) _

theorem low_le (le : min i n ≤ j) : low n i ≤ low n j :=
  onLowDigits_le_onLowDigits (le_min le (min_le_right ..)) _

theorem low_le_smul {t : ℝ≥0} (one_le : 1 ≤ t) : low n j ≤ t • low n n := by
  simpa using smul_mono one_le (low_le (min_le_right j n))

theorem low_le_smul_window : (low n j).1 ≤ (2 : ℝ≥0) • window j 2⁻¹ (3 / 2) := fun i μ => by
  by_cases mem : μ ∈ Set.Ioc (2⁻¹ : ℝ) (3 / 2)
  · by_cases i < j <;> by_cases i < n <;> simp [low, window_apply, bandProfile_le_two, *, -Set.mem_Ioc]
  · simp [low, bandProfile, DFunLike.ite_apply, mem, -Set.mem_Ioc]

theorem low_apply_eq (l μ) (ne : (low n j).1 l μ ≠ 0) : ((low n j).1 l μ : ℝ) = μ := by
  obtain ⟨lt, deep, ne⟩ : l < j ∧ l < n ∧ bandProfile μ ≠ 0 := by simpa [low, DFunLike.ite_apply] using ne
  simp [low, lt, deep, band_eq_indicator_Ioc, Set.mem_of_indicator_ne_zero ne]

theorem interlaced_low (le : j ≤ i) (le_succ : i ≤ j + 1) : Interlaced (low n i) (low n j) where
  le := low_mono le
  drop_le l μ := by
    simp [low, DFunLike.ite_apply]
    grind [zero_le]

@[elab_as_elim] theorem induction {p : DigitWeight n → Prop} (low : ∀ j ≤ n, p (low n j))
    (add : ∀ a b, p a → p b → p (a + b)) (smul : ∀ (t : ℝ≥0) a, p a → p (t • a)) (a) : p a := by
  refine Submodule.span_induction (p := fun a mem => p ⟨a, mem⟩) ?_
    (low_zero (n := n) ▸ low 0 n.zero_le :) (fun _ _ _ _ => add _ _) (fun t _ _ => smul t _) a.2
  rintro _ ⟨j, rfl⟩
  simpa [DigitWeight.low] using low _ (min_le_right j n)

theorem isSupportedIn (a : DigitWeight n) : a.1.IsSupportedIn n 2⁻¹ (3 / 2) := by
  induction a using induction with
  | low j hj =>
    exact (((isSupportedIn_window ..).smul 2).of_le low_le_smul_window).mono hj le_rfl le_rfl
  | add _ _ left right => exact left.add right
  | smul t _ h => exact h.smul t

theorem isCompactlySupported (a : DigitWeight n) : a.1.IsCompactlySupported :=
  (isSupportedIn a).isCompactlySupported (by norm_num)

theorem logInner_low (hi : i ≤ n) (j : ℕ) : logInner (low n i) (low n j) = (min i j : ℕ) := by
  have common : {l ∈ range n | (l < j ∧ l < n) ∧ l < i ∧ l < n} = range (min i j) := by grind
  have digits (μ) : ∑ l ∈ range n, ((low n i).1 l μ * (low n j).1 l μ : ℝ) =
      (min i j : ℕ) * bandProfile μ ^ 2 := by
    simp [low, DFunLike.ite_apply, apply_ite NNReal.toReal, ← ite_and, ← sum_filter, common, sq]
  simp only [(isSupportedIn _).logInner_eq (by norm_num), digits, mul_div_assoc,
    integral_const_mul, integral_band_sq_div_eq_one, mul_one]

theorem profileInner_self_le_card_mul [Fintype σ] {A : σ → DigitWeight n} {t : ℝ≥0}
    (le : ∀ α, A α ≤ t • low n n) : profileInner (A ·) (A ·) ≤ Fintype.card σ * (n * t ^ 2) := by
  grw [profileInner_mono (fun _ => isCompactlySupported (t • low n n)) le le]
  simp [profileInner, logInner_smul_right, logInner_comm (t • _), logInner_low, sq, mul_comm,
    mul_assoc]

attribute [irreducible] low

theorem _root_.Function.Embedding.extend_comp_zero {M : Type*} [Zero M] (i : τ ↪ σ) {A : σ → M}
    (zero : ∀ α ∉ Set.range i, A α = 0) : Function.extend i (A ∘ i) 0 = A := by
  funext α
  by_cases hα : α ∈ Set.range i
  · obtain ⟨β, rfl⟩ := hα
    exact i.injective.extend_apply _ _ β
  · rw [Function.extend_apply' _ _ _ hα, zero α hα, Pi.zero_apply]

def ofBlocks (n : ℕ) (d : B → ℕ) (a b : B → ℝ≥0) : B ⊕ B → DigitWeight n :=
  Sum.elim (fun β => a β • low n (d β)) fun β => b β • low n n

@[simp] theorem ofBlocks_inl (n : ℕ) (d : B → ℕ) (a b : B → ℝ≥0) (β : B) :
    ofBlocks n d a b (.inl β) = a β • low n (d β) := rfl

@[simp] theorem ofBlocks_inr (n : ℕ) (d : B → ℕ) (a b : B → ℝ≥0) (β : B) :
    ofBlocks n d a b (.inr β) = b β • low n n := rfl

end DigitWeight

end DigitHeight
