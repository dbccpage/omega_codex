import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.RationalPointCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def InDyadicShell (R : ℕ) (x : RamanujanSelberg.G k r) (j : ℕ) (a : RationalGeneralLinear k r) : Prop :=
  a.1 * x ∈ SliceBoundedDenominatorSet R ∧ ∀ w : InfinitePlace k, bs w (a.1 * x) ≤ 2 ^ (j + 1)

theorem term_le (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K) (R : ℕ) (x : RamanujanSelberg.G k r) (a : RationalGeneralLinear k r) :
    ENNReal.ofReal (SliceArchWeight K (a.1 * x) * (if a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0)) ≤
      ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * K))) * (if InDyadicShell R x j a then 1 else 0) := by
  by_cases hE : a.1 * x ∈ SliceBoundedDenominatorSet R
  · rw [if_pos hE, mul_one]
    have hex : ∃ j : ℕ, ∀ w : InfinitePlace k, bs w (a.1 * x) ≤ 2 ^ (j + 1) := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ w, bs w (a.1 * x)) (by norm_num : (1 : ℝ) < 2)
      refine ⟨j, fun w => ?_⟩
      have : bs w (a.1 * x) ≤ ∑ w, bs w (a.1 * x) :=
        Finset.single_le_sum (f := fun w => bs w (a.1 * x)) (fun w _ => (archimedeanSize_pos hr w _).le) (Finset.mem_univ w)
      have h2 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
      linarith
    set j0 := Nat.find hex with hj0
    have hP : ∀ w, bs w (a.1 * x) ≤ 2 ^ (j0 + 1) := Nat.find_spec hex
    refine le_trans ?_ (ENNReal.le_tsum j0)
    rw [if_pos ⟨hE, hP⟩, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero]
      exact sliceArchWeight_le_one hr K hK _
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
      push Not at hmin
      obtain ⟨w0, hw0⟩ := hmin
      rw [Nat.sub_add_cancel hpos] at hw0
      refine (sliceArchWeight_le_of_big hr K hK _ w0 (2 ^ j0) (by positivity) hw0.le).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
  · rw [if_neg hE, mul_zero, ENNReal.ofReal_zero]
    exact zero_le

theorem shell_sum (hr : 1 ≤ r) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ (B : ℝ) (m : 𝓞 k), (∀ w : InfinitePlace k, w (m : k) ≤ B) →
      ∀ i, |((RingOfIntegers.basis k).repr m i : ℝ)| ≤ A * B)
    (R : ℕ) (hR : 0 < R) (x : RamanujanSelberg.G k r) (j : ℕ) :
    ∑' a : RationalGeneralLinear k r, (if InDyadicShell R x j a then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal ((2 * (A * ((R : ℝ) ^ 2 * (2 ^ (j + 1) * 2 ^ (j + 1)))) + 1) ^
        (r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)))) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [Finset.sum_boole]
  have := card_shell hr hA0 hA R hR (2 ^ (j + 1)) (by positivity) x (s.filter (InDyadicShell R x j))
    (fun a ha => (Finset.mem_filter.1 ha).2)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal this

theorem real_step (A : ℝ) (hA0 : 0 ≤ A) (m : ℕ) (K : ℝ) (hK : 2 * (m : ℝ) + 1 ≤ K) (R : ℕ) (hR : 0 < R) (j : ℕ) :
    (2 : ℝ) ^ (-((j : ℝ) * K)) * (2 * (A * ((R : ℝ) ^ 2 * (2 ^ (j + 1) * 2 ^ (j + 1)))) + 1) ^ m ≤
      (2 * A + 1) ^ m * 4 ^ m * (R : ℝ) ^ (2 * m) * (1 / 2) ^ j := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set X : ℝ := 2 ^ (j + 1) * 2 ^ (j + 1) with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hRX : 1 ≤ (R : ℝ) ^ 2 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) hX1
  have hin : 2 * (A * ((R : ℝ) ^ 2 * X)) + 1 ≤ (2 * A + 1) * ((R : ℝ) ^ 2 * X) := by nlinarith
  have hXe : X = 4 * 4 ^ j := by rw [hX, ← mul_pow]; norm_num [pow_succ]; ring
  have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (-((j : ℝ) * K)) := Real.rpow_nonneg (by norm_num) _
  have h4 : (2 : ℝ) ^ (-((j : ℝ) * K)) * (4 : ℝ) ^ (j * m) ≤ (1 / 2) ^ j := by
    have e1 : (4 : ℝ) ^ (j * m) = (2 : ℝ) ^ ((2 * j * m : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have e2 : ((1 : ℝ) / 2) ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [e1, e2, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  calc (2 : ℝ) ^ (-((j : ℝ) * K)) * (2 * (A * ((R : ℝ) ^ 2 * X)) + 1) ^ m
      ≤ (2 : ℝ) ^ (-((j : ℝ) * K)) * ((2 * A + 1) * ((R : ℝ) ^ 2 * X)) ^ m := by
        gcongr
    _ = (2 * A + 1) ^ m * 4 ^ m * (R : ℝ) ^ (2 * m) * ((2 : ℝ) ^ (-((j : ℝ) * K)) * (4 : ℝ) ^ (j * m)) := by
        rw [hXe, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_mul (4 : ℝ) j m]; ring
    _ ≤ (2 * A + 1) ^ m * 4 ^ m * (R : ℝ) ^ (2 * m) * (1 / 2) ^ j := by
        gcongr

theorem cnt_bound (hr : 1 ≤ r) : ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ, ∀ R : ℕ, 0 < R → ∀ x : RamanujanSelberg.G k r,
    ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceArchWeight K (a.1 * x) * (if a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0)) ≤
      ENNReal.ofReal (C * (R : ℝ) ^ O) := by
  obtain ⟨A, hA0, hA⟩ := coord_bound (k := k)
  set m := r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) with hm
  refine ⟨2 * m + 1, ((2 * m : ℕ) : ℝ), fun K hK => ⟨2 * ((2 * A + 1) ^ m * 4 ^ m), fun R hR x => ?_⟩⟩
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hQ : (0 : ℝ) ≤ (2 * A + 1) ^ m * 4 ^ m * (R : ℝ) ^ (2 * m) := by positivity
  calc ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceArchWeight K (a.1 * x) * (if a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0))
      ≤ ∑' a : RationalGeneralLinear k r, ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * K))) * (if InDyadicShell R x j a then 1 else 0) :=
        ENNReal.tsum_le_tsum fun a => term_le hr K hK0 R x a
    _ = ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * K))) * ∑' a : RationalGeneralLinear k r, (if InDyadicShell R x j a then 1 else 0) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun j => ENNReal.tsum_mul_left
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * K))) *
          ENNReal.ofReal ((2 * (A * ((R : ℝ) ^ 2 * (2 ^ (j + 1) * 2 ^ (j + 1)))) + 1) ^ m) :=
        ENNReal.tsum_le_tsum fun j => by gcongr; exact shell_sum hr hA0 hA R hR x j
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 * A + 1) ^ m * 4 ^ m * (R : ℝ) ^ (2 * m)) * ENNReal.ofReal (1 / 2) ^ j := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul hQ]
        exact ENNReal.ofReal_le_ofReal (real_step A hA0 m K (by exact_mod_cast hK) R hR j)
    _ = ENNReal.ofReal ((2 * A + 1) ^ m * 4 ^ m * (R : ℝ) ^ (2 * m)) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (2 * ((2 * A + 1) ^ m * 4 ^ m) * (R : ℝ) ^ ((2 * m : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hQ]
        congr 1; ring
end ArtinGaloisProofs.SliceL2Bound
