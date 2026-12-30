import Gln.GaussianModel.AllRanks.Heights.FarHeight.BoundedModel
import Gln.GaussianModel.AllRanks.SmallDirections.IntegerDirections

noncomputable section

namespace Grand
open GaussianFoundations Maass Filter Topology 𝔸 Far Scalar NumberField Real

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n]

variable (W n) in
structure IntPoint extends GenericPoint W n where
  side : ℕ → ℝ
  excess : ℕ → ℝ
  α : ℕ → Fin n → Fld n
  integral (k i) : IsIntegral ℤ (α k i)
  pt_eq (k) : pt k = ⟨shrink n (side k), (embeddingInAlgebraicClosure₂ n <| α k ·)⟩
  one_le_side (k) : 1 ≤ side k
  one_le_excess (k) : 1 ≤ excess k
  le_exp (k) : side k * ∑ i, house (α k i) ≤ exp (excess k)
  tendsto_side : Tendsto side 𝒰 atTop
  tendsto_excess : Tendsto excess 𝒰 atTop

@[simps toGenericPoint side excess] def IntPoint.far (x : IntPoint W n) : FarHeight W n :=
  { x with
    K _ := Fld n
    e _ := embeddingInAlgebraicClosure₂ n
    dir k := .ofIntegral (x.α k) (x.integral k) (x.one_le_excess k) (x.one_le_side k) (x.le_exp k)
    lattice_eq k := by rw [x.pt_eq]
    site_eq k t := by simp [x.pt_eq, SmallDir.site_ofIntegral, FarPoint.site]
    offset j k := (⌈x.excess k⌉ ^ (j + 1) * ⌈exp (x.excess k)⌉ : ℤ)
    offset_mem j := by
      filter_upwards [((tendsto_exp_div_pow_atTop (j + 1)).comp x.tendsto_excess).eventually_ge_atTop (2 ^ (j + 1) * 2)] with k l
      have := x.one_le_excess k
      have e := one_le_exp (zero_le_one.trans this)
      refine ⟨(SmallDir.mem_ofIntegral ..).2 (isIntegral_intCast _), ?_⟩
      rw [house_intCast, abs_of_nonneg (by positivity), two_mul, exp_add]; push_cast
      grw [Int.ceil_le_two_mul (a := x.excess k) (by linarith), Int.ceil_le_two_mul (by linarith), ← mul_assoc]
      gcongr
      linarith [(le_div_iff₀ (by positivity)).1 l, mul_pow 2 (x.excess k) (j + 1)]
    offset_indep {J m S} z c := by
      obtain ⟨R, -, M, -, s⟩ := Height.exists_box c
      have root : ∀ᶠ B in atTop, (Polynomial.ofFn J m).eval B ≠ 0 := atTop_le_cofinite
        (Polynomial.finite_setOfPred_isRoot ((map_ne_zero_iff _ (Polynomial.injective_ofFn J)).2 z)).eventually_cofinite_notMem
      filter_upwards [(tendsto_ceil_atTop.comp x.tendsto_excess).eventually root, x.tendsto_excess.eventually_gt_atTop R] with k root big t mem e
      have := x.one_le_excess k
      rw [Function.comp] at root
      have le := (SmallDir.ofIntegral (x.α k) (x.integral k) (x.one_le_excess k) (x.one_le_side k) (x.le_exp k)).house_le t
      have f : ∑ j, m j • ((⌈x.excess k⌉ ^ (j.1 + 1) * ⌈exp (x.excess k)⌉ : ℤ) : Fld n) =
          (⌈exp (x.excess k)⌉ * ⌈x.excess k⌉ * (Polynomial.ofFn J m).eval ⌈x.excess k⌉ : ℤ) := by
        simp [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Finset.mul_sum]; congr! 1; ring
      grw [← e, f, house_intCast, Height.norm_le_real_addr (one_pos.trans_le (x.one_le_side k)), (s mem).1, abs_mul, ← Int.one_le_abs root, mul_one, ← le_abs_self,
        Int.cast_mul, ← Int.le_ceil (x.excess k), ← Int.le_ceil] at le
      exact big.not_ge (le_of_mul_le_mul_left le (exp_pos _)) }

end Grand
