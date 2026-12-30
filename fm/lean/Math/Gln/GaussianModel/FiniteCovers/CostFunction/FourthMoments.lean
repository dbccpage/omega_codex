import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {b b' t : ℝ}

structure Size (b : ℝ) (y : GaussianFoundations.Flag α) : Prop where
  nonneg : 0 ≤ b
  le : dk 4 y 0 ≤ .ofReal b

theorem size_iff : Size b y ↔ 0 ≤ b ∧ ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal (b ^ 4) := by
  have k (p : 0 ≤ b) : dk 4 y 0 ≤ .ofReal b ↔ ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal (b ^ 4) := by
    rw [momentDist_le_iff (by norm_num), cost_differenceMean_zero _ (by fun_prop)]
    simp [ENNReal.ofReal_pow p, (by decide : Even 4).pow_abs]
  exact ⟨fun h => ⟨h.1, (k h.1).1 h.2⟩, fun h => ⟨h.1, (k h.1).2 h.2⟩⟩

namespace Size

theorem mono (h : Size b y) (l : b ≤ b') : Size b' y := ⟨h.1.trans l, h.2.trans (by gcongr)⟩

theorem smul (h : Size b y) (p : 0 ≤ t) : Size (t * b) (t • y) := ⟨mul_nonneg p h.1, by
  have := momentDist_smul y 0 (k := 4) (by norm_num) p
  rw [show t • (0 : GaussianFoundations.Flag α) = 0 by simp] at this
  rw [this, ENNReal.ofReal_mul p]; gcongr; exact h.2⟩

theorem add [CompleteSpace α] (h : Size b y) (k : Size b' z) : Size (b + b') (y + z) := ⟨add_nonneg h.1 k.1, by
  rw [ENNReal.ofReal_add h.1 k.1]; simpa using (momentDist_add_add_le y z 0 0 (k := 4) (by norm_num)).trans (add_le_add h.2 k.2)⟩

theorem mid [CompleteSpace α] (h : Size b y) (k : Size b z) : Size b (mid y z) := ((h.add k).smul (t := 2⁻¹) (by norm_num)).mono (by linarith)

theorem of_law {β : Type*} [Lattice β] [BoundedOrder β] [RankLattice β] {z : GaussianFoundations.Flag β} (h : Size b y) (e : z.law = y.law) : Size b z := by
  rwa [size_iff, e, ← size_iff]

theorem size_of_lawSupportedIn (one : rk (⊤ : α) = 1) (p : 0 ≤ b) (h : y.LawSupportedIn (Icc (-b) b)) : Size b y := by
  refine size_iff.2 ⟨p, (lintegral_mono_ae (g := fun _ => .ofReal (b ^ 4)) (Filter.Eventually.mono h fun x m => ?_)).trans ?_⟩
  · rw [← (by decide : Even 4).pow_abs]; gcongr; exact abs_le.2 m
  · rw [lintegral_const, ← ofReal_measureReal, law_univ, one]; simp

theorem of_gaussian {v : NNReal} (h : y.law = gaussianReal 0 v) : Size (3 * √v) y := by
  have i (t : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have e (t : ℝ) : ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have g : ∫ x, x ^ 4 ∂gaussianReal 0 1 ≤ 81 := by
    refine (integral_mono_of_nonneg (.of_forall fun x => by positivity) (((i 1).add (i (-1))).const_mul 24) (.of_forall fun x => ?_)).trans ?_
    · have := Real.pow_div_factorial_le_exp _ (abs_nonneg x) 4
      simp only [(by decide : Even 4).pow_abs, Nat.factorial] at this
      have k := Real.exp_abs_le x
      norm_num at this ⊢; linarith
    · simp only [Pi.add_apply]; rw [integral_const_mul, integral_add (i 1) (i (-1)), e, e]; norm_num
      have : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_lt_d9]
  refine size_iff.2 ⟨by positivity, ?_⟩
  rw [h, Motives.Boxes.lintegral_gauss4, show (3 * √v) ^ 4 = (√v ^ 2) ^ 2 * 81 by ring, Real.sq_sqrt v.coe_nonneg]; gcongr; exact g

theorem integral_le (h : Size b y) : Integrable (· ^ 4) y.law ∧ ∫ x, x ^ 4 ∂y.law ≤ b ^ 4 := by
  have n : 0 ≤ᵐ[y.law] fun x : ℝ => x ^ 4 := .of_forall fun x => by positivity
  have l := (size_iff.1 h).2
  have i : Integrable (· ^ 4) y.law := ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal n).2 (l.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨i, by rwa [← ofReal_integral_eq_lintegral_ofReal i n, ENNReal.ofReal_le_ofReal_iff (by positivity)] at l⟩

theorem norm_le' (h : Size b y) (one : rk (⊤ : α) = 1) : ‖y‖ ≤ b := by
  obtain ⟨i, l⟩ := h.integral_le
  set m := ∫ x, x ^ 2 ∂y.law with e
  have := integral_mono ((y.integrable_sq.const_mul (2 * m)).sub (integrable_const (m ^ 2))) i fun x => by
    simp only [Pi.sub_apply]; nlinarith [sq_nonneg (x ^ 2 - m)]
  rw [integral_sub' (y.integrable_sq.const_mul _) (integrable_const _), integral_const_mul, ← e] at this
  simp only [integral_const, law_univ, one, one_smul] at this
  exact Real.sqrt_le_iff.2 ⟨h.1, le_of_sq_le_sq (by nlinarith) (by positivity)⟩

end Size
end

namespace Size
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {B : P.Band} {Y : B.BandFlag} {b : ℝ}

theorem norm_le (h : Size b Y) : ‖Y‖ ≤ b := h.norm_le' B.rk_top
theorem gate (h : Size b Y) (g : P.Gates) : Size b (g • Y) := h.of_law (by simp)

theorem const {y : L.SubspaceFlag} (h : Size b y) (w : y.In P.IsSubspaceOfW) : Size b (B.cells fun _ => y) :=
  h.of_law <| Measure.ext_of_Ici _ _ fun t => by
    rw [← ofReal_measureReal, ← ofReal_measureReal, law_Ici, law_Ici, Plane.Band.cells, B.fibred.cellFlag_const, GaussianFoundations.Flag.map_apply, rk_jet,
      B.fibred.sh_eq B.pos (w t)]

end Size
end FiniteCoverTheory.Cost
