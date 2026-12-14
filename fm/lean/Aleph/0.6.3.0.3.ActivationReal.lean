import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Aleph.«0.6.3.0.2.SingleCrossing»

/-! External real host for the default curves in OWE-204. Mathlib v4.33.0
provides the classical real numbers, the square root, and the real MVT.
The increment predicate, activation score, and single-crossing witness
property are owned by `Aleph.«0.6.3.0.0.LocalCalculus»`,
`Aleph.«0.6.3.0.1.ActivationScore»`, and `Aleph.«0.6.3.0.2.SingleCrossing»`. -/
namespace ExternalHosts.ActivationReal

open Set Filter
open scoped Topology
open WitnessedDifference

noncomputable section

def capability (x : ℝ) := (1+Real.sqrt x)/2
def rawDefect (x : ℝ) := 4*(x*Real.sqrt x)/5
def defect (x : ℝ) := max 0 (min 1 (rawDefect x))
def activation := ActivationScore.score capability defect

theorem default_unclipped {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : defect x=rawDefect x := by
  have hs := Real.sqrt_nonneg x
  have h1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx.2
  have low := mul_nonneg hx.1 hs
  have high : x*Real.sqrt x ≤ 1 := by
    calc
      x*Real.sqrt x ≤ 1*1 := mul_le_mul hx.2 h1 hs (by norm_num)
      _ = _ := one_mul _
  unfold defect rawDefect
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

private theorem mag_eq (x : ℝ) : LocalCalculus.mag x=|x| := by
  unfold LocalCalculus.mag
  by_cases h : 0≤x
  · simp [h,abs_of_nonneg h]
  · simp [h,abs_of_neg (lt_of_not_ge h)]

/-- Translate the punctured slope limit to the exact core epsilon-delta binder. -/
theorem derivative_bridge {f : ℝ → ℝ} {x v : ℝ} (h : HasDerivAt f v x) :
    LocalCalculus.HasDerivAt f x v := by
  intro e he
  obtain ⟨d,hd,bound⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp h)) e he
  refine ⟨d,hd,?_⟩
  intro t ht hsmall
  have different : x+t≠x := by intro h; apply ht; linarith
  have member : x+t∈({x}ᶜ : Set ℝ) := different
  have dist_lt : dist (x+t) x<d := by
    simpa only [Real.dist_eq,add_sub_cancel_left,mag_eq] using hsmall
  have b := bound member dist_lt
  simpa only [Real.dist_eq,slope_def_field,add_sub_cancel_left,mag_eq] using b

def capRate (x : ℝ) := 1/(4*Real.sqrt x)
def defectRate (x : ℝ) := 6*Real.sqrt x/5

theorem component_derivatives (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt capability (capRate x) x ∧ HasDerivAt defect (defectRate x) x := by
  have hs := Real.hasDerivAt_sqrt (ne_of_gt hx.1)
  have hn := ne_of_gt (Real.sqrt_pos.2 hx.1)
  constructor
  · have h := ((hasDerivAt_const x (1:ℝ)).add hs).div_const 2
    convert h using 1 <;> first | rfl | (unfold capRate; field_simp; ring)
  · have h := (((hasDerivAt_id x).mul hs).const_mul 4).div_const 5
    have raw : HasDerivAt rawDefect (defectRate x) x := by
      convert h using 1 <;> first | rfl | (unfold defectRate; simp only [id_eq]; field_simp; nlinarith [Real.sq_sqrt hx.1.le])
    apply raw.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact default_unclipped ⟨hy.1.le,hy.2.le⟩

/-- The slope is the actual expression and derivative from DER-9125. -/
theorem default_derivative (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    LocalCalculus.HasDerivAt activation x
      (ActivationScore.slope capability defect x (capRate x) (defectRate x)) := by
  obtain ⟨hc,hd⟩ := component_derivatives x hx
  exact ActivationScore.activation_derivative (derivative_bridge hc) (derivative_bridge hd)

private theorem ordinary_derivative (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt activation (ActivationScore.slope capability defect x (capRate x) (defectRate x)) x := by
  obtain ⟨hc,hd⟩ := component_derivatives x hx
  have h := hc.mul ((hasDerivAt_const x (1:ℝ)).sub hd)
  convert h using 1 <;> first | rfl | (unfold ActivationScore.slope; simp only [Pi.sub_apply]; ring)

/-- Any supplied real curve with these interval regularity conditions gives
the witness family consumed by the core single-crossing theorem. -/
theorem real_mean_value {f rate : ℝ → ℝ} {lo hi : ℝ}
    (continuous : ContinuousOn f (Icc lo hi))
    (deriv : ∀ x ∈ Ioo lo hi, HasDerivAt f (rate x) x) :
    SingleCrossing.MeanValueOn f lo hi := by
  intro a b ha hab hb
  have interior (x : ℝ) (hx : x ∈ Ioo a b) := deriv x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope f rate hab
    (continuous.mono (Icc_subset_Icc ha hb)) interior
  exact ⟨c,rate c,hc.1,hc.2,derivative_bridge (interior c hc),
    ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp eq).symm⟩

theorem default_mean_value : SingleCrossing.MeanValueOn activation (0:ℝ) 1 := by
  apply real_mean_value (rate:=fun x => ActivationScore.slope capability defect x (capRate x) (defectRate x)) _ ordinary_derivative
  apply Continuous.continuousOn
  unfold activation ActivationScore.score capability defect rawDefect
  fun_prop


end
end ExternalHosts.ActivationReal
