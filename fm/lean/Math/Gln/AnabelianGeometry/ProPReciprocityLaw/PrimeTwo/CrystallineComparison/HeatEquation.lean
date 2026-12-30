import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.TermwiseTaylorSeries
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HeatFlow
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Transport
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix MvPowerSeries ProP.Comparison ProP.Family Filter Topology
open ProP.Count (Mat)
open MumfordTateTateForms (tc)
open Complex (I)
open scoped WithPiTopology Real

variable {g : ℕ} {Ω : Mat g ℂ}

variable (g) in
def heisenberg : Mat (g + g) ℂ := -(π * I) • riemannForm ℂ g

def heatOperator (S : Mat g ℂ) : Module.End ℂ (MvPowerSeries (Fin (g + g)) ℂ) :=
  ∑ k, ∑ l, (S k l / (4 * π * I)) • (weyl (heisenberg g) (k.natAdd g) * weyl (heisenberg g) (l.natAdd g))

def topCharacteristic₂ : (Fin (g + g) → ℂ) →L[ℂ] Fin g → ℂ := .pi fun i => .proj (i.castAdd g)

def bottom : (Fin (g + g) → ℂ) →L[ℂ] Fin g → ℂ := .pi fun i => .proj (i.natAdd g)

theorem topCharacteristic_apply (x : Fin (g + g) → ℂ) (i) : topCharacteristic₂ x i = x (i.castAdd g) := rfl

theorem bottom_apply (x : Fin (g + g) → ℂ) (i) : bottom x i = x (i.natAdd g) := rfl

theorem riemannForm_eq (x y : Fin (g + g) → ℂ) :
    x ⬝ᵥ riemannForm ℂ g *ᵥ y = topCharacteristic₂ x ⬝ᵥ bottom y - topCharacteristic₂ y ⬝ᵥ bottom x := by
  simp [riemannForm, dotProduct, mulVec, Fin.sum_univ_add, topCharacteristic_apply, bottom_apply, one_apply,
    sub_eq_add_neg, mul_comm, -Fin.natAdd_eq_addNat]

theorem periods_mulVec (x : Fin (g + g) → ℂ) : periods Ω *ᵥ x = Ω *ᵥ topCharacteristic₂ x + bottom x := by
  ext i
  simp [periods, dotProduct, mulVec, Fin.sum_univ_add, topCharacteristic_apply, bottom_apply, Pi.single_apply,
    -Fin.natAdd_eq_addNat]

variable (Ω) in
def exponent (k : Fin g → ℂ) (x : Fin (g + g) → ℂ) : ℂ :=
  π * I * ((k + topCharacteristic₂ x) ⬝ᵥ Ω *ᵥ (k + topCharacteristic₂ x) + ((2 : ℂ) • k + topCharacteristic₂ x) ⬝ᵥ bottom x)

theorem complexTheta_eq (x : Fin (g + g) → ℂ) :
    complexTheta Ω x = ∑' m : Fin g → ℤ, Complex.exp (exponent Ω (fun i => m i) x) := rfl

theorem exp_exponent (m : Fin g → ℤ) (x : Fin (g + g) → ℂ) :
    Complex.exp (exponent Ω (fun i => m i) x) = Complex.exp (exponent Ω 0 x) *
      thetaTerm 1 Ω ((2⁻¹ : ℂ) • (Ω *ᵥ topCharacteristic₂ x + topCharacteristic₂ x ᵥ* Ω) + bottom x) m := by
  rw [thetaTerm, ← Complex.exp_add]
  congr 1
  simp only [exponent, dotProduct_add, add_dotProduct, mulVec_add, dotProduct_smul, smul_dotProduct,
    dotProduct_comm _ (topCharacteristic₂ x ᵥ* Ω), ← dotProduct_mulVec, zero_add, smul_zero, smul_eq_mul]
  ring

section analytic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : E → Mat g ℂ} {x : E → Fin (g + g) → ℂ}
  {e : E} (h : IsPeriodMatrix (Ω e)) (hΩ : ∀ i j, AnalyticAt ℂ (Ω · i j) e) (hx : AnalyticAt ℂ x e)
include hΩ hx

theorem analyticAt_exponent (k : Fin g → ℂ) : AnalyticAt ℂ (fun e => exponent (Ω e) k (x e)) e := by
  have := analyticAt_pi_iff.1 hx
  simp only [exponent, dotProduct, mulVec, Pi.add_apply, topCharacteristic_apply, bottom_apply]
  fun_prop

include h

theorem analyticAt_complexTheta : AnalyticAt ℂ (fun e => complexTheta (Ω e) (x e)) e := by
  have eq (Ω : Mat g ℂ) (z) : ∑' m, thetaTerm 1 Ω z m = thetaSeries 1 Ω z 0 := by
    simp [thetaSeries_eq_tsum, Subsingleton.elim (toLevel 1 _) (0 : Level g 1)]
  simp only [complexTheta_eq, exp_exponent, tsum_mul_left, eq]
  refine (analyticAt_exponent hΩ hx 0).cexp.mul (analyticAt_thetaSeries one_ne_zero h hΩ (.pi fun i => ?_) _)
  have := analyticAt_pi_iff.1 hx
  simp only [dotProduct, mulVec, vecMul, Pi.add_apply, Pi.smul_apply, topCharacteristic_apply, bottom_apply, smul_eq_mul]
  fun_prop

theorem analyticAt_complexWeyl (c : Fin (g + g) → ℂ) :
    AnalyticAt ℂ (fun e => complexWeyl c (complexTheta (Ω e)) (x e)) e := by
  refine .mul ?_ (analyticAt_complexTheta h hΩ (hx.add analyticAt_const))
  have := analyticAt_pi_iff.1 hx
  simp only [dotProduct, mulVec]
  fun_prop

end analytic

theorem complexWeyl_complexWeyl (x y : Fin (g + g) → ℂ) (F : (Fin (g + g) → ℂ) → ℂ) :
    complexWeyl x (complexWeyl y F) =
      fun u => Complex.exp (π * I * (y ⬝ᵥ riemannForm ℂ g *ᵥ x)) * complexWeyl (x + y) F u := by
  ext u
  simp only [complexWeyl, mulVec_add, dotProduct_add, add_dotProduct, mul_add, Complex.exp_add, add_assoc]
  ring

theorem analyticAt_thetaGerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : E → Mat g ℂ}
    {x : E → Fin (g + g) → ℂ} {e : E} (h : IsPeriodMatrix (Ω e)) (hΩ : ∀ i j, AnalyticAt ℂ (Ω · i j) e)
    (hx : AnalyticAt ℂ x e) (N m β) : AnalyticAt ℂ (fun e => thetaGerm (Ω e) N m β (x e)) e := by
  simp only [thetaGerm, complexWeyl_complexWeyl]
  exact analyticAt_const.mul (analyticAt_complexWeyl h hΩ hx _)

theorem thetaJet_one (Ω : Mat g ℂ) (N m β) : thetaJet Ω 1 N m β = tc (thetaGerm Ω N m β) := by
  simp [thetaJet]

theorem hasTaylor_thetaGerm (h : IsPeriodMatrix Ω) (N m β) :
    HasTaylor (thetaGerm Ω N m β) (thetaJet Ω 1 N m β) :=
  ⟨analyticAt_thetaGerm (Ω := fun _ => Ω) h (fun _ _ => analyticAt_const) analyticAt_id N m β,
    (thetaJet_one ..).symm⟩

theorem hasTaylor_mulVec {κ σ : Type} [Fintype σ] [DecidableEq σ] (T : Matrix κ σ ℂ) (i : κ) :
    HasTaylor (fun u => (T *ᵥ u) i) (act T X i) := by
  simp only [act_apply, smul_eq_C_mul]
  exact .sum _ fun j => (hasTaylor_apply j).const_mul _

theorem thetaJet_eq_subst (h : IsPeriodMatrix Ω) (T N m β) :
    thetaJet Ω T N m β = subst (act T X) (thetaJet Ω 1 N m β) :=
  ((hasTaylor_thetaGerm h N m β).comp (hasTaylor_mulVec T) (mulVec_zero _)).tc_eq

theorem sum_smul_weyl {f l : (Fin (g + g) → ℂ) → ℂ} {F L} (hf : HasTaylor f F) (hl : HasTaylor l L)
    {v : Fin (g + g) → ℂ}
    (h : ∀ u (s : ℂ), f (u + s • v) = Complex.exp (s * (l u + π * I * (v ⬝ᵥ riemannForm ℂ g *ᵥ u))) * f u) :
    ∑ j, v j • weyl (heisenberg g) j F = L * F := by
  have := sum_smul_pderiv hf (hl.add ((HasTaylor.sum _ fun j =>
    (hasTaylor_mulVec (riemannForm ℂ g) j).const_mul (v j)).const_mul (π * I))) h
  simp only [weyl_apply, smul_add, Finset.sum_add_distrib, this, heisenberg, smul_act, Pi.smul_apply]
  rw [add_mul, add_assoc, add_eq_left, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by simp only [smul_eq_C_mul, map_neg]; ring

theorem thetaGerm_add (h : Ω.IsSymm) {v : Fin (g + g) → ℂ} (hv : periods Ω *ᵥ v = 0) (N m β u) :
    thetaGerm Ω N m β (u + v) = Complex.exp (π * I * (v ⬝ᵥ riemannForm ℂ g *ᵥ u)) * thetaGerm Ω N m β u := by
  rw [periods_mulVec, add_eq_zero_iff_eq_neg] at hv
  have symm (w) : topCharacteristic₂ v ⬝ᵥ Ω *ᵥ w = w ⬝ᵥ Ω *ᵥ topCharacteristic₂ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]
  have left (w) : topCharacteristic₂ v ⬝ᵥ Ω *ᵥ w = -(w ⬝ᵥ bottom v) := by rw [symm, hv, dotProduct_neg]
  simp only [thetaGerm, complexWeyl, complexTheta_eq, ← tsum_mul_left, ← Complex.exp_add]
  refine tsum_congr fun k => congrArg _ ?_
  simp only [riemannForm_eq, exponent, map_add]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, smul_dotProduct, hv, left, dotProduct_neg,
    smul_eq_mul]
  ring

theorem thetaJet_mem_holomorphic (h : IsPeriodMatrix Ω) {κ : Type} {V : Matrix κ (Fin (g + g)) ℂ}
    (hV : ∀ b, periods Ω *ᵥ V b = 0) (N m β) : thetaJet Ω 1 N m β ∈ holomorphic (heisenberg g) V := by
  refine mem_holomorphic.2 fun b => ?_
  rw [act_apply, sum_smul_weyl (hasTaylor_thetaGerm h N m β) (hasTaylor_const 0) fun u s => ?_, map_zero,
    zero_mul]
  rw [thetaGerm_add h.1 (by rw [mulVec_smul, hV, smul_zero]), smul_dotProduct, zero_add, mul_left_comm s]
  rfl

structure IsMode (n : Fin g → ℂ) (f : (Fin (g + g) → ℂ) → ℂ) : Prop where
  analyticAt : AnalyticAt ℂ f 0
  add : ∀ u v, topCharacteristic₂ v = 0 → f (u + v) = Complex.exp (π * I * (((2 : ℂ) • n + topCharacteristic₂ u) ⬝ᵥ bottom v)) * f u

theorem analyticAt_quadratic (S : Mat g ℂ) (n a : Fin g → ℂ) :
    AnalyticAt ℂ (fun a => π * I * ((n + a) ⬝ᵥ S *ᵥ (n + a))) a := by
  refine ContDiffAt.analyticAt ?_
  simp only [dotProduct, mulVec, Pi.add_apply]
  fun_prop

namespace IsMode
variable {n : Fin g → ℂ} {f : (Fin (g + g) → ℂ) → ℂ} (h : IsMode n f)
include h

theorem mul {P : (Fin g → ℂ) → ℂ} (hP : ∀ a, AnalyticAt ℂ P a) : IsMode n fun u => P (topCharacteristic₂ u) * f u :=
  ⟨((hP _).comp (topCharacteristic₂.analyticAt _)).mul h.1, fun u v hv => by
    rw [h.add u v hv, map_add, hv, add_zero, mul_left_comm]⟩

theorem mul_linear (k : Fin g) : IsMode n fun u => 2 * π * I * (n k + topCharacteristic₂ u k) * f u :=
  h.mul (P := fun a => 2 * π * I * (n k + a k)) fun _ =>
    analyticAt_const.mul (analyticAt_const.add (analyticAt_pi_iff.1 analyticAt_id k))

theorem weyl_taylorSeries (k : Fin g) :
    weyl (heisenberg g) (k.natAdd g) (tc f) = tc fun u => 2 * π * I * (n k + topCharacteristic₂ u k) * f u := by
  have hl := ((hasTaylor_const (n k)).add (hasTaylor_apply (k.castAdd g))).const_mul (2 * π * I)
  refine Eq.trans ?_ (hl.mul (hasTaylor h.1)).tc_eq.symm
  have ht : topCharacteristic₂ (Pi.single (k.natAdd g) 1) = 0 := funext fun i =>
    Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega) _
  have hb : bottom (Pi.single (k.natAdd g) 1) = Pi.single k 1 := funext fun i => by
    simp [bottom_apply, Pi.single_apply]
  rw [← sum_smul_weyl (hasTaylor h.1) hl (v := Pi.single (k.natAdd g) 1) fun u s => ?_]
  · simp [Pi.single_apply]
  rw [h.add _ _ (by rw [_root_.map_smul, ht, smul_zero]), riemannForm_eq, _root_.map_smul, ht, hb]
  congr 2
  simp [topCharacteristic_apply]
  ring

theorem heatOperator_taylorSeries (S : Mat g ℂ) :
    heatOperator S (tc f) = tc fun u => π * I * ((n + topCharacteristic₂ u) ⬝ᵥ S *ᵥ (n + topCharacteristic₂ u)) * f u := by
  simp only [heatOperator, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, h.weyl_taylorSeries,
    (h.mul_linear _).weyl_taylorSeries, smul_eq_C_mul]
  refine ((HasTaylor.sum _ fun k => .sum _ fun l =>
    (hasTaylor ((h.mul_linear l).mul_linear k).1).const_mul _).congr (.of_forall fun u => ?_)).tc_eq.symm
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Pi.add_apply]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by field_simp; ring

theorem heatOperator_pow_taylorSeries (S : Mat g ℂ) (j : ℕ) :
    (heatOperator S ^ j) (tc f) = tc fun u => (π * I * ((n + topCharacteristic₂ u) ⬝ᵥ S *ᵥ (n + topCharacteristic₂ u))) ^ j * f u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih,
      (h.mul fun a => (analyticAt_quadratic S n a).fun_pow j).heatOperator_taylorSeries]
    simp only [pow_succ', mul_assoc]

end IsMode

theorem continuous_heatOperator (S : Mat g ℂ) : Continuous (heatOperator S) := by
  change Continuous fun f => heatOperator S f
  simp only [heatOperator, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, smul_eq_C_mul]
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
    continuous_const.mul ((continuous_weyl _).comp (continuous_weyl _))

theorem exists_summable_exponent (h : IsPeriodMatrix Ω) (S : Mat g ℂ) (c : Fin (g + g) → ℂ) :
    ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧ ∀ᶠ z : ℂ × (Fin (g + g) → ℂ) in 𝓝 0, ∀ m : Fin g → ℤ,
      letI n := (fun i => (m i : ℂ)) + topCharacteristic₂ c + topCharacteristic₂ z.2
      Real.exp (2 * ‖z.1 * (π * I * (n ⬝ᵥ S *ᵥ n))‖) * ‖Complex.exp (exponent Ω (fun i => m i) (z.2 + c))‖ ≤
        b m := by
  obtain ⟨δ, hδ, sum⟩ := Series.exists_summable_mul_exp one_ne_zero h
    ((2⁻¹ : ℂ) • (Ω *ᵥ topCharacteristic₂ c + topCharacteristic₂ c ᵥ* Ω) + bottom c)
  let Φ (z : ℂ × (Fin (g + g) → ℂ)) (v : (Fin g → ℂ) × ℂ) :=
    letI n := v.1 + v.2 • topCharacteristic₂ c + v.2 • topCharacteristic₂ z.2
    2 * ‖z.1 * (π * I * (n ⬝ᵥ S *ᵥ n))‖ + ‖exponent Ω v.1 (v.2 • (z.2 + c)) - exponent Ω v.1 (v.2 • c)‖
  have cont : Continuous fun w : _ × _ => Φ w.1 w.2 := by
    simp only [Φ, exponent]
    fun_prop
  have homogeneous (z v) (s : ℂ) : Φ z (s • v) = ‖s ^ 2‖ * Φ z v := by
    simp only [Φ, mul_add, mul_left_comm _ (2 : ℝ), ← norm_mul, exponent, Prod.smul_fst, Prod.smul_snd,
      _root_.map_smul, smul_assoc, smul_comm (2 : ℂ) s, ← smul_add s, mulVec_smul _ s, dotProduct_smul s,
      smul_dotProduct s]
    simp only [smul_eq_mul]
    ring_nf
  refine ⟨_, sum.mul_left (Real.exp δ * ‖Complex.exp (exponent Ω 0 c)‖), ?_⟩
  filter_upwards [(isCompact_sphere 0 1).eventually_forall_of_forall_eventually (x₀ := 0)
    (P := fun z v => Φ z v ≤ δ) fun v _ => (cont.tendsto' (0, v) 0 (by simp [Φ])).eventually_le_const hδ]
    with z hz m
  set v : (Fin g → ℂ) × ℂ := (fun i => m i, 1) with hv
  have v0 : v ≠ 0 := by simp [hv]
  have square (i) : (m i : ℝ) ^ 2 ≤ Int.cast ∘ m ⬝ᵥ Int.cast ∘ m := by
    simpa [sq] using! Finset.single_le_sum (fun i _ => mul_self_nonneg (m i : ℝ)) (Finset.mem_univ i)
  have nonneg : (0 : ℝ) ≤ Int.cast ∘ m ⬝ᵥ Int.cast ∘ m := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have size : ‖v‖ ^ 2 ≤ 1 + Int.cast ∘ m ⬝ᵥ Int.cast ∘ m := by
    refine (Real.le_sqrt (norm_nonneg _) (by positivity)).1 (max_le ((pi_norm_le_iff_of_nonneg
      (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_) (by simpa [hv]))
    simpa [hv] using le_add_of_nonneg_of_le zero_le_one (square i)
  have bound := hz ((‖v‖⁻¹ : ℂ) • v) (by simp [norm_smul, v0])
  rw [homogeneous, norm_pow, norm_inv, Complex.norm_real, norm_norm, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at bound
  grw [size] at bound
  simp only [Φ, hv, one_smul] at bound
  rw [mul_assoc (Real.exp δ), ← mul_assoc ‖_‖, ← norm_mul, ← exp_exponent]
  simp only [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  grw [← Complex.re_le_norm (_ - _), Complex.sub_re] at bound
  linarith

theorem eventually_hasSum_thetaJet (h : IsPeriodMatrix Ω) (S : Mat g ℂ) (N m β) : ∀ᶠ t : ℂ in 𝓝 0,
    HasSum (fun j => (t ^ j / j.factorial) • (heatOperator S ^ j) (thetaJet Ω 1 N m β))
      (thetaJet (Ω + t • S) 1 N m β) := by
  obtain ⟨a, c, eq⟩ : ∃ a c, ∀ Ω u, thetaGerm Ω N m β u = a * complexWeyl c (complexTheta Ω) u :=
    ⟨_, _, fun _ => congrFun (complexWeyl_complexWeyl ..)⟩
  obtain ⟨b, hb, bound⟩ := exists_summable_exponent h S c
  let w (u : Fin (g + g) → ℂ) := a * Complex.exp (π * I * (c ⬝ᵥ riemannForm ℂ g *ᵥ u))
  have hw (u) : AnalyticAt ℂ w u := by
    refine ContDiffAt.analyticAt ?_
    simp only [w, dotProduct, mulVec]
    fun_prop
  have hf (k : Fin g → ℤ) (u) : AnalyticAt ℂ (fun u => w u * Complex.exp (exponent Ω (k ·) (u + c))) u :=
    (hw u).mul (analyticAt_exponent (Ω := fun _ => Ω) (fun _ _ => analyticAt_const) (by fun_prop) _).cexp
  have series (Ω u) :
      thetaGerm Ω N m β u = ∑' k : Fin g → ℤ, w u * Complex.exp (exponent Ω (k ·) (u + c)) := by
    rw [eq, tsum_mul_left, complexWeyl, ← mul_assoc, complexTheta_eq]
  have joint := analyticAt_thetaGerm (Ω := fun z : ℂ × _ => Ω + z.1 • S) (e := 0) (by simpa)
    (fun _ _ => analyticAt_const.add (analyticAt_fst.mul analyticAt_const)) analyticAt_snd N m β
  filter_upwards [bound.curry_nhds, joint.eventually_analyticAt.curry_nhds] with t bound joint
  simp only [thetaJet_one]
  refine hasSum_taylorSeries_exp (hb.mul_left (‖w 0‖ + 1)) hf
    (fun k u => (analyticAt_quadratic S ((fun i => (k i : ℂ)) + topCharacteristic₂ c) _).comp (topCharacteristic₂.analyticAt u))
    (hasTaylor_thetaGerm h N m β).1 joint.self_of_nhds.curry_right (series Ω) (fun u => ?_) ?_
    (continuous_heatOperator S) fun k => IsMode.heatOperator_pow_taylorSeries ⟨hf k 0, fun u v hv => ?_⟩ S
  · refine (series ..).trans (tsum_congr fun k => ?_)
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [exponent, Function.comp_apply, map_add, add_comm (topCharacteristic₂ u), ← add_assoc, add_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  · filter_upwards [bound, (hw 0).continuousAt.norm.eventually_le_const (lt_add_one _)] with u bound le k
    rw [norm_mul (w u), mul_left_comm]
    exact mul_le_mul le (bound k) (by positivity) (by positivity)
  · simp only [w, mul_assoc a, mul_left_comm _ a, ← Complex.exp_add]
    congr 2
    simp only [riemannForm_eq, exponent, map_add, hv, add_zero]
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring

theorem hasFPowerSeriesAt_thetaJet (h : IsPeriodMatrix Ω) (S : Mat g ℂ) (N m β d) :
    HasFPowerSeriesAt (fun t : ℂ => coeff d (thetaJet (Ω + t • S) 1 N m β))
      (.ofScalars ℂ fun j => coeff d ((heatOperator S ^ j) (thetaJet Ω 1 N m β)) / j.factorial) 0 :=
  hasFPowerSeriesAt_iff.2 <| (eventually_hasSum_thetaJet h S N m β).mono fun t ht => by
    rw [zero_add]
    exact (WithPiTopology.hasSum_iff_hasSum_coeff.1 ht d).congr_fun fun j => by simp; ring

theorem iteratedDeriv_thetaJet (h : IsPeriodMatrix Ω) (S : Mat g ℂ) (N m β d) (j : ℕ) :
    iteratedDeriv j (fun t : ℂ => coeff d (thetaJet (Ω + t • S) 1 N m β)) 0 =
      coeff d ((heatOperator S ^ j) (thetaJet Ω 1 N m β)) := by
  have H := hasFPowerSeriesAt_thetaJet h S N m β d
  simpa [Nat.factorial_ne_zero] using
    congrArg (·.coeff j) (H.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries H)

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
