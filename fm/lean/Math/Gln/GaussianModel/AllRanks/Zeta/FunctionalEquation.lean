import Gln.GaussianModel.AllRanks.CuspForms.RapidDecay
import Gln.GaussianModel.AllRanks.CuspForms.Dual
import Gln.GaussianModel.AllRanks.ThetaLift.SingularTerms
import Gln.GaussianModel.AllRanks.Zeta.ShortBasisConvergence
import Gln.GaussianModel.AllRanks.Zeta.Holomorphic

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Module (finrank)

variable {n a b N k : ℕ} {E : Type} [Field E] [NumberField E] {F : Mat n n E → ℂ} {Φ : Mat a b E → ℂ} {f : GA n E → ℂ} {z : ℂ}

def tilde (Φ : Mat a b E → ℂ) (X : Mat a b E) : ℂ := hat Φ Xᵀ

def thetaSum (Φ : Mat a b E → ℂ) (g : GA b E) : ℂ := ∑' t : Matrix (Fin a) (Fin b) E, Φ (rationalMatrix t * g.1)

def mirror (F : Mat n n E → ℂ) (x : GA n E) : ℂ := power (-n) x * tilde F (dual x).1

def kernel (F : Mat n n E → ℂ) (x : GA n E) : ℂ := if detPos x ≤ 0 then F x.1 else mirror F x

def zeta (F : Mat n n E → ℂ) (f : GA n E → ℂ) (z : ℂ) : ℂ := ∫ x, power z x * kernel F x * f x ∂.haar

def op (F : Mat n n E → ℂ) (z : ℂ) (f : GA n E → ℂ) (g : GA n E) : ℂ := zeta F (fun x => f (g * x)) z

structure Under (N k : ℕ) (C : ℝ) (Φ : Mat a b E → ℂ) : Prop where
  nonneg : 0 ≤ C
  direct (X) : ‖Φ X‖ ≤ C * major N k X
  dual (X) : ‖tilde Φ X‖ ≤ C * major N k X

theorem power_add (z w) (x : GA n E) : power (z + w) x = power z x * power w x := by simp only [power, ← Complex.exp_add]; congr 1; ring
theorem power_mul (z) (x y : GA n E) : power z (x * y) = power z x * power z y := by simp [power, mul_add, Complex.exp_add]
@[simp] theorem power_zero (x : GA n E) : power 0 x = 1 := by simp [power]
@[simp] theorem power_one (z) : power z (1 : GA n E) = 1 := by simp [power]
@[simp] theorem power_global (z) (γ : GL (Fin n) E) : power z (global γ) = 1 := by simp [power]
theorem power_dual (z) (x : GA n E) : power z (dual x) = power (-z) x := by simp [power]
theorem power_inv (z) (x : GA n E) : power z x⁻¹ = power (-z) x := by simp [power]
theorem power_ne_zero (z) (x : GA n E) : power z x ≠ 0 := Complex.exp_ne_zero _
theorem power_eq (z) (x : GA n E) : power z x = (detNorm x : ℂ) ^ z := by rw [detNorm_cpow, power]; congr 1; ring

theorem bruhat_tilde (h : IsBruhat Φ) : IsBruhat (tilde Φ) := Bruhat.fourier h
theorem tilde_tilde (h : IsBruhat Φ) (X) : tilde (tilde Φ) X = Φ (-X) := Bruhat.inversion h fun p => X p.1 p.2

theorem thetaSum_eq (Φ : Mat a b E → ℂ) (g) : thetaSum Φ g = Edge.theta Φ 1 g := by simp [thetaSum, Edge.theta]

theorem thetaSum_global (Φ : Mat a b E → ℂ) (γ g) : thetaSum Φ (global γ * g) = thetaSum Φ g :=
  .trans (by simp only [thetaSum, Edge.onRight_apply, Edge.rationalMatrix_mul₃, Edge.rationalMatrix_val, Units.val_mul, Matrix.mul_assoc]) ((Edge.onRight γ).tsum_eq _)

theorem thetaSum_tilde (h : IsBruhat Φ) (g) : thetaSum Φ g = power (-a) g * thetaSum (tilde Φ) (dual g) := by
  rw [thetaSum_eq, h.theta_eq, Edge.theta, ← (transposeAddEquiv (Fin a) (Fin b) E).toEquiv.tsum_eq]
  congr 1
  · simp [power]
  · exact tsum_congr fun t => by rw [Units.val_one, Matrix.mul_one, tilde, transpose_mul]; rfl

theorem major_transpose (X : Mat a b E) : major N k Xᵀ = major N k X := (Equiv.prodComm _ _).prod_comp fun p : Fin a × Fin b => envelope N k (X p.1 p.2)

theorem major_of_dvd {M} (d : N ∣ M) (X : Mat a b E) : major N k X ≤ major M k X := by
  simpa using major_le (k := k) (X := X) (Y := X) zero_le_one (fun h i j => integral_of_dvd (h i j) d) (by simp)

theorem exists_under (h : IsBruhat Φ) : ∃ N ≠ 0, ∀ k, ∃ C, Under N k C Φ := by
  obtain ⟨N, ne, c⟩ := exists_major h.rapid
  obtain ⟨M, me, d⟩ := exists_major (bruhat_tilde h).rapid
  refine ⟨N * M, by positivity, fun k => ?_⟩
  obtain ⟨C, p, c⟩ := c k
  obtain ⟨D, q, d⟩ := d k
  exact ⟨max C D, by positivity, fun X => (c X).trans (mul_le_mul (by simp) (major_of_dvd (by simp) X) (major_nonneg ..) (by positivity)),
    fun X => (d X).trans (mul_le_mul (by simp) (major_of_dvd (by simp) X) (major_nonneg ..) (by positivity))⟩

theorem continuous_mirror (h : IsBruhat F) : Continuous (mirror F) :=
  (continuous_power _).mul ((bruhat_tilde h).rapid.continuous.comp (Units.continuous_val.comp continuous_dual))

theorem measurable_kernel (h : IsBruhat F) : Measurable (kernel F) :=
  .ite (isClosed_le continuous_detPos continuous_const).measurableSet (h.rapid.continuous.comp Units.continuous_val).measurable (continuous_mirror h).measurable

theorem dominated_power {μ : Measure (GA n E)} {u v : GA n E → ℂ} (i : ∀ᶠ w in 𝓝 z, Integrable (fun x => power w x * u x * v x) μ) :
    Dominated (fun x w => power w x * u x * v x) μ z :=
  dominated_exp continuous_detPos.neg.measurable (fun x w => by simp [power, mul_assoc]) i

theorem eq_of_large {u v : ℂ → ℂ} (p : Differentiable ℂ u) (q : Differentiable ℂ v) {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → u s = v s) : u = v :=
  AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (σ + 1 : ℂ)) (fun z _ => p.analyticAt z) (fun z _ => q.analyticAt z)
    ((continuousAt_const.eventually_lt Complex.continuous_re.continuousAt (by simp)).mono h)

section

variable [NeZero n]

theorem integrable_power (r : IsRapid F) (l : n < z.re) : Integrable (fun x => power z x * F x.1) .haar := by
  obtain ⟨N, ne, c⟩ := exists_major r
  obtain ⟨k, i⟩ := integrable_major (E := E) ne l
  obtain ⟨C, p, c⟩ := c k
  refine (i.const_mul C).mono' ((continuous_power z).mul (r.continuous.comp Units.continuous_val)).aestronglyMeasurable (.of_forall fun x => ?_)
  grw [norm_mul, norm_power, c, mul_left_comm]

variable (n E) in
theorem exists_bulk (ne : N ≠ 0) (R : ℝ) (K : ℕ) : ∃ k b, Integrable b .haar ∧ 0 ≤ b ∧ ∀ {F C}, Under N k C F → ∀ z, ‖z‖ ≤ R → ∀ x g : GA n E,
    ‖power z x * kernel F x‖ * height g ^ K ≤ C * (b x * height (g * x) ^ K) := by
  obtain ⟨k, b, i, p, h⟩ := exists_tail n E ne (R + n) K
  refine ⟨k, fun x => b x + b x⁻¹, i.add i.comp_inv, fun x => add_nonneg (p _) (p _), fun {F C} u z l x g => ?_⟩
  have r := abs_le.1 ((Complex.abs_re_le_norm z).trans l)
  have := u.nonneg; have := height_pos g; have := height_pos (g * x)
  dsimp only [kernel]; split_ifs with s
  · have := major_nonneg N k x.1
    grw [← show 0 ≤ b x⁻¹ from p _, add_zero, ← h x g _ s (.inl rfl), norm_mul, norm_power, u.direct,
      show -z.re * detPos x ≤ -(R + n) * detPos x by nlinarith [n.cast_nonneg (α := ℝ)]]
    apply le_of_eq; ring
  · have := major_nonneg N k x⁻¹.1
    grw [← show 0 ≤ b x from p _, zero_add, ← h x⁻¹ g (g * x) (by simp; linarith) (.inr (by simp)), mirror, ← mul_assoc, ← power_add, norm_mul, norm_power, u.dual,
      coe_dual, major_transpose, show -(z + -n).re * detPos x ≤ -(R + n) * detPos x⁻¹ by simp; nlinarith]
    apply le_of_eq; ring

theorem integrable_kernel (h : IsBruhat F) (z) : Integrable (fun x => power z x * kernel F x) .haar := by
  obtain ⟨N, ne, u⟩ := exists_under h
  obtain ⟨k, b, i, -, l⟩ := exists_bulk n E ne ‖z‖ 0
  obtain ⟨C, u⟩ := u k
  exact (i.const_mul C).mono' ((continuous_power z).measurable.mul (measurable_kernel h)).aestronglyMeasurable (.of_forall fun x => by simpa using l u z le_rfl x 1)

theorem dominated_zeta (h : IsBruhat F) (c : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) (z) : Dominated (fun x z => power z x * kernel F x * f x) .haar z :=
  have ⟨_, b⟩ := b; dominated_power (.of_forall fun w => (integrable_kernel h w).mul_bdd c.aestronglyMeasurable (.of_forall b))

theorem differentiable_zeta (h : IsBruhat F) (c : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) : Differentiable ℂ (zeta F f) :=
  differentiable_integral (dominated_zeta h c b)

theorem differentiable_op (h : IsBruhat F) (c : IsCusp f) (g) : Differentiable ℂ (op F · f g) :=
  differentiable_zeta h (c.continuous.comp (continuous_const_mul g)) (c.bounded.imp fun _ b _ => b _)

theorem isCusp_op (h : IsBruhat F) (c : IsCusp f) (z) : IsCusp (op F z f) := c.integral (integrable_kernel h z) measurable_id

theorem op_le (d : Decays f) (ne : N ≠ 0) (R : ℝ) (K : ℕ) : ∃ k B, ∀ {F C}, Under N k C F → ∀ z, ‖z‖ ≤ R → ∀ g, height g ^ K * ‖op F z f g‖ ≤ C * B := by
  obtain ⟨k, b, i, p, l⟩ := exists_bulk n E ne R K
  obtain ⟨A, d⟩ := d K
  refine ⟨k, ∫ x, b x * A ∂.haar, fun {F C} u z r g => ?_⟩
  have := u.nonneg; have := height_pos g
  grw [op, zeta, norm_integral_le_integral_norm, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) ((i.mul_const A).const_mul C) (.of_forall fun x => ?_)
  have : 0 ≤ b x := p x
  dsimp only
  grw [norm_mul, ← mul_assoc, mul_comm (_ ^ K), l u z r, mul_assoc, mul_assoc, d]

theorem decays_op (h : IsBruhat F) (d : Decays f) (z) : Decays (op F z f) := fun K =>
  have ⟨_, ne, u⟩ := exists_under h; have ⟨k, _, l⟩ := op_le d ne ‖z‖ K; have ⟨_, u⟩ := u k; ⟨_, l u z le_rfl⟩

end

variable (two : 2 ≤ n) (h : IsBruhat F) (c : IsCusp f) {η : ℝ → ℂ}

include c in
theorem isTame (d : Decays f) (m : Measurable η) (b : ∃ C, ∀ p, ‖η p‖ ≤ C) (k : HasCompactSupport η) : Edge.IsTame fun g => η (detPos g) * f g :=
  Edge.IsCusp.isTame ⟨c.continuous.measurable, c.left, c.cuspidal⟩ ((decays_iff c.left).1 d) m b k

include two h c

theorem reflect_tame (d : Decays f) (m : Measurable η) (b : ∃ C, ∀ p, ‖η p‖ ≤ C) (k : HasCompactSupport η) :
    ∫ x, η (detPos x) * (F x.1 - mirror F x) * f x ∂.haar = 0 := by
  have : NeZero n := .of_gt two
  have t := isTame c d m b k
  have t' := (isTame (η := (η <| -·)) c.dual d.dual (m.comp measurable_neg) (b.imp fun _ b _ => b _) (k.comp_homeomorph (.neg ℝ))).power n
  have r := (bruhat_tilde h).rapid
  have i := preserving_dual.integrable_comp_of_integrable (t'.integrable r)
  have e := (t'.pairs_theta two r).eq
  rw [← integral_dual, ← integral_vol_dual fun γ g => by
    rw [← thetaSum, thetaSum_global, thetaSum]; exact congrArg (· * _) (t'.left γ g)] at e
  simp only [Function.comp_def, power_dual, detPos_dual, neg_neg, dual_dual] at e i
  have := (integral_sub (t.integrable h.rapid) i).trans <| sub_eq_zero.2 <| (t.pairs_theta two h.rapid).eq.symm.trans <| .trans (by
    congr 1; ext g; rw [← thetaSum, thetaSum_tilde h, thetaSum]; ring) e
  rw [← this]; congr 1; ext x; rw [mirror]; ring

theorem reflect (m : Measurable η) (i : Integrable (fun x => η (detPos x) * (F x.1 - mirror F x)) .haar) :
    ∫ x, η (detPos x) * (F x.1 - mirror F x) * f x ∂.haar = 0 := by
  obtain ⟨φ, d, ⟨C, b⟩, t⟩ := c.exists_tendsto
  let θ (j : ℕ) (u : ℝ) := if ‖u‖ ≤ j ∧ ‖η u‖ ≤ j then η u else 0
  have k (j) : Measurable (θ j) := .ite ((measurableSet_le measurable_norm measurable_const).inter (measurableSet_le m.norm measurable_const)) m measurable_const
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (F := fun j x => θ j (detPos x) * (F x.1 - mirror F x) * φ j x) _
    (fun j => ?_) (i.norm.mul_const C) (fun j => .of_forall fun x => ?_) (.of_forall fun x => ((t x).const_mul _).congr' ?_))
    (tendsto_const_nhds.congr fun j => (reflect_tame two h (d j).1 (d j).2.1 (k j) ⟨j, fun u => ?_⟩
      (.intro (isCompact_closedBall 0 j) fun u o => ite_eq_right fun a => o (by simpa using a.1))).symm)
  · exact ((((k j).comp continuous_detPos.measurable).mul ((h.rapid.continuous.comp Units.continuous_val).sub (continuous_mirror h)).measurable).mul
      (d j).1.continuous.measurable).aestronglyMeasurable
  · simp only [norm_mul, θ]; gcongr
    · split_ifs <;> simp
    · apply b
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max ‖detPos x‖ ‖η (detPos x)‖)] with j l
    simp only [θ, ite_eq_left (max_le_iff.1 l)]
  · simp only [θ]; split_ifs with a; exacts [a.2, by simp]

theorem zeta_eq (l : n < z.re) : zeta F f z = ∫ x, power z x * F x.1 * f x ∂.haar := by
  have : NeZero n := .of_gt two
  have i := integrable_power h.rapid l
  have j := integrable_kernel h z
  have e (x : GA n E) : (if detPos x ≤ 0 then 0 else Complex.exp (-z * detPos x)) * (F x.1 - mirror F x) = power z x * F x.1 - power z x * kernel F x := by
    unfold kernel power; split_ifs <;> ring
  have := reflect two h c (η := fun u => if u ≤ 0 then 0 else Complex.exp (-z * u)) (.ite measurableSet_Iic measurable_const (by fun_prop))
  simp only [e, sub_mul] at this
  exact (sub_eq_zero.1 ((integral_sub (c.integrable i measurable_id) (c.integrable j measurable_id)).symm.trans (this (i.sub j)))).symm

theorem zeta_dual (z) : zeta F f z = zeta (tilde F) (fun g => f (dual g)) (n - z) := by
  have : NeZero n := .of_gt two
  suffices (zeta F f <| n - ·) = zeta (tilde F) fun g => f (dual g) by simp [← this]
  refine eq_of_large (σ := n) ((differentiable_zeta h c.1 c.2).comp (by fun_prop)) (differentiable_zeta (bruhat_tilde h) c.dual.1 c.dual.2) fun z l => ?_
  have q (x) : power z (dual x) * tilde F (dual x).1 = power (n - z) x * mirror F x := by rw [mirror, ← mul_assoc, ← power_add, power_dual]; congr 2; ring
  have i := preserving_dual.integrable_comp_of_integrable (integrable_power (bruhat_tilde h).rapid l)
  have j := integrable_kernel h (n - z)
  rw [zeta_eq two (bruhat_tilde h) c.dual l, ← integral_dual]
  have e (x : GA n E) : (if detPos x ≤ 0 then Complex.exp (-(n - z) * detPos x) else 0) * (F x.1 - mirror F x) =
      power (n - z) x * kernel F x - power (n - z) x * mirror F x := by unfold kernel power; split_ifs <;> ring
  have := reflect two h c (η := fun u => if u ≤ 0 then Complex.exp (-(n - z) * u) else 0) (.ite measurableSet_Iic (by fun_prop) measurable_const)
  simp only [e] at this
  simp only [sub_mul, q, Function.comp_def, dual_dual] at this i ⊢
  exact sub_eq_zero.1 ((integral_sub (c.integrable j measurable_id) (c.integrable i measurable_id)).symm.trans (this (j.sub i)))

end Grand.Jacquet
