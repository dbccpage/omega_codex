import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.Symbols

noncomputable section
open Filter Topology Asymptotics Bornology MeasureTheory
namespace ArtinSoluble.L.Op.Kron
variable {k P : Type} [Field k] {σ : k →+* ℂ} {ϕ : k → ℂ} {F : Filter P} {C R : ℝ}

structure Mean (σ : k →+* ℂ) (ϕ : k → ℂ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  u : I → k
  kill : ∀ l, ∑ i, ϕ (l - u i) = 0
  finite : ∀ R, {l | ϕ l ≠ 0 ∧ ‖σ l‖ ≤ R}.Finite
  cube : Summable fun l => ‖ϕ l‖ * ‖σ l ^ (-3 : ℤ)‖

namespace Mean
attribute [instance] fin ne
variable (D : Mean σ ϕ) {f g : ℂ → ℂ} {a b : ℂ}

include D in
theorem summable_real {h : k → ℝ} (h0 : ∀ l, 0 ≤ h l) (le : ∀ l, R < ‖σ l‖ → h l ≤ C * ‖σ l ^ (-3 : ℤ)‖) : Summable fun l => ‖ϕ l‖ * h l :=
  (D.cube.mul_left C).of_norm_bounded_eventually ((D.finite R).eventually_cofinite_notMem.mono fun l hl => by
    by_cases e : ϕ l = 0
    · simp [e]
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (h0 l), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le l (not_le.1 fun h => hl ⟨e, h⟩)) (norm_nonneg _))

include D in
theorem summable (h : Dec C R f) : Summable fun l => ϕ l * f (σ l) :=
  (D.summable_real (fun _ => norm_nonneg _) fun l => h (σ l)).of_norm_bounded fun _ => norm_mul_le ..

theorem dec_shift (h : Dec C R f) (v : ℂ) : (fun x => f (x + v)) =O[cobounded ℂ] (· ^ (-3 : ℤ)) :=
  (IsBigO.of_bound (g := fun x => (x + v) ^ (-3 : ℤ)) C ((far (R + ‖v‖)).mono fun x hx => h _ (by linarith [norm_le_add_norm_add x v]))).trans
    (.of_bound 2 ((zpow_near _ _).mono fun _ h => h v le_rfl))

def Has (f : ℂ → ℂ) (a : ℂ) : Prop := ∀ᶠ N : ℕ in atTop, HasSum (fun l => ϕ l * (T (σ ∘ D.u) ^ N) f (σ l)) a

def reg (f : ℂ → ℂ) : ℂ := Classical.epsilon (D.Has f)

theorem has_of_dec {N : ℕ} (h : Dec C R ((T (σ ∘ D.u) ^ N) f)) : D.Has f (∑' l, ϕ l * (T (σ ∘ D.u) ^ N) f (σ l)) := by
  refine eventually_atTop.2 ⟨N, Nat.le_induction (D.summable h).hasSum fun M le ih => ?_⟩
  have : ∀ i, ∃ b, HasSum (fun l => ϕ l * (T (σ ∘ D.u) ^ M) f (σ l + σ (D.u i))) b := fun i => by
    obtain ⟨J, _, c, v, e⟩ := T_pow (σ ∘ D.u) (M - N)
    simp only [← pow_sub_mul_pow _ le, Module.End.mul_apply, e, Finset.mul_sum, mul_left_comm (ϕ _), add_assoc]
    refine summable_sum fun j _ => .mul_left _ ?_
    obtain ⟨C, b⟩ := (dec_shift h (σ (D.u i) + v j)).bound
    obtain ⟨R, -, b⟩ := hasBasis_cobounded_norm.eventually_iff.1 b
    exact (D.summable (R := R) fun x hx => b (x := x) hx.le :)
  choose b hb using this
  have z : ∑ i, b i = 0 := (hasSum_sum fun i _ => (Equiv.subRight (D.u i)).hasSum_iff.2 (hb i)).unique (by simp [← Finset.sum_mul, D.kill])
  have := (hasSum_sum (s := .univ) fun i _ => ih.sub (hb i)).mul_left (Fintype.card D.I : ℂ)⁻¹
  rw [Finset.sum_sub_distrib, z, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by simp)] at this
  exact this.congr_fun fun l => by simp only [T_succ, ← mul_sub, ← Finset.mul_sum]; exact mul_left_comm ..

namespace Has
variable {D} (h : D.Has f a)
include h

theorem eq : D.reg f = a := let ⟨_, x, y⟩ := (Eventually.and (Classical.epsilon_spec (p := D.Has f) ⟨a, h⟩) h).exists; x.unique y

theorem add (h' : D.Has g b) : D.Has (f + g) (a + b) := (Eventually.and h h').mono fun N e => by simpa [mul_add] using e.1.add e.2
theorem smul (c : ℂ) : D.Has (c • f) (c * a) := Eventually.mono h fun N e => by simpa [mul_left_comm] using e.mul_left c

theorem shift {x} (per : Function.Periodic ϕ x) : D.Has (fun z => f (σ x + z)) a := Eventually.mono h fun N h => by
  obtain ⟨J, _, c, v, e⟩ := T_pow (σ ∘ D.u) N
  exact ((Equiv.addRight x).hasSum_iff.2 h).congr_fun fun l => by simp [e, per l, add_assoc, add_left_comm]

theorem mean : D.Has (∑ i, fun z => f (σ (D.u i) + z)) 0 := by
  have t : D.Has (T (σ ∘ D.u) f) a := (tendsto_add_atTop_nat 1).eventually h
  refine (congrArg₂ D.Has (funext fun z => ?_) (by simp)).mp ((h.add (t.smul (-1))).smul (Fintype.card D.I))
  simp [T, add_comm z, mul_add]

end Has

theorem has_zero : D.Has 0 0 := .of_forall (by simp)

theorem has_sum {J : Type} (s : Finset J) {f : J → ℂ → ℂ} {a : J → ℂ} (h : ∀ j, D.Has (f j) (a j)) : D.Has (∑ j ∈ s, f j) (∑ j ∈ s, a j) :=
  Finset.sum_hom_rel D.has_zero fun j _ _ => (h j).add

theorem has_sym {f : P → ℂ → ℂ} (h : f ∈ sym F) : ∀ᶠ a in F, D.Has (f a) (D.reg (f a)) :=
  let ⟨_, _, _, h⟩ := (sym_dec h (σ ∘ D.u)).exists; h.mono fun _ h => (D.has_of_dec h).eq ▸ D.has_of_dec h

theorem integral [Countable k] {f : ℝ → ℂ → ℂ} (s : (fun t : ℝ => ((1 + t ^ 2 : ℝ) : ℂ) • f t) ∈ sym (𝓟 (.Ioi 0)))
    (int : ∀ x, IntegrableOn (f · x) (.Ioi 0)) : IntegrableOn (fun t => D.reg (f t)) (.Ioi 0) ∧
      D.Has (fun x => ∫ t in .Ioi 0, f t x) (∫ t in .Ioi 0, D.reg (f t)) := by
  refine (eventually_and.1 ((sym_dec s (σ ∘ D.u)).mono fun N ⟨C, R, h⟩ => ?_)).imp_left eventually_const.1
  have dec : ∀ᵐ t ∂volume.restrict (.Ioi 0), Dec ((1 + t ^ 2)⁻¹ * C) R ((T (σ ∘ D.u) ^ N) (f t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x hx => by
      have := eventually_principal.1 h t ht x hx
      rwa [map_smul, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg (by positivity), ← le_inv_mul_iff₀ (by positivity), ← mul_assoc] at this
  obtain ⟨J, _, c, v, e⟩ := T_pow (σ ∘ D.u) N
  have i1 : ∀ l, IntegrableOn (fun t => ϕ l * (T (σ ∘ D.u) ^ N) (f t) (σ l)) (.Ioi 0) := fun l => by
    simp only [e]; exact (integrable_finset_sum _ fun j _ => (int _).const_mul _).const_mul _
  have i2 : Summable fun l => ∫ t in .Ioi 0, ‖ϕ l * (T (σ ∘ D.u) ^ N) (f t) (σ l)‖ := by
    simp only [norm_mul, integral_const_mul]
    exact D.summable_real (R := R) (fun _ => by positivity) fun l hl => (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((integrable_inv_one_add_sq.restrict.mul_const C).mul_const _) (dec.mono fun t h => h _ hl)).trans_eq (integral_mul_const ..)
  have eq := dec.mono fun t h => (D.has_of_dec h).eq
  refine ⟨Integrable.congr ⟨?_, ?_⟩ (EventuallyEq.symm eq), integral_congr_ae eq ▸ (hasSum_integral_of_summable_integral_norm i1 i2).congr_fun fun l => ?_⟩
  · exact (AEMeasurable.tsum fun l => (i1 l).1.aemeasurable).aestronglyMeasurable
  · refine (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt ?_
    rw [lintegral_tsum fun l => (i1 l).1.enorm]
    exact (tsum_congr fun l => (ofReal_integral_norm_eq_lintegral_enorm (i1 l)).symm).trans_lt i2.tsum_ofReal_lt_top
  · simp only [e, integral_const_mul, integral_finset_sum _ fun j _ => (int (σ l + v j)).const_mul (c j)]

theorem hasDerivAt {f f' : ℂ → ℂ → ℂ} {z} (s : f ∈ sym (𝓝 z)) (s' : f' ∈ sym (𝓝 z)) (d : ∀ᶠ w in 𝓝 z, ∀ x, HasDerivAt (f · x) (f' w x) w) :
    HasDerivAt (fun w => D.reg (f w)) (D.reg (f' z)) z := by
  obtain ⟨N, ⟨_, _, h⟩, C, R, h'⟩ := ((sym_dec s (σ ∘ D.u)).and (sym_dec s' (σ ∘ D.u))).exists
  rw [(D.has_of_dec h'.self_of_nhds).eq]
  refine .congr_of_eventuallyEq ?_ (h.mono fun _ h => (D.has_of_dec h).eq)
  obtain ⟨J, _, c, v, e⟩ := T_pow (σ ∘ D.u) N
  generalize T (σ ∘ D.u) ^ N = A at *
  replace d : ∀ᶠ w in 𝓝 z, ∀ x, HasDerivAt (fun w => A (f w) x) (A (f' w) x) w := d.mono fun w d x => by
    simp only [e]; exact .fun_sum fun j _ => (d _).const_mul _
  have ct : ∀ x, ContinuousAt (fun w => A (f' w) x) z := fun x => (Complex.analyticAt_iff_eventually_differentiableAt.2
    (d.mono fun _ d => (d x).differentiableAt)).deriv.continuousAt.congr (d.mono fun _ d => (d x).deriv)
  obtain ⟨ε, e0, H⟩ := Metric.eventually_nhds_iff_ball.1 (d.and (h'.and ((D.finite R).eventually_all.2 fun l _ =>
    (ct (σ l)).norm.tendsto.eventually_le_const (lt_add_one _))))
  refine hasDerivAt_tsum_of_isPreconnected (D.summable_real (h := fun l => if R < ‖σ l‖ then |C| * ‖σ l ^ (-3 : ℤ)‖ else ‖A (f' z) (σ l)‖ + 1)
    (fun _ => by positivity) fun l h => (if_pos h).le) Metric.isOpen_ball (convex_ball z ε).isPreconnected
    (fun l w hw => ((H w hw).1 (σ l)).const_mul (ϕ l)) (fun l w hw => ?_) (Metric.mem_ball_self e0) (D.summable h.self_of_nhds) (Metric.mem_ball_self e0)
  by_cases a : ϕ l = 0
  · simp [a]
  refine norm_mul_le_of_le le_rfl ?_
  split_ifs with b
  exacts [((H w hw).2.1 _ b).trans (by gcongr; exact le_abs_self C), (H w hw).2.2 l ⟨a, not_lt.1 b⟩]

theorem split {f f' : ℂ → ℂ → ℂ} (s : ∀ z, f ∈ sym (𝓝 z)) (s' : ∀ z, f' ∈ sym (𝓝 z)) (d : ∀ w x, ‖w‖ < ‖x‖ → HasDerivAt (f · x) (f' w x) w) (z) :
    ∃ (S : Finset k) (g : ℂ → ℂ), (∀ l ∈ S, ϕ l ≠ 0) ∧ AnalyticAt ℂ g z ∧ (∀ w, D.reg (f w) = g w + ∑ l ∈ S, ϕ l * f w (σ l)) ∧
      D.reg (f' z) = deriv g z + ∑ l ∈ S, ϕ l * f' z (σ l) := by
  obtain ⟨R, hR⟩ := bd_id z
  let cut (f : ℂ → ℂ → ℂ) w x := if R < ‖x‖ then f w x else 0
  have sy : ∀ {f w}, f ∈ sym (𝓝 w) → cut f ∈ sym (𝓝 w) := fun ⟨m, h⟩ => ⟨m, h.congr le_rfl (((far R).prod_inr _).mono fun _ h => (if_pos h).symm)⟩
  have eq : ∀ {f w}, f ∈ sym (𝓝 w) → D.reg (f w) = D.reg (cut f w) + ∑ l ∈ (D.finite R).toFinset, ϕ l * f w (σ l) := fun {f w} h => by
    have := ((D.has_sym (sy h)).self_of_nhds.add (D.has_of_dec (N := 0) (C := 0) (R := R) (f := f w - cut f w) fun x hx => by simp [cut, hx])).eq
    rw [add_sub_cancel] at this
    rw [this, sum_eq_tsum_indicator]
    refine congrArg _ (tsum_congr fun l => ?_)
    by_cases a : ϕ l = 0 <;> by_cases b : R < ‖σ l‖ <;> simp [cut, Set.indicator, ← not_lt, a, b]
  have der : ∀ᶠ w in 𝓝 z, HasDerivAt (fun w => D.reg (cut f w)) (D.reg (cut f' w)) w := hR.eventually_nhds.mono fun w h =>
    D.hasDerivAt (sy (s w)) (sy (s' w)) (h.mono fun w h x => by simp only [cut]; split_ifs with a; exacts [d w x (h.trans_lt a), hasDerivAt_const ..])
  exact ⟨_, _, fun l h => ((D.finite R).mem_toFinset.1 h).1, Complex.analyticAt_iff_eventually_differentiableAt.2 (der.mono fun _ h => h.differentiableAt),
    fun w => eq (s w), der.self_of_nhds.deriv ▸ eq (s' z)⟩

end Mean
end ArtinSoluble.L.Op.Kron
