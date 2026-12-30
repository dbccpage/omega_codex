import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.ExponentialMoments
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.Shtuka₂.Count
open FiniteCoverTheory.Flags MeasureTheory ProbabilityTheory Real
variable {L M : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M]

def laplace (x y : GaussianFoundations.Flag L) (s : ℝ) : ℝ := ∫ p, exp (s * p.1 + p.2) ∂GaussianFoundations.Flag.joint x y

theorem integrable_capped {x y : GaussianFoundations.Flag L} (a : Capped x) (b : Capped y) {f : ℝ × ℝ → ℝ} (c : Continuous f) :
    Integrable f (GaussianFoundations.Flag.joint x y) := by
  obtain ⟨s, t, a⟩ := a
  obtain ⟨u, v, b⟩ := b
  obtain ⟨C, h⟩ := ((isCompact_Icc (a := s) (b := t)).prod (isCompact_Icc (a := u) (b := v))).exists_bound_of_continuousOn c.continuousOn
  refine .of_bound c.aestronglyMeasurable C ?_
  filter_upwards [GaussianFoundations.Flag.ae_fst x y (inCap_iff_val.1 a), GaussianFoundations.Flag.ae_snd x y (inCap_iff_val.1 b)] with p l r using h p ⟨l, r⟩

theorem moment_eq_laplace {x y : GaussianFoundations.Flag L} (a : Capped x) (b : Capped y) : expMoment x y = .ofReal (laplace x y (-1)) := by
  rw [laplace, ofReal_integral_eq_lintegral_ofReal (integrable_capped a b (by fun_prop)) (.of_forall fun _ => (exp_pos _).le), expMoment, differenceLaw,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp only [neg_one_mul, neg_add_eq_sub]

theorem analytic_laplace {x y : GaussianFoundations.Flag L} (a : Capped x) (b : Capped y) : AnalyticOnNhd ℝ (laplace x y) .univ := fun s _ => by
  let ν := (GaussianFoundations.Flag.joint x y).withDensity fun p => .ofReal (exp p.2)
  have e : laplace x y = mgf Prod.fst ν := funext fun s => by
    rw [mgf, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    simp [laplace, exp_add, exp_nonneg, mul_comm]
  have all : integrableExpSet Prod.fst ν = .univ := Set.eq_univ_of_forall fun s =>
    (integrable_withDensity_iff (by fun_prop) (by simp)).2 (integrable_capped a b (by simp only [ENNReal.toReal_ofReal (exp_nonneg _)]; fun_prop))
  exact e ▸ analyticAt_mgf (by simp [all])

theorem laplace_eq (x y : GaussianFoundations.Flag L) {s : ℝ} (h : 0 ≤ s) : laplace x y s = ∫ t, exp t ∂(((s : ℝ) • x) + y).law := by
  have := GaussianFoundations.Flag.integral_joint_comp x y (.mul h) .id fun p => exp (p.1 + p.2)
  rw [GaussianFoundations.Flag.comp_id] at this
  rw [GaussianFoundations.Flag.integral_law_add _ _ exp, GaussianFoundations.Flag.smul_eq _ h, this, laplace]

variable (S : System) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem capped_oplus {x : S.Flag Ω} {y : S.Flag Ω'} (a : Capped x) (b : Capped y) : Capped (S.oplus x y) := by
  obtain ⟨_, _, a⟩ := a; obtain ⟨_, _, b⟩ := b
  rw [S.oplus_eq_map]; exact capped_add (FiniteCoverTheory.Flags.InCap.capped (inCap_map _ a)) (FiniteCoverTheory.Flags.InCap.capped (inCap_map _ b))

theorem integral_exp_oplus (hS : S.Exact) (x : S.Flag Ω) (y : S.Flag Ω') :
    ∫ t, exp t ∂(S.oplus x y).law = (∫ t, exp t ∂x.law) * ∫ t, exp t ∂y.law := by
  have i := S.indep Ω Ω' hS
  rw [S.oplus_eq_map, GaussianFoundations.Flag.integral_law_add _ _ exp, i.factors.joint_eq (i.isIn x) (i.symm.isIn y),
    i.left.law x, i.right.law y, ← integral_prod_mul]
  simp only [exp_add]

theorem moment_oplus (hS : S.Exact) {x x' : S.Flag Ω} {y y' : S.Flag Ω'} (a : Capped x) (a' : Capped x') (b : Capped y) (b' : Capped y') :
    expMoment (S.oplus x y) (S.oplus x' y') = expMoment x x' * expMoment y y' := by
  have c := capped_oplus S a b
  have c' := capped_oplus S a' b'
  rw [moment_eq_laplace a a', moment_eq_laplace b b', moment_eq_laplace c c',
    (analytic_laplace c c').eq_of_eventuallyEq ((analytic_laplace a a').mul (analytic_laplace b b')) (z₀ := 1)]
  · exact ENNReal.ofReal_mul (integral_nonneg fun _ => exp_nonneg _)
  filter_upwards [eventually_ge_nhds one_pos] with s h
  simp only [laplace_eq _ _ h]
  rw [S.dil_oplus, S.oplus_add_oplus₂ _ _ _ _ hS, integral_exp_oplus S hS]

def Power (Ω : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => Power Ω k × Ω

instance (k : ℕ) : Finite (Power Ω k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ k _ => exact inferInstanceAs (Finite (Power Ω k × Ω))

instance (k : ℕ) : Nonempty (Power Ω k) := by
  induction k with
  | zero => exact ⟨()⟩
  | succ k _ => exact inferInstanceAs (Nonempty (Power Ω k × Ω))

def power (f : ℕ → S.Flag Ω) : ∀ k, S.Flag (Power Ω k)
  | 0 => 0
  | k + 1 => S.oplus (power f k) (f k)

theorem capped_power {f : ℕ → S.Flag Ω} (h : ∀ j, Capped (f j)) : ∀ k, Capped (power S f k)
  | 0 => capped_zero
  | k + 1 => capped_oplus S (capped_power h k) (h k)

theorem moment_power_le_prod (hS : S.Exact) {f g : ℕ → S.Flag Ω} (a : ∀ j, Capped (f j)) (b : ∀ j, Capped (g j)) (k : ℕ) :
    expMoment (power S f k) (power S g k) ≤ ∏ j ∈ Finset.range k, expMoment (f j) (g j) := by
  induction k with
  | zero => exact moment_self_le_one (S.total_eq _) _
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact (moment_oplus S hS (capped_power S a k) (capped_power S b k) (a k) (b k)).trans_le (by gcongr)

theorem near_power {f g : ℕ → S.Flag Ω} {η : ℕ → ℝ} (h : ∀ j, Near (η j) (f j) (g j)) (k : ℕ) :
    Near (∑ j ∈ Finset.range k, η j) (power S f k) (power S g k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := (ih.push (S.embed_inl _ Ω)).add ((h k).push (S.embed_inr (Power Ω k) Ω))
    rw [← S.oplus_eq_map, ← S.oplus_eq_map] at this
    exact this

end FiniteCoverTheory.Shtuka₂.Count
