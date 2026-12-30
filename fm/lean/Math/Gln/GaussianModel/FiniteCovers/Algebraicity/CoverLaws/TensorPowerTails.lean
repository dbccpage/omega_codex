import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.GateIdentities
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.GaussianTails
import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Gate
open Shtuka₂ FiniteCoverTheory.Flags MeasureTheory Real Av
variable {Ω Ω' Ξ Ω₀ Ω₁ A' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]
  [Finite Ω₀] [Nonempty Ω₀] [Finite Ω₁] [Nonempty Ω₁] [Finite A'] [AddCommGroup A']

section
variable (S : System) (e : Ω × Ω ≃ Ξ)

def twice (y : S.Flag Ω) : S.Flag Ξ := S.move e (S.oplus y y)

def both (Ω' : Type) : (Ω × Ω') × Ω × Ω' ≃ Ξ × Ω' × Ω' := (Equiv.prodProdProdComm ..).trans (e.prodCongr (.refl _))

@[simp] theorem twice_zero : twice S e 0 = 0 := by simp [twice]

theorem twice_refl (y : S.Flag Ω) : twice S (.refl _) y = S.oplus y y := S.move_refl _

theorem move_twice {g : Ω ≃ Ω} {g' : Ξ ≃ Ξ} (k : ∀ x y, g' (e (x, y)) = e (g x, g y)) (y) :
    S.move g' (twice S e y) = twice S e (S.move g y) := by
  simp only [twice, ← S.move_oplus, S.move_move]
  congr 1; ext x; exact k x.1 x.2

variable {S} (h : S.Exact)
include h

theorem twice_oplus (y : S.Flag Ω) (z : S.Flag Ω') : twice S (both e Ω') (S.oplus y z) = S.oplus (twice S e y) (S.oplus z z) := by
  rw [twice, both, ← S.move_move, S.oplus_oplus_comm _ _ h, S.move_oplus, S.move_refl, twice]

theorem move_gate_oplus_twice {f : Ω → A'} {f' : Ξ → A' × A'} (k : ∀ x y, f' (e (x, y)) = (f x, f y)) (y l) :
    S.move (gate f') (S.oplus (twice S e y) (S.oplus l l)) = twice S (both e A') (S.move (gate f) (S.oplus y l)) := by
  rw [← twice_oplus e h]
  exact move_twice S _ (fun x y => by simp [both, k]) _

theorem dist_twice {y z : S.Flag Ω} (k : GaussianFoundations.Flag.mean y = GaussianFoundations.Flag.mean z) : dist (twice S e y) (twice S e z) = √2 * dist y z := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), twice, twice, S.dist_move, S.dist_oplus_sq _ _ _ _ h, k, mul_pow, sq_sqrt zero_le_two]
  ring

theorem fixed_twice {f : Ω → A'} {f' : Ξ → A' × A'} {y l} (a : Function.IsFixedPt (S.move (gate f)) (S.oplus y l))
    (k : ∀ x y, f' (e (x, y)) = (f x, f y)) : Function.IsFixedPt (S.move (gate f')) (S.oplus (twice S e y) (S.oplus l l)) :=
  (move_gate_oplus_twice e h k y l).trans (by rw [a.eq, twice_oplus e h])

theorem twice_zero_oplus (y : S.Flag Ω₁) :
    twice S (both (.refl (Ω₀ × Ω₀)) Ω₁) (S.oplus 0 y) = S.oplus 0 (S.oplus y y) := by rw [twice_oplus _ h, twice_zero]

end

variable {G : Type} [Group G] [Finite G] {W : Marked G} {Good : ℕ → Prop} {A : Finset ℕ} {T : System}
  (red : W.toSystem.Hom T) (X : W.Gates Good A Ω₀ Ω₁ A')

theorem marked_F : MarkedAt W.Split Good A X.F := X.marked.map (·.1)

theorem marked_L : MarkedAt W.Split Good A X.L := X.marked.map (·.2.1)

theorem marked_f : MarkedAt W.Split Good A (W.gated X.L X.f) := X.marked.map fun x => W.move (gate x.2.2.1) (W.oplus 0 x.2.1)

theorem marked_m : MarkedAt W.Split Good A (W.gated X.L X.m) := X.marked.map fun x => W.move (gate x.2.2.2) (W.oplus 0 x.2.1)

theorem mean_av_L_eq_zero : GaussianFoundations.Flag.mean (av X.L) = 0 := by simp [mean_av (marked_L X).isMarking, (X.chart_L _).len_eq]

def double : W.Gates Good A (Ω₀ × Ω₀) (Ω₁ × Ω₁) (A' × A') where
  F v := W.oplus (X.F v) (X.F v)
  L v := W.oplus (X.L v) (X.L v)
  f v := Prod.map (X.f v) (X.f v)
  m v := Prod.map (X.m v) (X.m v)
  γ x := (X.γ x.1).prodCongr (X.γ x.2)
  Δ := X.Δ
  Δ_pos := X.Δ_pos
  marked := X.marked.map (fun x => (W.oplus x.1 x.1, W.oplus x.2.1 x.2.1, Prod.map x.2.2.1 x.2.2.1, Prod.map x.2.2.2 x.2.2.2))
    (by simpa using ⟨rfl, rfl⟩)
  chart_F v := (X.chart_F v).oplus (X.chart_F v)
  chart_L v := (X.chart_L v).oplus (X.chart_L v)
  plain v v' := by
    rw [← twice_refl _ (X.F v'), ← W.zero_oplus_zero]
    exact fixed_twice _ W.exact (X.plain v v') fun _ _ => rfl
  plain' v v' := by
    rw [← twice_zero_oplus W.exact, ← W.zero_oplus_zero]
    exact fixed_twice _ W.exact (X.plain' v v') fun _ _ => rfl
  graded v := by
    rw [← W.oplus_whole, ← twice_refl _ (W.whole ..)]
    exact fixed_twice _ W.exact (X.graded v) fun _ _ => rfl
  graded' v := by
    rw [← W.oplus_whole, ← twice_zero_oplus W.exact]
    exact fixed_twice _ W.exact (X.graded' v) fun _ _ => rfl

theorem gated_double (f : ℕ × G → Ω → A') : W.gated (double X).L (fun v => Prod.map (f v) (f v)) =
    fun v => twice W.toSystem (both (.refl _) A') (W.gated X.L f v) :=
  funext fun v => Eq.trans (by rw [twice_zero]; rfl) (move_gate_oplus_twice _ W.exact (f' := Prod.map (f v) (f v)) (fun _ _ => rfl) 0 (X.L v))

theorem average_double_eq_oplus : av (double X).L = W.oplus (av X.L) (av X.L) := W.average_oplus (marked_L X).isMarking (marked_L X).isMarking

def defect : ℝ := ‖av X.L‖ ^ 2 - ‖av (W.gated X.L X.m)‖ ^ 2

theorem defect_double : defect (double X) = 2 * defect X := by
  have m := (marked_m X).isMarking
  rw [defect, defect, average_double_eq_oplus, show W.gated _ (double X).m = _ from gated_double X X.m]
  simp only [twice]
  rw [W.average_move _ (m.map₂ m W.oplus), W.average_oplus m m, W.size_move, W.size_oplus_sq _ _ W.exact, W.size_oplus_sq _ _ W.exact, mean_av_L_eq_zero,
    show GaussianFoundations.Flag.mean (av (W.gated X.L X.m)) = 0 by simp [mean_av m, Marked.gated, (X.chart_L _).len_eq]]
  ring

structure Hyp (z : W.Flag A') (ε D η b : ℝ) : Prop where
  size_le : (mass fun v => ‖X.F v‖) ≤ b * η
  lifts : ∀ s ∈ Set.Icc (1 : ℝ) 2, X.Lifts s η
  agree : ∀ s > 0, ∀ σ, dist (red.flag (W.oplus (0 : W.Flag Ω₀) (translateAverage X.F s σ)))
    (red.flag (W.move (.prodCongrRight X.γ) (W.oplus 0 (translateAverage X.F s σ)))) ≤ η
  height_z : height z ≠ ⊤
  len_z : GaussianFoundations.Flag.mean z = 0
  price : GaussianFoundations.Flag.pair z (av X.L) - (loc (W.gated X.L X.f) (W.oplus 0 z) - (height z).toReal) ≤ ε * D ^ 2

variable {red X} in
theorem Hyp.double {z ε D η b} (h : Hyp red X z ε D η b) (ex : T.Exact) :
    Hyp red (double X) (W.oplus z z) ε (√2 * D) (√2 * η) b where
  size_le := by
    have this (v : ℕ × G) : ‖(Gate.double X).F v‖ = √2 * ‖(X.F v : GaussianFoundations.Flag _)‖ := by
      simpa [twice_refl, dist_origin, Gate.double] using dist_twice (.refl _) W.exact ((X.chart_F v).len_eq.trans GaussianFoundations.Flag.mean_zero.symm)
    simp only [this, mass_const_mul, mul_left_comm b]
    gcongr; exact h.size_le
  lifts s m := by
    obtain ⟨ψ, k⟩ := h.lifts s m
    refine ⟨Prod.map ψ ψ, le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left k (sqrt_nonneg 2))⟩
    rw [← mass_const_mul]
    congr 1 with v
    simp only [Gate.double]
    rw [W.dil_oplus, ← twice_refl _ (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul ..), move_gate_oplus_twice (f := X.f v) _ W.exact fun _ _ => rfl,
      move_gate_oplus_twice (f := ψ) _ W.exact fun _ _ => rfl, dist_twice _ W.exact (by simp)]
  agree s p σ := by
    have m := (marked_F X).isMarking
    have r (y : W.Flag (Ω₀ × Ω₁)) : red.flag (twice _ (both (.refl _) _) y) = twice T (both (.refl _) _) (red.flag y) := by
      rw [twice, red.flag_move, red.flag_oplus _ _ W.exact, twice]
    rw [show translateAverage (Gate.double X).F s σ = _ from W.translateAverage_oplus m m s σ, ← twice_zero_oplus W.exact,
      move_twice (g := .prodCongrRight X.γ) _ _ fun _ _ => rfl, r, r, dist_twice _ ex (by simp)]
    gcongr; exact h.agree s p σ
  height_z := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h.height_z, h.height_z⟩) (W.height_oplus z z)
  len_z := by simp [h.len_z]
  price := by
    have m := (marked_f X).isMarking
    have := ENNReal.toReal_le_add (W.height_oplus z z) h.height_z h.height_z
    rw [average_double_eq_oplus, show W.gated _ (Gate.double X).f = _ from gated_double X X.f, ← twice_zero_oplus W.exact]
    simp only [twice]
    rw [W.loc_move, W.loc_oplus m m, W.pair_oplus _ _ _ _ W.exact, mul_pow, sq_sqrt zero_le_two, W.len_oplus, h.len_z, GaussianFoundations.Flag.mean_zero]
    linarith [h.price]

variable (Good) in
def WithTail (p : ℕ) (K : ℝ) (κ : ℕ) : Prop := ∀ {Ω₀ Ω₁ A' : Type} [Finite Ω₀] [Nonempty Ω₀] [Finite Ω₁] [Nonempty Ω₁]
  [Finite A'] [AddCommGroup A'] {A} (X : W.Gates Good A Ω₀ Ω₁ A') {z z' : W.Flag A'} {ε D c η b : ℝ},
  p ∉ A → 0 < ε → ε ≤ 1 → 0 < η → c * η ≤ ε ^ κ * D → 1 + ∑ q ∈ A, log q + log (2 + b) ≤ c → Hyp red X z ε D η b →
  dist z (av X.L) ≤ D → dist z' (av X.L) ≤ ε * D → GaussianFoundations.Flag.shift z (-(D / ε)) ≤ z' → z' ≤ GaussianFoundations.Flag.shift z (D / ε) → defect X ≤ K * ε * D ^ 2

variable {red} {p κ : ℕ} {K ε D c η b x : ℝ} {z : W.Flag A'}

theorem WithTail.pow (w : WithTail Good red p K κ) (ex : T.Exact) (out : p ∉ A) (e0 : 0 < ε) (e1 : ε ≤ 1)
    (hc : 1 + ∑ q ∈ A, log q + log (2 + b) ≤ c) (x1 : x ≤ 1) (k : ℕ) (D0 : 0 < D) (η0 : 0 < η) (le : c * η ≤ ε ^ κ * D)
    (h : Hyp red X z ε D η b) (d : dist z (av X.L) = x * D)
    {ν} (sp : Tail.Spreads ν z (av X.L)) (t : (charFun ν (2 / (D / ε) / √(2 ^ k)) ^ 2 ^ k).re ≤ 1 - 2 * ε ^ 2 * (x ^ 2 - ε ^ 2)) :
    defect X ≤ K * ε * D ^ 2 := by
  induction k generalizing Ω₀ Ω₁ A' D η ν with
  | zero =>
    have s := div_pos D0 e0
    refine w X (z' := FiniteCoverTheory.Flags.clamp z (av X.L) (D / ε)) out e0 e1 η0 le hc h (by nlinarith) (le_of_sq_le_sq ?_ (by positivity))
      le_sup_right (sup_le inf_le_right (shift_le_shift le_rfl (by linarith)))
    simp only [pow_zero, sqrt_one, div_one, pow_one] at t
    rw [dist_comm]
    grw [Tail.dist_clamp_le (W.total_eq _) sp s, t, d]
    exact le_of_eq (by field_simp; ring)
  | succ k ih =>
    have := ih (double X) (D := √2 * D) (η := √2 * η) (by positivity) (by positivity)
      (by rw [mul_left_comm, mul_left_comm _ _ D]; gcongr) (h.double ex)
      (by rw [average_double_eq_oplus, ← twice_refl, ← twice_refl, dist_twice _ W.exact (by rw [h.len_z, mean_av_L_eq_zero]), d, mul_left_comm])
      (ν := ν ∗ ν) (by rw [average_double_eq_oplus]; simp only [System.oplus_eq_map]; exact sp.conv (W.indep _ _ W.exact) sp) (by
        have := sp.prob
        rw [charFun_conv, ← sq, ← pow_mul, ← pow_succ']
        refine le_of_eq_of_le ?_ t
        congr 3
        rw [pow_succ, sqrt_mul (by positivity)]; field_simp)
    rw [defect_double, mul_pow, sq_sqrt zero_le_two] at this
    linarith

theorem WithTail.seesaw (w : WithTail Good red p K κ) (ex : T.Exact) (out : p ∉ A) (e0 : 0 < ε) (e1 : ε ≤ 1)
    (hc : 1 + ∑ q ∈ A, log q + log (2 + b) ≤ c) (D0 : 0 < D) (η0 : 0 < η) (le : c * η ≤ ε ^ κ * D)
    (h : Hyp red X z ε D η b) (d : dist z (av X.L) ≤ D / 2) : defect X ≤ K * ε * D ^ 2 := by
  obtain ⟨x, e⟩ : ∃ x, dist z (av X.L) = x * D := ⟨_, (div_mul_cancel₀ _ D0.ne').symm⟩
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left (e ▸ dist_nonneg) D0
  have x1 : x ≤ 1 / 2 := by nlinarith
  have m := Tail.hasMean (W.total_eq _) z (av X.L)
  have := m.prob
  refine (Tail.exists_pow (differenceLaw_sq z (av X.L)) (by rw [differenceLaw_mean, h.len_z, mean_av_L_eq_zero, sub_self])
    (displ_second ..) _ ?_).elim fun k => w.pow X ex out e0 e1 hc (by linarith) k D0 η0 le h e ⟨m, fun _ => le_rfl⟩
  rw [e, show -(x * D * (2 / (D / ε))) ^ 2 / 2 = -(2 * ε ^ 2 * x ^ 2) by field_simp]
  have y : 2 * ε ^ 2 * x ^ 2 ≤ ε ^ 2 := by grw [x1]; linarith [sq_nonneg ε]
  have y0 : 0 ≤ 2 * ε ^ 2 * x ^ 2 := by positivity
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -(2 * ε ^ 2 * x ^ 2)) (by rw [abs_neg, abs_of_nonneg y0]; nlinarith))).2
  linarith [pow_le_pow_left₀ y0 y 2, pow_pos e0 4]

end FiniteCoverTheory.DivisibilityMarkings.Gate
