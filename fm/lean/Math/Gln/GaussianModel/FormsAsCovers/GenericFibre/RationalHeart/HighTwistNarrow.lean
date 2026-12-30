import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.ImaginarySteps

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing FormsAsCovers.Hall.Angles.Ordinary
open FormsAsCovers.Hall.Angles.Regular hiding Setting

variable {r : ℕ} {s : Hall.Angles.Regular.Setting r} {σ τ : Stability s.D} {z : CentralCharge r} {K K' ψ φ ξ : ℝ} {X : s.D}

def HighTwistAnglesNear (σ : Stability s.D) (ψ φ : ℝ) (X : s.D) : Prop := ∀ᶠ a in atTop, σ.Between (ψ - φ) (ψ + φ) ((s.T a).obj X)

def Points (z : CentralCharge r) (ψ : ℝ) : Prop := ∀ v, der v = 0 → z v = Complex.exp (ψ * .I) * v 0

theorem fall {P : ℝ → Prop} (mono : Monotone P) (start : P φ) (step : ∀ θ ∈ Ioc 0 φ, ∃ β > 0, P (θ + β) → P (θ - β)) (pos : 0 < ξ) : P ξ := by_contra fun n => by
  have low : ξ ∈ lowerBounds {θ | P θ} := fun _ h => le_of_not_ge fun l => n (mono l h)
  obtain ⟨β, p, h⟩ := step (sInf {θ | P θ}) ⟨pos.trans_le (le_csInf ⟨φ, start⟩ low), csInf_le ⟨ξ, low⟩ start⟩
  obtain ⟨θ, m, l⟩ := exists_lt_of_csInf_lt (s := {θ | P θ}) ⟨φ, start⟩ (lt_add_of_pos_right _ p)
  linarith [csInf_le ⟨ξ, low⟩ (h (mono l.le m))]

theorem Points.exists_drop (p : Points z ψ) (g : Good σ z K) {a} (m : Narrow r K a) (θ : ℝ) (n : sin (θ - ψ) ≠ 0) : ∃ β ∈ Ioc (0 : ℝ) (1 / 2), ∀ X,
    (σ.below (θ + β) X → σ.below (θ - β) ((s.T a).obj X)) ∧ (σ.above (θ - β) X → σ.above (θ + β) ((s.T (-a)).obj X)) := by
  obtain ⟨δ, o, d⟩ := exists_detect (Complex.reCLM.comp (Complex.exp ((π / 2 - θ : ℝ) * .I) • z)) (fun v d e => by
    change (Complex.exp _ * z v).re = 0 at e
    rw [p v d, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, sub_add, cos_pi_div_two_sub] at e
    exact funext (Fin.cases ((mul_eq_zero.1 e).resolve_left n) fun i => by simpa [der_apply] using! congrFun d i.castSucc)) m.1
  obtain ⟨β, b, h⟩ := Hall.Angles.Regular.exists_drop m o
  replace h := h s _ _ (good_rotate g (π / 2 - θ)) d
  exact ⟨β, b, fun X => ⟨fun l => below.mono (σ := σ.toSlicing) ((h X).1 l.mono), fun l => above.mono (σ := σ.toSlicing) ((h X).2 l.mono)⟩⟩

theorem HighTwistAnglesNear.tighten (h : HighTwistAnglesNear σ ψ φ X) (l : φ < π) (g : Good σ z K) (p : Points z ψ) (pos : 0 < ξ) : HighTwistAnglesNear σ ψ ξ X := by
  have ne {θ} (m : θ ∈ Ioc 0 φ) := (sin_pos_of_pos_of_lt_pi m.1 (m.2.trans_lt l)).ne'
  obtain ⟨a, n, -⟩ := exists_narrow r K one_pos
  have move (a : ℚ) := tendsto_atTop_add_const_right atTop a tendsto_id
  refine Eventually.mono (Eventually.and (fall (φ := φ) (P := fun θ => ∀ᶠ a in atTop, σ.above (ψ - θ) ((s.T a).obj X)) (fun _ _ _ h => h.mono fun _ k => k.mono) (h.mono fun _ k => k.1) ?_ pos)
    (fall (φ := φ) (P := fun θ => ∀ᶠ a in atTop, σ.below (ψ + θ) ((s.T a).obj X)) (fun _ _ _ h => h.mono fun _ k => k.mono) (h.mono fun _ k => k.2) ?_ pos))
    (fun _ k => ⟨k.1, k.2⟩) <;> intro θ m
  · obtain ⟨β, ⟨b, -⟩, k⟩ := p.exists_drop g n (ψ - θ) (by simpa using ne m)
    exact ⟨β, b, fun e => ((move a).eventually e).mono fun c e => ((k _).2 e.mono).mono.of_iso (s.sum (a := c + a) c X)⟩
  · obtain ⟨β, ⟨b, -⟩, k⟩ := p.exists_drop g n (ψ + θ) (by simpa using ne m)
    exact ⟨β, b, fun e => ((move (-a)).eventually e).mono fun c e => ((k _).1 e.mono).mono.of_iso (s.sum (a := c + -a) c X)⟩

theorem exists_chain (g : Good σ z K) (K0 : 0 < K) (adm : Admissible z) (p : Points z 0) (pos : 0 < ξ) (h : HighTwistAnglesNear σ 0 1 X) (l : ℕ) :
    ∃ τ w, ∃ K > 0, ImChain ξ σ z l τ w ∧ Good τ w K ∧ Admissible w ∧ Points w (-(l * (π / 2))) ∧ HighTwistAnglesNear τ (-(l * (π / 2))) 1 X := by
  induction l with
  | zero => exact ⟨σ, z, K, K0, ⟨rfl, rfl⟩, g, adm, by simpa, by simpa⟩
  | succ l ih =>
    obtain ⟨ρ, w, K, K0, c, g, adm, p, h⟩ := ih
    obtain ⟨η, n, small⟩ := exists_narrow r K pos
    obtain ⟨K', K1, _, -, μ, φ, lt, k⟩ := exists_step (Z := {w}) isCompact_singleton (by simpa) n K0 one_pos one_pos
    obtain ⟨τ, g', st, off, -⟩ := k s ρ w rfl g (-Complex.I) (by simp) (by simp) (by simp)
    have p' : Points (step η (-Complex.I) w) (-((l + 1 : ℕ) * (π / 2))) := fun v d => by
      rw [step_apply, quot_eq _ (by simp [d]), d, map_zero, zero_add, p v d, ← mul_assoc, ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [show centre μ (-Complex.I) = -(π / 2) by simp [centre]] at off
    exact ⟨τ, _, K', K1, ⟨ρ, w, η, c, st, by rwa [abs_of_pos (mod_cast n.1)], rfl, g'.Z⟩, g', adm.step _ (by simp) (by simp), p',
      .tighten (φ := 1 + φ) (h.mono fun _ b => (off.between (a := -((l + 1) * (π / 2)) - 1) (b := -((l + 1) * (π / 2)) + 1)
        ⟨b.1.mono, b.2.mono⟩).mono) (by linarith [two_le_pi]) g' p' one_pos⟩

theorem points_ideal (r : ℕ) : Points (ideal r) (-(2 * (r + 1) * π)) := fun v d => by
  have z (i : Fin r) : v i.succ = 0 := by simpa [der_apply] using! congrFun d i.castSucc
  rw [ideal, centralCharge_apply, Fin.sum_univ_succ, Complex.exp_eq_one_iff.2 ⟨-(r + 1), by push_cast; ring⟩]
  simp [z, Polynomial.coeff_zero_eq_eval_zero, pow_mul, show (-Complex.I) ^ 4 = 1 by rw [Even.neg_pow (by decide), Complex.I_pow_four]]

theorem HighTwistAnglesNear.ideal (h : HighTwistAnglesNear σ 0 1 X) (g : Good σ z K) (K0 : 0 < K) (adm : Admissible z) (p : Points z 0) (good : Good τ (ideal r) K') (pos : 0 < ξ)
    (turns : ∀ ρ w, ImChain ξ σ z (4 * (r + 1)) ρ w → τ.Turns ρ.toSlicing id 1) : HighTwistAnglesNear τ (-(2 * (r + 1) * π)) 1 X := by
  obtain ⟨ρ, w, -, -, c, -, -, -, h⟩ := exists_chain g K0 adm p pos h (4 * (r + 1))
  refine .tighten (φ := 2) (h.mono fun _ b => ((turns ρ w c).symm.between b).mono) (by linarith [pi_gt_three]) good (points_ideal r) one_pos

end FormsAsCovers.GenericFibreTheory.Rational
