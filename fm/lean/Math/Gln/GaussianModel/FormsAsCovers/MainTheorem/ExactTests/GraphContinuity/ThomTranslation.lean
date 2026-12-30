import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.LeftTranslation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.DominatingDivisor

noncomputable section
namespace FormsAsCovers.Summit.Exact.Steady
open Finset Matrix Filter Topology FormsAsCovers.Infinity
open Near.Copy (slot direction len_pos_iff len_square)
open Polar (move)
open Capelli (Mat)
open Newton (βC)
open True.Tubes (Generic beta_eq)
open scoped ComplexConjugate
variable {n : ℕ} {h : Matrix (Fin n) (Fin n) ℂ} {v : Vec n} {x : Point n} {η : ℝ}

def outer (v : Vec n) : Mat n := fun i j => v i * conj (v j)

def push (A M : Mat n) : Mat n := fun i j => ∑ a, ∑ b, A i a * conj (A j b) * M a b

def gain (A M : Mat n) : ℝ := 1 + ∑ i, (push A M i i - M i i).re

def turned (A M : Mat n) : Mat n := (gain A M)⁻¹ • push A M

theorem push_outer (A : Mat n) : push A (outer v) = outer (of A *ᵥ v) := by
  ext; simp [push, outer, mulVec, dotProduct, sum_mul_sum, mul_mul_mul_comm]

theorem outer_smul (c : ℝ) : outer (c • v) = c ^ 2 • outer v := by ext; simp [outer]; ring

theorem gain_eq (A : Mat n) (ne : v ≠ 0) : gain A (outer (direction v)) = (len (of A *ᵥ v) / len v) ^ 2 := by
  have := len_pos_iff.2 ne
  have trace (c : ℝ) (v : Vec n) : ∑ i, (outer (c • v) i i).re = c ^ 2 * len v ^ 2 := by
    rw [outer_smul, len_square, mul_sum]; simp only [Pi.smul_apply, outer, Complex.smul_re, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, smul_eq_mul]
  simp only [gain, push_outer, direction, mulVec_smul, Complex.sub_re, sum_sub_distrib, trace]; field_simp; ring

theorem turned_eq (A : Mat n) (ne : v ≠ 0) : turned A (outer (direction v)) = outer (direction (of A *ᵥ v)) := by
  have := len_pos_iff.2 ne
  rw [turned, gain_eq A ne, push_outer, direction, direction, mulVec_smul, outer_smul, outer_smul, smul_smul]; congr 1; field_simp

def bounded (a : Bool × Fin n × Fin n) (M B : Mat n) : ℝ :=
  letI c := cond a.1 (M a.2.2 a.2.1) (push (fun i j => (1 : Matrix _ _ ℂ) i j - M j i) B a.2.1 a.2.2)
  2⁻¹ * (c.re + c.im)

theorem slot_inr (a) (x : Point n) : slot (.inr a) x = bounded a (outer (direction x.2.1)) (outer (direction (βC · x))) := by
  have same : Newton.len (n := n) = len := rfl
  have entry (u : Vec n) (c : ℝ) i j : ((u i * conj (u j)).re + (u i * conj (u j)).im) / c ^ 2 = (outer (c⁻¹ • u) i j).re + (outer (c⁻¹ • u) i j).im := by
    simp [outer, -Complex.ofReal_inv]; ring
  refine congrArg (2⁻¹ * ·) ?_
  obtain ⟨_ | _, i, j⟩ := a
  · simp only [Thom.slotFunction, Thom.entry_apply, Thom.sqC_apply, ← Complex.ofReal_div, Complex.ofReal_re, cond, push_outer]
    rw [entry (Thom.sC · x)]
    refine congrArg (fun v => (outer v i j).re + (outer v i j).im) (funext fun i => ?_)
    simp [Thom.sC, Newton.yC, Newton.dualP, same, direction, outer, mulVec, dotProduct, mul_sub, sub_mul, mul_sum, sum_mul, one_apply]
    exact sum_congr rfl fun _ _ => by ring
  refine .trans (.trans (congrArg Complex.re ?_) (Complex.ofReal_re _)) (entry x.2.1 (len x.2.1) j i)
  simp [Thom.slotFunction, Thom.entryP, Thom.entry_apply, div_eq_mul_inv, same]

abbrev Ray (n : ℕ) := Bool × Bool × Fin n × Fin n

def rays (x : Point n) (a : Ray n) : ℝ := cond a.2.1 Complex.re Complex.im (outer (direction (cond a.1 x.2.1 (βC · x))) a.2.2.1 a.2.2.2)

def entries (e : Bool) (t : Ray n → ℝ) : Mat n := fun i j => t (e, true, i, j) • 1 + t (e, false, i, j) • Complex.I

theorem entries_rays (e) : entries e (rays x) = outer (direction (cond e x.2.1 (βC · x))) := by ext; simp [entries, rays]

theorem rays_rescale (c : ℝ) : rays (rescale c.exp (-c).exp x) = rays x := by
  have β : (βC · (rescale c.exp (-c).exp x)) = (-c).exp • (βC · x) := by rw [beta_eq, beta_eq, ← smul_vecMul]; rfl
  ext ⟨_ | _, a⟩ <;> simp only [rays, cond, β, show (rescale c.exp (-c).exp x).2.1 = c.exp • x.2.1 from rfl, Near.Copy.direction_smul (Real.exp_pos _)]

theorem norm_rays : ‖rays x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun ⟨e, s, i, j⟩ => by
  have one (v : Vec n) i : ‖direction v i‖ ≤ 1 := by
    have p : 0 ≤ len v := Real.sqrt_nonneg _
    simpa [direction, abs_of_nonneg p] using inv_mul_le_one_of_le₀ (Near.Copy.entry_le_len v i) p
  have le v : ‖outer (direction v) i j‖ ≤ 1 := (norm_mul_le_of_le (one v i) ((Complex.norm_conj _).trans_le (one v j))).trans_eq (one_mul 1)
  cases s; exacts [(Complex.abs_im_le_norm _).trans (le _), (Complex.abs_re_le_norm _).trans (le _)]

def change : Thom.Slot n → Mat n × Mat n → (Ray n → ℝ) → ℝ
  | .inl e, A, t => Real.log (gain (cond e A.1 A.2) (entries e t)) / 2
  | .inr a, A, t => bounded a (turned A.1 (entries true t)) (turned A.2 (entries false t)) - bounded a (entries true t) (entries false t)

theorem slot_move (unit : IsUnit h.det) (gen : Generic x) (s) : slot s (move h 1 x) = slot s x + change s (of.symm h, of.symm h⁻¹ᵀ) (rays x) := by
  have β : (βC · (move h 1 x)) = h⁻¹ᵀ *ᵥ (βC · x) := by rw [beta_eq, beta_eq, mulVec_transpose]; simp [move, Matrix.mul_inv_rev]
  have log {A : Matrix _ _ ℂ} {v : Vec n} (u : IsUnit A.det) (ne : v ≠ 0) : (len (A *ᵥ v)).log = (len v).log + Real.log (gain (of.symm A) (outer (direction v))) / 2 := by
    rw [gain_eq _ ne, Equiv.apply_symm_apply, Real.log_pow, Real.log_div (len_pos_iff.2 (mt (eq_zero_of_mulVec_eq_zero u.ne_zero) ne)).ne' (len_pos_iff.2 ne).ne']; ring
  obtain (_ | _) | a := s <;> simp only [change, entries_rays, cond, slot_inr, turned_eq _ gen.1, turned_eq _ gen.beta, β]
  · rw [slot, β]; exact log (isUnit_det_transpose _ (isUnit_nonsing_inv_det _ unit)) gen.beta
  · exact log unit gen.1
  rw [add_sub_cancel]; rfl

theorem eventually_slots (p : 0 < η) : ∀ᶠ h in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), ∀ s, ∃ ψ, Gentle η ψ ∧ ∀ x, Generic x → slot s (move h 1 x) = slot s x + ψ (rays x) := by
  let o : Mat n := of.symm 1
  have keep M : push o M = M := by ext; simp [push, o, one_apply, apply_ite conj]
  have one M : gain o M = 1 := by simp [gain, keep]
  have re : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have im : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  have star : ContDiff ℝ 2 fun z : ℂ => conj z := Complex.conjCLE.contDiff
  have s₁ : ContDiff ℝ 2 fun q : Mat n × Mat n => push q.1 q.2 := contDiff_pi.2 fun i => contDiff_pi.2 fun j => .sum fun a _ => .sum fun b _ =>
    .mul (.mul (by fun_prop) (star.comp (by fun_prop))) (by fun_prop)
  have s₂ : ContDiff ℝ 2 fun q : Mat n × Mat n => gain q.1 q.2 := contDiff_const.add (.sum fun i _ => re.comp ((contDiff_pi.1 (contDiff_pi.1 s₁ i) i).sub (by fun_prop)))
  have s₃ a : ContDiff ℝ 2 fun q : Mat n × Mat n => bounded a q.1 q.2 := ContDiff.comp (g := fun c : ℂ => 2⁻¹ * (c.re + c.im)) (by fun_prop) <| by
    obtain ⟨_ | _, i, j⟩ := a
    exacts [contDiff_pi.1 (contDiff_pi.1 (s₁.comp₂ (f₁ := fun (q : Mat n × Mat n) i j => (1 : Matrix _ _ ℂ) i j - q.1 j i) (by fun_prop) contDiff_snd) i) j, by dsimp only [cond]; fun_prop]
  have s₄ e : ContDiff ℝ 2 fun q : (Mat n × Mat n) × (Ray n → ℝ) => (cond e q.1.1 q.1.2, entries e q.2) := by cases e <;> unfold entries <;> dsimp only [cond] <;> fun_prop
  have lim : Tendsto (fun h : Matrix (Fin n) (Fin n) ℂ => (of.symm h, of.symm h⁻¹ᵀ)) (𝓝 1) (𝓝 (o, o)) := tendsto_id.prodMk_nhds <|
    show Tendsto (·⁻¹ᵀ) _ (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) by
      simpa using! (continuous_id.matrix_transpose.tendsto _).comp (continuousAt_matrix_inv (1 : Matrix (Fin n) (Fin n) ℂ) (by simpa using continuousAt_inv₀ one_ne_zero))
  filter_upwards [eventually_slight, lim.eventually (eventually_all.2 fun s => eventually_gentle (Ψ := change s) (fun t => by
    have ne e : gain (cond e o o) (entries e t) ≠ 0 := by simp [one]
    have g e : ContDiffAt ℝ 2 (fun q : (Mat n × Mat n) × _ => gain (cond e q.1.1 q.1.2) (entries e q.2)) ((o, o), t) := (s₂.fun_comp (s₄ e) :).contDiffAt
    have k e : ContDiffAt ℝ 2 (fun q : (Mat n × Mat n) × _ => turned (cond e q.1.1 q.1.2) (entries e q.2)) ((o, o), t) :=
      (((g e).fun_inv (ne e)).fun_smul (s₁.fun_comp (s₄ e) :).contDiffAt :)
    obtain e | a := s
    exacts [(((g e).log (ne e)).div_const 2 :), (((s₃ a).comp₂_contDiffAt (k true) (k false)).sub ((s₃ a).comp₂ (s₄ true).snd (s₄ false).snd).contDiffAt :)])
    (by ext; obtain e | a := s <;> simp [change, turned, one, keep]) p)] with h slight gentle s
  exact ⟨_, gentle s, fun x gen => slot_move slight.unit gen s⟩

theorem eventually_rho : ∀ᶠ h in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), ∀ x, Generic x → Generic (move h 1 x) →
    Thom.rho (move h 1 x) ≤ 2 * Thom.rho x ∧ Thom.rho x ≤ 2 * Thom.rho (move h 1 x) := (eventually_slots (half_pos (Real.log_pos one_lt_two))).mono fun h k x a b => by
  have log {x : Point n} (g : Generic x) : (Thom.rho x).log = slot (.inl false) x + slot (.inl true) x := Real.log_mul (len_pos_iff.2 g.beta).ne' (len_pos_iff.2 g.1).ne'
  have near s := abs_le.1 (show |slot s (move h 1 x) - slot s x| ≤ Real.log 2 / 2 from let ⟨ψ, g, e⟩ := k s; by simpa [e x a] using (g _ norm_rays).1)
  have := a.rho_pos; have := b.rho_pos
  constructor <;> rw [← Real.log_le_log_iff ‹_› (by positivity), Real.log_mul two_ne_zero (by positivity), log a, log b] <;> linarith [near (.inl false), near (.inl true)]

end FormsAsCovers.Summit.Exact.Steady
