import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.ParameterIntegrals
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PatchDivisor

noncomputable section

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.𝔸 Grand.Entry Tests.Flat Set Filter MeasureTheory Real WithLp Patch
open Grand.BallForms (gauss)
open Matrix hiding vec

variable {n : ℕ} {w ε τ : ℝ} {c : Chain n} {b : BlurredBall n n}

def labelOf (b : BlurredBall n n) : Label n := fun i j => b.g j i

theorem comb_labelOf (v) : comb (labelOf b) v = b.g *ᵥ v := by ext; simp [comb_apply, labelOf, mulVec, dotProduct, mul_comm]

theorem dist_labelOf (h : InPatch c ε b) : dist (labelOf b) std ≤ ε :=
  (dist_pi_le_iff ((rho_pos h.1).le.trans h.small)).2 fun i => by
    rw [← comb_single (g := labelOf b), comb_labelOf, dist_eq_norm]
    exact (norm_ofLp_le _).trans (h.near i)

theorem comb_inv (d : n * dist (labelOf b) std ≤ 8⁻¹) (v) : comb (labelOf b) (b.g⁻¹ *ᵥ v) = v := by
  have : IsUnit b.g := mulVec_injective_iff_isUnit.1 (funext (comb_labelOf (b := b)) ▸ comb_injective d)
  rw [comb_labelOf, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 this), one_mulVec]

variable (c b τ) in
def formAt : Matrix (Fin n) (Fin n) ℝ := exp (-(τ / c.z)) ^ 2 • b.q

theorem formAt_nonneg : (formAt τ c b).PosSemidef := b.q_nonneg.smul (sq_nonneg _)

theorem quad_formAt (v) : v ⬝ᵥ formAt τ c b *ᵥ v = exp (-(τ / c.z)) ^ 2 * b.quad v := by
  rw [formAt, smul_mulVec, dotProduct_smul]; rfl

theorem quad_pos (h : c.IsSmoothedChain b) {t} (z : t ≠ 0) : 0 < b.quad (int t) := by
  have := (exp_pos _).trans_eq (quad_eq_exp h (.int 1) z).symm
  convert this; simp [int_apply]

theorem mass_eq_level (h : c.IsSmoothedChain b) (F : Fine w (labelOf b)) (τ x u) :
    c.mass 1 (τ + c.z * x) (bump (Entry.round _ w) 1 (vec (toLp 2 u) 0)) = level w (labelOf b) (formAt τ c b) (Entry.blur c τ) x u := by
  have z := h.z_pos
  have inj : Function.Injective fun (t : Fin n → ℤ) i => (t i : ℚ) := Int.cast_injective.comp_left
  have cont := (F.continuous_teeth fun t => bell (formAt τ c b) (exp (-x) • int t)).comp (f := fun v : Euc (Fin n) => u - exp x • v.ofLp) (by fun_prop)
  refine ((inj.hasSum_iff fun t m => ?_).2 ((toBlurred h).hasSum _ _)).unique ((hasSum_integral
    (F := fun t (v : Euc (Fin n)) => bell (formAt τ c b) (exp (-x) • int t) * β w (comb (labelOf b) (int t) - (u - exp x • v.ofLp)))
    (fun _ => Continuous.measurable (by fun_prop)) (fun _ _ => mul_nonneg (exp_pos _).le (β_mem F.pos _).1) (fun v => ?_)
    (integrable_of_abs_le cont fun _ => abs_le_of_mem (F.teeth_mem (fun _ => bell_mem formAt_nonneg _) _))).congr_fun fun t => ?_)
  · refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => bump_of_notMem fun k => m ?_))
    obtain ⟨k, e⟩ := ((toBlurred h).mem_lattice (t := t) (d := 1)).1 (by simpa using k)
    exact ⟨k, by simpa using e.symm⟩
  · obtain ⟨t, e⟩ := F.exists_tooth (u - exp x • v.ofLp)
    exact (hasSum_single t fun k ne => mul_eq_zero_of_right _ (e k ne)).summable.hasSum
  rw [integral_const_mul]
  refine congrArg₂ (· * ·) (congrArg (fun a => exp (-π * a)) ?_) ?_
  · rw [Blurred.size, norm_root, mul_pow, sq_sqrt (b.zero_le_quad _), mulVec_smul, smul_dotProduct, dotProduct_smul, quad_formAt,
      show -(τ + c.z * x) / c.z = -x + -(τ / c.z) by field_simp; ring, exp_add]
    simp only [Rat.cast_intCast, smul_eq_mul, show (fun i => (t i : ℝ)) = int t from rfl]; ring
  have e v : bump (Entry.round _ w) 1 (vec (toLp 2 u) 0) ((toBlurred h).atom (fun i => t i) + vec v 0) = β w (comb (labelOf b) (int t) - (u - v.ofLp)) := by
    rw [bump_of_mem (by simpa using ((toBlurred h).mem_lattice (d := 1)).2 ⟨t, by simp⟩), map_add, real_atom, comb_labelOf, sub_sub_eq_add_sub]
    simp only [real_vec, Rat.cast_intCast]; rfl
  simp only [smear, e]
  rw [integral_blur (by fun_prop) _ τ]
  simp [z.ne']

variable (c b τ) in
def entryOf (t : Fin n → ℤ) : ℝ := if t = 0 then 0 else τ - c.z * ageOf (formAt τ c b) t

variable (c b τ) in
def exitOf (l : Fin n → ℤ) : ℝ := τ + c.z * stayOf b.g⁻¹ (formAt τ c b) (Entry.blur c τ) l

variable (n) in
theorem exists_series : ∃ C ≥ (0 : ℝ), ∀ {c : Chain n} {b w τ r}, c.IsSmoothedChain b → Fine w (labelOf b) → √(formAt τ c b).trace ≤ r → √(spread c τ) ≤ r → ∀ s,
    ∃ f, IntegrableOn f (Ioi 0) ∧
      (∀ x, HasSum (fun l => frequencyWeight₂ b.g⁻¹ (formAt τ c b) (Entry.blur c τ) (exp x • int l) * (coef w (labelOf b) l * (1 - cos (2 * π * s ⬝ᵥ int l)))) (f x)) ∧
      |T c w (comb (labelOf b) s) - (τ - teeth w (labelOf b) (τ - entryOf τ c b ·) (comb (labelOf b) s) + c.z * ∫ x in Ioi 0, f x)| ≤
        (1 + ‖comb (labelOf b) s‖) / √w * (C * r * c.z) := by
  obtain ⟨C, p, total⟩ := exists_total n
  refine ⟨C, p, fun {c b w τ r} h F l l' s => ?_⟩
  have z := h.z_pos
  have sum := F.hasSum_frozen (comb_inv F.near) (formAt_nonneg (τ := τ) (c := c) (b := b)) (blur_nonneg c τ)
  generalize eu : comb (labelOf b) s = u
  have tot := (hasTotal_mass c 1 (integral_gap (Entry.round _ w) 1 (vec (toLp 2 u) 0))).comp (inv_pos.2 z) (-(τ / c.z))
  have zero : gap (Entry.round _ w) 1 (vec (toLp 2 u) 0) 0 = 1 - β w (-u) := by simp [gap_eq, bump_apply, (isBump_round F.pos).zero, β]
  obtain ⟨i, e⟩ := total (u := u) (T := (T c w u - (1 - β w (-u)) * τ) / c.z) F (comb_inv F.near) formAt_nonneg (blur_nonneg c τ) l l' (tot.congr (fun x => by
    rw [← mass_eq_level h F, ← mass_eq_level h F, ← map_sub, gap_eq]
    congr 2
    field_simp; ring) zero (by
    rw [zero, h.tailPart_eq_zero, T, entry_one]
    simp [Window.point]; ring))
  refine ⟨_, i, fun x => ?_, ?_⟩
  · simpa [mul_sub, eu] using (sum x 0).sub (sum x s)
  have : teeth w (labelOf b) (τ - entryOf τ c b ·) u = β w (-u) * τ + c.z * teeth w (labelOf b) (ageOf (formAt τ c b)) u := by
    obtain ⟨t, ht⟩ := F.exists_tooth u
    have et a : teeth w (labelOf b) a u = a t * β w (comb (labelOf b) (int t) - u) := tsum_eq_single t fun k ne => by simp [ht k ne]
    obtain rfl | z := eq_or_ne t 0
    · simp [et, entryOf, mul_comm]
    · simp [et, entryOf, z, show β w (-u) = 0 by simpa using ht 0 z.symm, mul_assoc]
  grw [← mul_assoc, ← e, this]
  nth_rw 4 [← abs_of_pos z]
  rw [← abs_mul]
  exact le_of_eq (congrArg _ (by field_simp; ring))

variable (n) in
theorem exists_fits : ∃ C ≥ (0 : ℝ), ∀ {c : Chain n} {b τ r}, c.IsSmoothedChain b → n * dist (labelOf b) std ≤ 8⁻¹ → (∀ w, Continuous (T c w)) →
    √(formAt τ c b).trace ≤ r → √(spread c τ) ≤ r → Fits c (labelOf b) (entryOf τ c b) (exitOf τ c b) τ (C * r * c.z) := by
  obtain ⟨C, p, series⟩ := exists_series n
  refine ⟨C, p, fun {c b τ r} h d cT l l' => ?_⟩
  have z := h.z_pos
  have early {t} (ne : t ≠ 0) : entryOf τ c b t < τ := by
    simpa [entryOf, ne] using mul_pos z (ageOf_near formAt_nonneg (by have := quad_pos h ne; rw [quad_formAt]; positivity)).1
  have late l : τ ≤ exitOf τ c b l := le_add_of_nonneg_right (mul_nonneg z.le (integral_nonneg fun _ => frequencyWeight_nonneg _))
  refine ⟨early, late, fun l => by simp [exitOf, stayOf, frequencyWeight_neg formAt_nonneg (blur_nonneg c τ)], fun {w} hw le => ?_⟩
  have F : Fine w (labelOf b) := ⟨hw, le, d⟩
  choose f i sum near using series h F l l'
  obtain ⟨T', c', E, e⟩ := F.exists_expands (Q := fun s => c.z * ∫ x in Ioi 0, f s x) (y := entryOf τ c b) (by simp [entryOf]) (fun _ ne => (early ne).le) late
    (F := fun s => T c w (comb (labelOf b) s) - τ + teeth w (labelOf b) (τ - entryOf τ c b ·) (comb (labelOf b) s) + (1 + ‖comb (labelOf b) s‖) / √w * (C * r * c.z))
    (by have := cT w; have := F.continuous_teeth (τ - entryOf τ c b ·); fun_prop) (fun s => by dsimp only; linarith [abs_le.1 (near s)]) fun s =>
      ((hasSum_integral (by fun_prop) (fun l _ => mul_nonneg (frequencyWeight_nonneg _) (mul_nonneg (F.poisson.1 l) (sub_nonneg.2 (cos_le_one _)))) (sum s) (i s)).mul_left
        c.z).congr_fun fun l => by rw [integral_mul_const, exitOf, stayOf]; ring
  refine ⟨T', c', E, fun u => ?_⟩
  grw [← comb_inv d u, e, near, ← le_abs_self]

theorem blur_pos (h : c.IsSmoothedChain b) (F : Fine w (labelOf b)) {l} (z : l ≠ 0) (p : 0 < coef w (labelOf b) l) (τ) :
    0 < (int l ᵥ* b.g⁻¹) ⬝ᵥ Entry.blur c τ *ᵥ (int l ᵥ* b.g⁻¹) := by
  obtain ⟨R, e, -⟩ := exists_sqrt (blur_nonneg c τ)
  rw [e]
  refine pow_pos (norm_pos_iff.2 fun zero => ?_) 2
  obtain ⟨j, ne⟩ := Function.ne_iff.1 z
  obtain ⟨C, -, series⟩ := exists_series n
  obtain ⟨f, i, sum, -⟩ := series (τ := τ) h F (le_max_left ..) (le_max_right ..) (Pi.single j (2 * l j : ℝ)⁻¹)
  have pos : 0 < frequencyWeight₂ b.g⁻¹ (formAt τ c b) (Entry.blur c τ) 0 := integral_exp_pos
    (integrable_of_abs_le (by fun_prop) fun _ => abs_le_of_mem (bell_mem (blur_nonneg c τ) _))
  have : IntegrableOn (fun _ : ℝ => frequencyWeight₂ b.g⁻¹ (formAt τ c b) (Entry.blur c τ) 0 * (coef w (labelOf b) l * 2)) (Ioi 0) :=
    i.mono' aestronglyMeasurable_const (.of_forall fun x => by
      refine le_trans ?_ (le_hasSum (sum x) l fun l _ => mul_nonneg (frequencyWeight_nonneg _) (mul_nonneg (F.poisson.1 l) (sub_nonneg.2 (cos_le_one _))))
      have : (l j : ℝ) ≠ 0 := Int.cast_ne_zero.2 ne
      rw [norm_of_nonneg (by positivity), single_dotProduct, int_apply, show 2 * π * ((2 * l j : ℝ)⁻¹ * l j) = π by field_simp]
      simp [frequencyWeight₂, bell, e, add_vecMul, smul_vecMul, zero, one_add_one_eq_two])
  rw [integrableOn_const_iff (by finiteness)] at this
  simp [pos.ne', p.ne'] at this

end FormsAsCovers.Infinity.Deep
