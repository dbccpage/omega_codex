import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.DepthIndependence
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.BranchingPathCost

noncomputable section
namespace FiniteCoverTheory.Pack.Setup
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
variable {E T ι : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] [Lattice T] [BoundedOrder T] [Fintype ι]
  (P : Setup E T ι) {u w y s C : ℝ} {Z : ℝ → T}

def α (w : ℝ) (A : T) : ℝ := P.ν₀ A - P.L₀ (w • P.R) A
def β (w : ℝ) (A : T) : ℝ := ∑ x, (P.ν x A + P.L x (w • P.F x) A)

namespace Depth
variable {P} (h : P.Depth w)
include h

theorem within_smul_baseFlag : Within w (w • P.R) := by simpa using P.withinOne.smul h.pos.le
theorem wF (x) : Within w (w • P.F x) := by simpa using (P.wF x).smul h.pos.le
theorem le_one : w ≤ 1 := by linarith [h.third]
theorem le_α (A) : (1 - 4 / 3 * w) * P.ν₀ A ≤ P.α w A := by rw [α]; linarith [P.term₀.apply_le h.within_smul_baseFlag h.third A]
theorem α_nonneg (A) : 0 ≤ P.α w A := (mul_nonneg (by linarith [h.third]) (P.term₀.nonneg A)).trans (h.le_α A)

theorem low (A) : 0 ≤ P.β w ⊤ - P.β w A ∧ P.α w ⊤ - 2 * P.σ ≤ P.α w A + (P.β w ⊤ - P.β w A) := by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (P.terms x).apply_mono ((h.wF x).mono h.le_one) (le_top (a := A))
  have b := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (P.terms x).mono (le_top (a := A))
  simp only [α, β, Finset.sum_add_distrib]
  constructor <;> linarith [P.term₀.apply_mono (h.within_smul_baseFlag.mono h.le_one) (le_top (a := A)), P.stable A, P.full, P.total]

theorem high (l : 4 ≤ y) (A) : P.β w A ≤ exp (w * y) * P.α w A + 2 * P.σ := by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (P.terms x).apply_le (h.wF x) h.third A
  have w0 := h.pos
  have p := h.α_nonneg A
  have q := P.term₀.nonneg A
  have b : w ≤ 1 / 4 := by linarith [h.small, P.mesh.le]
  grw [← add_one_le_exp, ← l, ← h.le_α A, β, Finset.sum_add_distrib, a, ← Finset.mul_sum, P.stable A]
  nlinarith [mul_nonneg w0.le q, P.σ_nonneg]

theorem middle (hs : s ∈ Icc 0 4) (hy : y ∈ Icc 0 4) (l : s - P.η ≤ y) {e : ℝ} (he : e ∈ Icc (1 / 2) 1) (A) :
    w * ((P.slack 1 w s A + 7 * P.η) / 2 - P.best 1 s - 9 * P.η) ≤ e * (exp (w * y) * P.α w A + 2 * P.σ - P.β w A) := by
  have w0 := h.pos
  have y0 := hy.1
  have η0 := P.mesh.pos
  have p := h.α_nonneg A
  have q := P.term₀.nonneg A
  have one := (P.term₀.mono (le_top (a := A))).trans_eq P.total
  have a : w * (P.slack 1 w s A - P.best 1 s - 2 * P.η) ≤ exp (w * y) * P.α w A + 2 * P.σ - P.β w A := by
    have : w * (P.root 1 w A + P.ends w A) = P.β w A - P.α w A := by
      simp only [root, ends, term, Setup.q, α, β, Finset.sum_add_distrib, ← Finset.sum_div, Flag.one_smul]; field_simp; ring
    have k : s - y + 4 / 3 * w * y ≤ 2 * P.η := by nlinarith [h.small, hy.2]
    rw [slack]
    linear_combination -this + P.α w A * add_one_le_exp (w * y) + w * y * h.le_α A + 2 * P.σ_nonneg + w * P.ν₀ A * k + 2 * w * P.η * one
  have c : 0 ≤ P.best 1 s := Finset.sum_nonneg fun x _ => mul_nonneg ((P.terms x).nonneg _) (tail_nonneg ..)
  have e0 : 0 ≤ e := by linarith [he.1]
  linear_combination e * a + w * mul_le_mul_of_nonneg_left he.1 (h.le_slack (k := 1) (by simp) hs A) + w * (P.best 1 s + 9 * P.η) * he.2

variable (hu : u ∈ Ioo 0 1) (anti : Antitone Z)
include hu anti

theorem exists_fit_of_integral_bound (int : Integrates (fun y => exp (-(u * w * y)) * (exp (w * y) * P.α w (Z y) + (P.β w ⊤ - P.β w (Z y)))) C)
    (le : C ≤ ((1 - u) * w)⁻¹ * (P.α w ⊤ - 2 * P.σ) + (u * w)⁻¹ * (P.β w ⊤ - 2 * P.σ) -
      w * (∑ x, P.ν x ⊤ * (‖P.G 1 x‖ ^ 2 / 2) - 10 * P.η)) : ∃ S, P.Fit w S := by
  have w0 := h.pos
  have η0 := P.mesh.pos
  have u0 := hu.1
  have θ0 := sub_pos.2 hu.2
  have pick (a : ℕ) (l : a < P.n) : ∃ t ∈ Ioc (P.η * a) (P.η * (a + 1)), ∀ y ∈ Ioc (P.η * a) (P.η * (a + 1)),
      P.slack 1 w (P.η * (a + 1)) (Z t) ≤ P.slack 1 w (P.η * (a + 1)) (Z y) + 7 * P.η := by
    obtain ⟨_, ⟨t, m, rfl⟩, k⟩ := Real.lt_sInf_add_pos ((nonempty_Ioc.2 (show P.η * a < P.η * (a + 1) by linarith)).image
      fun y => P.slack 1 w (P.η * (a + 1)) (Z y)) (show 0 < 7 * P.η by positivity)
    exact ⟨t, m, fun y m => k.le.trans (add_le_add_left (csInf_le ⟨-(7 * P.η), forall_mem_image.2 fun y _ =>
      neg_le_iff_add_nonneg.2 (h.le_slack (by simp) (P.mesh.mem l) _)⟩ (mem_image_of_mem _ m)) _)⟩
  choose! t mem least using pick
  let S : ℕ → T | 0 => ⊤ | a + 1 => if 2 < P.η * (a + 1) then ⊥ else Z (t a)
  refine ⟨S, ⟨antitone_nat_of_succ_le ?_, rfl, ?_⟩, h, ?_⟩
  · rintro (_ | a)
    · exact le_top
    simp only [S, Nat.cast_succ]
    split_ifs with k k'
    exacts [le_rfl, bot_le, by linarith, have l : a + 1 < P.n := by rify; nlinarith [P.mesh.eq]
      anti ((mem a (by omega)).2.trans (by simpa using (mem _ l).1.le))]
  · rintro (_ | a) l
    exacts [by norm_num at l, ite_eq_left (by simpa using l)]
  have D := (int.sub ((integrates_left (inv_pos.2 (mul_pos θ0 w0)) 0).mul (P.α w ⊤ - 2 * P.σ))).sub
    ((integrates_right (inv_pos.2 (mul_pos u0 w0)) 0).mul (P.β w ⊤ - 2 * P.σ))
  obtain ⟨d, D, left, right⟩ : ∃ d, Integrates d _ ∧ (∀ y ≤ 0, 0 ≤ d y) ∧
      ∀ y > 0, d y = exp (-(u * w * y)) * (exp (w * y) * P.α w (Z y) + 2 * P.σ - P.β w (Z y)) := ⟨_, D, fun y l => by
    simp only [ite_eq_left l, div_inv_eq_mul]
    rw [show y * ((1 - u) * w) = -(u * w * y) + w * y by ring, exp_add]
    linear_combination exp (-(u * w * y)) * (exp (w * y) * (h.low (Z y)).2 +
      mul_le_mul_of_nonneg_right (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos w0.le l)) (h.low (Z y)).1),
    fun y l => by simp only [ite_eq_right l.not_ge, div_inv_eq_mul]; ring_nf⟩
  have key (k : ℕ) (l : k ≤ P.n) : w * ∑ a ∈ .range k, P.η * (P.slack 1 w (P.η * (a + 1)) (S (a + 1)) / 2 - P.best 1 (P.η * (a + 1)) - 9 * P.η) ≤
      (∫ y in Ioi 0, d y) - ∫ y in Ioi (P.η * k), d y := by
    induction k with
    | zero => simp
    | succ a ih =>
      have s := P.mesh.mem l
      have lt : P.η * a ≤ P.η * (a + 1) := by linarith
      have := intervalIntegral.integral_mono_on_of_le_Ioo lt intervalIntegrable_const D.1.intervalIntegrable
        (f := fun _ => w * (P.slack 1 w (P.η * (a + 1)) (S (a + 1)) / 2 - P.best 1 (P.η * (a + 1)) - 9 * P.η)) fun y m => by
          have y0 : 0 < y := lt_of_le_of_lt (by positivity) m.1
          have y4 := m.2.le.trans s.2
          rw [right y y0]
          refine le_trans ?_ (h.middle s ⟨y0.le, y4⟩ (by linarith [m.1]) ⟨?_, exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩ _)
          · gcongr
            simp only [S]
            split_ifs with k
            · refine le_of_eq_of_le ?_ (h.le_slack (by simp) s _)
              have z (x) : tail (P.G 1 x) (P.η * (a + 1)) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun t m =>
                rk_eq_zero.2 (((P.wF x).add (P.withinOne.smul zero_le_one)).bot (by linarith [m.out]))
              simp [slack, best, z, root, ends, term, P.q_bot, P.term₀.bot, P.term₀.zero, (P.terms _).bot]
            · exact least a l y (Ioo_subset_Ioc_self m)
          · grw [← add_one_le_exp, y4, hu.2.le]; linarith [h.small, P.mesh.le]
      rw [intervalIntegral.integral_const, ← intervalIntegral.integral_Ioi_sub_Ioi D.1.integrableOn lt, smul_eq_mul] at this
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith [ih (by omega)]
  have a := key _ le_rfl
  have b := setIntegral_nonneg (μ := volume) (measurableSet_Iic (a := (0 : ℝ))) left
  have c := setIntegral_nonneg (μ := volume) (f := d) (measurableSet_Ioi (a := (4 : ℝ))) fun y (l : 4 < y) =>
    right y (by linarith) ▸ mul_nonneg (exp_pos _).le (sub_nonneg.2 (h.high l.le _))
  have e := (intervalIntegral.integral_Iic_add_Ioi (b := 0) D.1.integrableOn D.1.integrableOn).trans D.2
  have f : ∑ a ∈ .range P.n, P.η * P.best 1 (P.η * (a + 1)) ≤ ∑ x, P.ν x ⊤ * (‖P.G 1 x‖ ^ 2 / 2) := by
    simp only [best, Finset.mul_sum, mul_left_comm P.η]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum _ _ (P.ν _ ⊤)]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (sub_nonneg.1 ((P.wG (by simp) x).riemann_tail P.term₀.one P.mesh).1) ((P.terms x).nonneg _)
  simp only [mul_sub P.η, Finset.sum_sub_distrib, P.mesh.sum_const, P.mesh.eq, ← mul_div_assoc, ← Finset.sum_div] at a
  simp only [neg_zero, zero_div, exp_zero] at e
  exact le_of_mul_le_mul_left (by rw [loss]; linarith [mul_le_mul_of_nonneg_left f w0.le, mul_pos w0 η0]) w0

theorem exists_fit_of_path_bound {V : ℝ} (int : Integrates (fun s => layer u (P.α w) (P.β w) s (Z s)) C) (le : C ≤ 1 + V * w ^ 2 / 2 + w ^ 3)
    (hV : V ∈ Icc 0 2) (small : w ≤ u * (1 - u) * P.η)
    (hα : 1 - w * P.R.mean + w ^ 2 * ‖P.R‖ ^ 2 / 2 - w ^ 3 ≤ P.α w ⊤)
    (hβ : ∀ x, P.ν x ⊤ * (1 + w * (P.F x).mean + w ^ 2 * ‖P.F x‖ ^ 2 / 2 - w ^ 3) ≤ P.ν x ⊤ + P.L x (w • P.F x) ⊤)
    (mean : ∀ x, (1 - u) * (P.F x).mean = u * P.R.mean)
    (far : ∀ x, V ≤ u * ‖P.R‖ ^ 2 + (1 - u) * ‖P.F x‖ ^ 2 - u * (1 - u) * (‖P.G 1 x‖ ^ 2 - P.η)) : ∃ S, P.Fit w S := by
  have w0 := h.pos
  have u0 := hu.1
  have θ0 := sub_pos.2 hu.2
  have η0 := P.mesh.pos
  have σ0 := P.σ_nonneg
  have k : 0 < u * (1 - u) * w := by positivity
  refine h.exists_fit_of_integral_bound hu (Z := fun y => Z (u * (1 - u) * w * y)) (C := (u * (1 - u) * w)⁻¹ * C) (fun _ _ _ => anti (by gcongr))
    (Integrates.congr ⟨int.1.comp_mul_left' k.ne', Measure.integral_comp_mul_left (fun s => layer u (P.α w) (P.β w) s (Z s)) _⟩ (fun y => ?_)
      (by rw [int.2, abs_of_pos (inv_pos.2 k)]; rfl)) ?_
  · rw [layer, mul_add, ← mul_assoc (exp _), ← exp_add]
    congr 3 <;> field_simp
    ring
  obtain ⟨K, e⟩ : ∃ K, K = 1 + w ^ 2 * (V - u * (1 - u) * P.η) / 2 - w ^ 3 := ⟨_, rfl⟩
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => show
      (K - u * P.α w ⊤) * P.ν x ⊤ + u * (1 - u) * w ^ 2 * (P.ν x ⊤ * (‖P.G 1 x‖ ^ 2 / 2)) ≤ (1 - u) * (P.ν x ⊤ + P.L x (w • P.F x) ⊤) by
    have := (P.terms x).nonneg ⊤
    linear_combination mul_le_mul_of_nonneg_left (hβ x) θ0.le + P.ν x ⊤ * (u * hα + w ^ 2 / 2 * far x + e - w * mean x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← β] at a
  have w2 : w ^ 2 ≤ 1 / 9 := by nlinarith only [h.third, w0]
  have w3 : w ^ 3 ≤ w ^ 2 := pow_le_pow_of_le_one w0.le h.le_one (by simp)
  have p : u * (1 - u) * P.η ∈ Icc 0 1 := ⟨by positivity, (mul_le_of_le_one_left η0.le (by nlinarith only [u0, θ0])).trans P.mesh.le⟩
  have q : u * P.α w ⊤ ∈ Icc 0 1 := ⟨mul_nonneg u0.le (h.α_nonneg _), (mul_le_of_le_one_left (h.α_nonneg _) hu.2.le).trans (by
    simpa [α, P.total, P.term₀.bot] using P.term₀.apply_mono (h.within_smul_baseFlag.mono h.le_one) (bot_le (a := ⊤)))⟩
  have b : |(K - u * P.α w ⊤) * (∑ x, P.ν x ⊤ - 1)| ≤ 2 * P.σ := by
    rw [abs_mul, e]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨by linarith only [P.full], by linarith only [P.stable ⊤, P.total]⟩) (abs_nonneg _) zero_le_two
    · nlinarith only [q.2, w2, w3, p.2, hV.1, sq_nonneg w]
    · nlinarith only [q.1, w2, pow_pos w0 3, p.1, hV.2, sq_nonneg w]
  generalize ∑ x, P.ν x ⊤ * (‖P.G 1 x‖ ^ 2 / 2) = B at a ⊢
  rw [inv_mul_le_iff₀ k]
  refine le_of_le_of_eq (b := u * (P.α w ⊤ - 2 * P.σ) + (1 - u) * (P.β w ⊤ - 2 * P.σ) - u * (1 - u) * w ^ 2 * (B - 10 * P.η)) ?_ (by field_simp)
  linarith only [a, (abs_le.1 b).1, e, le, h.cube, mul_le_mul_of_nonneg_left small (sq_nonneg w), pow_pos w0 3]

end Depth
end FiniteCoverTheory.Pack.Setup
