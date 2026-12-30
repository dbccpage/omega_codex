import Gln.GaussianModel.AllRanks.SmallDirections.MeasureIntegrals
import Gln.GaussianModel.AllRanks.SmallDirections.Defs

noncomputable section

namespace Grand.Scalar

open Finset Filter Topology 𝔸 Test Real MeasureTheory
open scoped FourierTransform

variable {n N : ℕ} {X R : ℝ} {t : Fin n → ℚ} {T : Finset (Fin n → ℚ)}

def frac (N : ℕ) (u : Fin n → ℤ) : Fin n → ℚ := (N : ℚ)⁻¹ • fun i => (u i : ℚ)

theorem frac_apply (u : Fin n → ℤ) (i) : frac N u i = u i / N := inv_mul_eq_div ..

theorem frac_injective (z : N ≠ 0) : Function.Injective (frac (n := n) N) := fun _ _ h => funext fun i => by simpa [frac, z] using congrFun h i

theorem norm_intCast (u : Fin n → ℤ) : ‖fun i => (u i : ℚ)‖ = ‖u‖ := by
  simp only [Pi.norm_def]; congr 2

theorem norm_frac (u : Fin n → ℤ) : ‖frac N u‖ = ‖u‖ / N := by rw [frac, norm_smul, norm_intCast]; simp [← Rat.norm_cast_real, inv_mul_eq_div]

theorem ratToFinite_mem_iff : ratToFinite t ∈ lattice (Fin n) (N : ℚ)⁻¹ ↔ ∃ u, frac N u = t := by
  simp only [ratToFinite_mem_lattice, Classical.skolem, funext_iff]; rfl

theorem exists_frac (z : N ≠ 0) (x : 0 < X) (h : addr X t ∈ box n R N) : ∃ u ∈ cube n (R * N * X), frac N u = t := by
  obtain ⟨u, rfl⟩ := ratToFinite_mem_iff.1 h.2
  refine ⟨u, mem_cube_iff.2 fun i => ?_, rfl⟩
  rw [mul_assoc, ← div_le_iff₀ (by positivity)]
  simpa [addr_apply, frac_apply, abs_div, abs_of_pos x, div_div] using abs_le_of_mem_box h i

theorem card_cube_le' {Y : ℝ} (h : 1 ≤ Y) : (#(cube n Y) : ℝ) ≤ (3 * Y) ^ n := (card_cube_le (by linarith)).trans (by gcongr 1; linarith)

theorem sum_addr_le (n : ℕ) : ∃ A > 0, ∀ (F : (Fin n → ℚ) → ℝ) (N : ℕ) (X c : ℝ), N ≠ 0 → 0 < X → (∀ t, 0 ≤ F t) →
    (∀ R ≥ 1, ∑ u ∈ cube n (R * N * X), F (frac N u) ≤ c * (R ^ n * R ^ (1 / 4 : ℝ))) → ∀ T : Finset _, ∑ t ∈ T, F t * major N (addr X t) ≤ A * c := by
  classical
  obtain ⟨A, p, h⟩ := sum_major_le n
  refine ⟨A, p, fun F N X c z x f l T => h T F _ N c f fun R r => le_trans ?_ (l R r)⟩
  rw [← sum_image (frac_injective z).injOn]
  exact sum_le_sum_of_subset_of_nonneg (fun t m => mem_image.2 (exists_frac z x (mem_filter.1 m).2)) fun t _ _ => f t

theorem sum_slow_le (n : ℕ) : ∃ A > 0, ∀ (F : (Fin n → ℚ) → ℝ) (N : ℕ) (X c : ℝ), N ≠ 0 → 1 ≤ X → (∀ t, 0 ≤ F t) →
    (∀ R ≥ 1, ∀ u, ‖frac N u‖ ≤ R * X → F (frac N u) ≤ c * R ^ (1 / 4 : ℝ)) → ∀ T : Finset _, ∑ t ∈ T, F t * major N (addr X t) ≤ A * c * (N * X) ^ n := by
  obtain ⟨A, p, h⟩ := sum_addr_le n
  refine ⟨A * 3 ^ n, by positivity, fun F N X c z x f l T => (h F N X (c * (3 * (N * X)) ^ n) z (by linarith) f (fun R r => ?_) T).trans_eq (by ring)⟩
  have : 0 ≤ c := by simpa using (f _).trans (l 1 le_rfl 0 (by simp [norm_frac]; linarith))
  have : (1 : ℝ) ≤ N := mod_cast z.bot_lt
  grw [sum_le_sum fun u m => l R r u (by grw [norm_frac, (mem_cube (by positivity)).1 m]; exact le_of_eq (by field)), sum_const, nsmul_eq_mul,
    card_cube_le' (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le r this) x)]
  exact le_of_eq (by ring)

theorem summable_major (z : N ≠ 0) (x : 1 ≤ X) : Summable fun t : Fin n → ℚ => major N (addr X t) :=
  let ⟨A, _, h⟩ := sum_slow_le n
  summable_of_sum_le (c := A * (N * X) ^ n) (fun _ => major_nonneg ..) fun T => by
    simpa using h 1 N X 1 z x (by simp) (fun R r _ _ => by simpa using one_le_rpow r (by norm_num)) T

def dualPt (X : ℝ) (η : Fin n → ℝ) (l : Fin n → ℚ) : Fin n → 𝔸 := fun i => (X * (l i - η i), algebraMap ℚ 𝔸f (l i))

theorem hasSum_poisson (φ : Test (Fin n) ℂ) (x : 0 < X) (η : Fin n → ℝ) : (Summable fun l => ‖transform φ (dualPt X η l)‖) ∧
    HasSum (fun t => φ (addr X t) * 𝐞 (∑ i, η i * t i)) (X ^ n * ∑' l, transform φ (dualPt X η l)) := by
  let g := Matrix.GeneralLinearGroup.scalar (Fin n) (idele (.mk0 X x.ne')⁻¹ 1)
  let χ := Test.translate (fun i => (η i, 0)) (g • transform φ)
  have a (l) : χ (rat l) = transform φ (dualPt X η l) := by
    simp only [χ, g, Test.translate_apply, act_apply, ← map_inv, scalar_mulVec]; congr 1; ext <;> simp [dualPt]
  have b (t) : X ^ n * transform χ (rat (-t)) = φ (addr X t) * 𝐞 (∑ i, η i * t i) := by
    have : (X : ℂ) ≠ 0 := mod_cast x.ne'
    rw [transform_translate, modulate_apply, transform_act, transform_transform, absDet_scalar, inorm_idele, show g.1.transpose = g.1 from Matrix.diagonal_transpose _,
      scalar_mulVec, psi_of_mem (by simp [dotProduct, Prod.snd_sum]), show -((idele (.mk0 X x.ne')⁻¹ 1).1 • rat (-t)) = addr X t by ext <;> simp [addr_apply, inv_mul_eq_div]]
    simp [dotProduct, Prod.fst_sum, abs_of_pos x, mul_comm (η _)]; field
  refine ⟨by simpa only [a] using summable_rat χ, ?_⟩
  simp only [← a, ← b, ← poisson χ]
  exact ((Equiv.neg _).hasSum_iff.2 (summable_rat (transform χ)).of_norm.hasSum).mul_left _

theorem tendsto_sum {I : Type*} {l : Filter I} {X : I → ℝ} {T : I → Finset (Fin n → ℚ)} (φ : Test (Fin n) ℝ) (x : Tendsto X l atTop)
    (c : ∀ᶠ i in l, Covers (X i) (T i) φ) : Tendsto (fun i => (∑ t ∈ T i, φ (addr (X i) t)) / X i ^ n) l (𝓝 (∫ x, φ x)) := by
  classical
  have z := φ.level_ne_zero
  have eq (X : ℝ) (t : Fin n → ℚ) : ‖real (dualPt X 0 t)‖ = |X| * ‖real (addr 1 t)‖ := by
    rw [← norm_eq_abs, ← norm_smul]; congr 1; ext; simp [dualPt, addr_apply]
  have a : Tendsto (fun X => ∑' t, hat φ (dualPt X 0 t)) atTop (𝓝 (∑' t : Fin n → ℚ, if t = 0 then hat φ 0 else 0)) := by
    refine tendsto_tsum_of_dominated_convergence ((summable_major z le_rfl).mul_left (decay (hat φ))) (fun t => ?_) ((eventually_ge_atTop 1).mono fun X x t => ?_)
    · split_ifs with e
      · exact tendsto_const_nhds.congr fun X => congrArg _ (by ext <;> simp [dualPt, e])
      refine squeeze_zero_norm (fun X => norm_le_decay ..) ?_
      have p : 0 < ‖real (addr 1 t)‖ := norm_pos_iff.2 fun h => e (funext fun i => by simpa [addr_apply] using congr($h i))
      simpa only [weight, eq, mul_zero] using! ((tendsto_rpow_neg_atTop (y := n + 1 / 2) (by positivity)).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_abs_atTop_atTop.atTop_mul_const p))).const_mul (decay (hat φ))
    · refine ((lives_hat dvd_rfl z).norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg ..))
      rw [major, major, show finite (dualPt X 0 t) = finite (addr 1 t) from rfl]; split_ifs; swap; rfl
      exact rpow_le_rpow_of_nonpos (by positivity) (by grw [eq, ← le_abs_self, ← x, one_mul]) (neg_nonpos.2 (by positivity))
  rw [tsum_ite_eq] at a
  obtain ⟨A, -, h⟩ := sum_slow_le n
  rw [← mirror_apply_zero]
  refine ((Complex.continuous_re.tendsto _).comp (a.comp x)).congr_dist (squeeze_zero' (by simp) ?_
    (by simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (y := 1 / 4) (by simp)).comp x).const_mul (decay φ * A * φ.level ^ n)))
  filter_upwards [c, x.eventually_ge_atTop 1] with i c x
  dsimp only [Function.comp]; generalize X i = X, T i = T at c x
  have p : 0 < X := by linarith
  have s : HasSum (fun t => φ (addr X t)) (X ^ n * (∑' t, hat φ (dualPt X 0 t)).re) := by
    simpa [← Complex.ofReal_pow, hat_eq] using Complex.hasSum_re (hasSum_poisson (toComplex φ) p 0).2
  refine le_of_tendsto (f := fun U : Finset _ => dist ((∑ t ∈ U, φ (addr X t)) / X ^ n) _) (x := atTop)
    (.dist (by simpa [p.ne'] using Tendsto.div_const s (X ^ n)) tendsto_const_nhds) ((eventually_ge_atTop T).mono fun U u => ?_)
  have far := h (fun t => if ‖t‖ ≤ X ^ 2 then 0 else 1) _ X (X ^ (-(1 / 4) : ℝ)) z x (fun _ => by positivity) (fun R r u l => by
    split_ifs with k
    · positivity
    rw [rpow_neg p.le, one_le_inv_mul₀ (by positivity)]; gcongr; nlinarith) (U \ T)
  rw [dist_eq, ← sub_div, ← sum_sdiff_eq_sub u, abs_div, abs_of_pos (pow_pos p n), div_le_iff₀ (pow_pos p n)]
  refine ((abs_sum_le_sum_abs ..).trans ?_).trans ((mul_le_mul_of_nonneg_left far (apply_nonneg decay φ)).trans_eq (by ring))
  rw [mul_sum]; gcongr with t m
  split_ifs with k
  · simp [not_imp_comm.1 (c t k) (mem_sdiff.1 m).2]
  · simpa using (lives dvd_rfl z).norm_le (addr X t)

end Grand.Scalar
