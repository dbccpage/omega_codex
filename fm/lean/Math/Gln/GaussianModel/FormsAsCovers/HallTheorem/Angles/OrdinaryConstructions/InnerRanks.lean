import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.ConditionPaths
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.RankExtension

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles.Regular

variable {r : ℕ} {s : Setting r}

def Sees (σ : Stability s.D) (e : ℚ) (W : ℝ) (H : s.D → ℝ) : Prop := ∀ Y, Total (fun j => |H (Y⟦j⟧) - if j = 0 then s.χ Y 0 else 0|)
  (W * ((σ.comap (s.T e)).mass ((σ.comap (s.T e)).lo (-2) Y) + (σ.comap (s.T (-e))).mass ((σ.comap (s.T (-e))).hi 2 Y)))

theorem small_mul (c : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ x in 𝓝 0, c * x < ε := ((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_lt_const pos

theorem close_of_path {τ : unitInterval → Stability s.D} {w : unitInterval → CentralCharge r} {k : unitInterval → ℝ} {f : Jet r → ℝ} {K K' β ε : ℝ} (path : IsPath τ)
    (g : Good (τ 0) (w 0) K) (good : ∀ t, Good (τ t) (w t) K') (k0 : k 0 = 1) (pos : ∀ t, 0 < k t) (m : β ∈ Ioc 0 (1 / 2)) (ε0 : 0 ≤ ε)
    (small : 2 * K * ε < sin β) (near : ∀ t v, |k t * (w t v).re - f v| ≤ ε * ‖v‖) (nondeg : ∀ v, der v = 0 → |f v| ≤ ε * ‖v‖ → v = 0) : Close (τ 0) (τ 1) β := by
  refine IsPath.close (τ := fun t => (τ t).scale _ (pos t)) path g.speed (speed_nonneg r K) m small (fun t X => ?_) (fun t ζ ζ0 => ?_) 1
  · have e (t) : ((τ t).scale _ (pos t)).proj 0 X = k t * (w t (s.χ X)).re := by simp [Stability.proj, Stability.scale, (good t).Z]
    rw [e, e, Stability.mass_scale]; grw [abs_sub_le _ (f (s.χ X)), near, abs_sub_comm, near, g.bound, k0]; linarith
  obtain ⟨b, n, l⟩ := exists_narrow r K' ζ0
  obtain ⟨d, p, h⟩ := exists_detect (Complex.reCLM.comp (w t)) (fun v x (y : (w t v).re = 0) => nondeg v x (by simpa [y] using near t v)) n.1
  obtain ⟨β, m, drop⟩ := exists_drop n p
  exact ⟨b, (abs_of_pos (mod_cast n.1)).trans_le l.le, β, m.1, drop s (τ t) _ (good t) h⟩

variable (r) in
theorem exists_inner (𝒮 : Stock) {θ β ε : ℝ} (m : |θ| < π / 2) (mβ : β ∈ Ioc 0 1) (pos : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ e : ℚ, |(e : ℝ)| ≤ δ →
    ∀ z : Bool → CentralCharge r, (∀ i, dist (z i) (charge r 1) < δ) → (∀ i, Admissible (z i)) → ∀ K > 0, ∀ ξ > 0, ∀ W ≥ 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ),
    ∀ (s : Setting r) (α : Action 𝒮 s) H σ i, IsLength H → Good σ (z i) K → Sees σ e W H → ∃ τ w, ImChain ξ σ (z i) (4 * (r + 1)) τ w ∧
      ∀ X, (τ.rotate θ).Between (-(π / 2) + β) (π / 2 - β) X →
        Total (fun j => |H (α.apply V (X⟦j⟧)) / N - if j = 0 then ((Complex.exp (θ * .I) • ideal r) (s.χ X)).re else 0|) (ε * ‖s.χ X‖) := by
  have := two_le_pi; have := pi_lt_four; obtain ⟨β0, _⟩ := mβ
  obtain ⟨R, a, k, ca, a0, a1, k0, hk, const⟩ := exists_turned_roots r m
  have big : r ≤ 4 * (r + 1) := by omega
  generalize 4 * (r + 1) = J at *
  obtain ⟨c, c0, sep⟩ := exists_separate r
  obtain ⟨K₀, k₁, k₂⟩ : ∃ K, ‖charge r (R.poly J 0)‖ + 1 ≤ K ∧ 2 * 16 ^ J / c ≤ K := ⟨_, le_max_left .., le_max_right ..⟩
  have K0 : 0 < K₀ := lt_of_lt_of_le (by positivity) k₂
  have S0 := speed_nonneg r K₀
  obtain ⟨d, d0, detect⟩ := exists_detect (Complex.reCLM.comp (Complex.exp (θ * .I) • ideal r)) (ideal_nondeg m) one_pos
  obtain ⟨ζ, ζ0, l₀, l₁, l₂, l₃, l₄⟩ := ((small_mul (2 * K₀) (sin_pos_of_pos_of_lt_pi (half_pos β0) (by angles))).and ((eventually_le_nhds one_pos).and
    ((eventually_le_nhds (half_pos c0)).and ((eventually_lt_nhds d0).and (eventually_le_nhds (half_pos pos)))))).exists_gt
  obtain ⟨δ₀, δ0, path⟩ := exists_paths (r := r) R J ζ ζ0
  filter_upwards [eventually_lt_nhds δ0, small_mul (speed r K₀) (half_pos β0)] with δ δ1 δ2 e le z near adm K Kp ξ ξ0 W W0
  have e₁ : speed r K₀ * |(e : ℝ)| ≤ β / 2 := by grw [le, δ2]
  have e₂ : speed r K₀ * |((-e : ℚ) : ℝ)| ≤ β / 2 := by simpa
  obtain ⟨w, steps, -, hw, hs, K', -, C, C0, path⟩ := path z (fun i => (near i).trans δ1) adm K Kp ξ ξ0
  obtain ⟨_, -, build⟩ := exists_construction r 𝒮 steps 2 (π / 2) (π / 2) (by angles)
  have s0 := sin_pos_of_pos_of_lt_pi β0 (by angles)
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos pos) (4 * W * C * C * (K₀ / sin β))
  obtain ⟨V, N, N0, build⟩ := build η η0
  refine ⟨V, N / k 1, div_pos N0 (hk 1).1, fun s α H σ i len good sees => ?_⟩
  obtain ⟨τ, path, good, chain, flat, mass, jets⟩ := path s σ i good
  refine ⟨_, _, flat, fun X b => ?_⟩
  have near (t u) (l : dist u (charge r (R.poly J t)) < ζ) (v) :
      |k t * ((Complex.exp (a t * .I) • u) v).re - (Complex.exp (θ * .I) * ideal r v).re| ≤ ζ * ‖v‖ := by
    rw [← const t, ← mul_sub, abs_mul, abs_of_pos (hk t).1, _root_.smul_apply, smul_eq_mul, ← Complex.sub_re, ← mul_sub]
    grw [(hk t).2, Complex.abs_re_le_norm]; simpa using (u - _).le_of_opNorm_le ((dist_eq_norm ..).symm.trans_le l.le) v
  have g : Good (τ 0) (w (i, 0)) K₀ := { good 0 with
    norm := by linarith [norm_le_insert' (w (i, 0)) (charge r (R.poly J 0)), dist_eq_norm (w (i, 0)) _ ▸ (hw (i, 0)).2]
    bound X := by
      obtain ⟨k, l, h⟩ := sep (s.χ X)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₂ (by simp))
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      linarith only [h, R.poly_zero k ▸ jets k (l.trans big) X, mul_le_mul_of_nonneg_right l₂ (norm_nonneg (s.χ X))] }
  have close := close_of_path (τ := fun t => (τ t).rotate (a t)) (w := fun t => Complex.exp (a t * .I) • w (i, t)) (fun t x p => by
      filter_upwards [path t _ (half_pos p), ((by fun_prop : Continuous fun u => |a t - a u|).tendsto' t 0 (by simp)).eventually_le_const (half_pos p)] with u h l
      exact (Offset.turns (.refl _) (.refl _) h).mono) (good_rotate g _) (fun t => good_rotate (good t) _) k0 (hk · |>.1) ⟨by angles, by angles⟩ ζ0.le l₀
    (fun t => near t _ (hw (i, t)).2) fun v x y => by
      obtain ⟨b, -, l⟩ := detect v
      rw [move, quot_eq _ (by simp [x]), x, smul_zero, add_zero] at l
      exact norm_le_zero_iff.1 (by nlinarith only [l.trans y, l₃])
  simp only [a0, a1] at close
  have x : ((τ 1).comap (s.T e)).above (-(π / 2)) X := show (τ 1).above _ _ from
    above.of_shift (a := π / 2 - 0) (close.2 _ ((((good_rotate g θ).turns e e₁).above b.1).shift (-1)))
  have y : ((τ 1).comap (s.T (-e))).below (π / 2) X := show (τ 1).below _ _ from
    below.mono (a := π / 2 - 0) (close.1 _ (((good_rotate g θ).turns _ e₂).below b.2).mono)
  have m₀ : (τ 0).mass X ≤ K₀ / sin β * ‖s.χ X‖ := by
    have := (Stability.mass_mul_cos_le _ (θ := 0) (w := π / 2 - β) b.mono (by angles)).trans (Stability.proj_le ..)
    rw [Stability.mass_rotate, cos_pi_div_two_sub, (good_rotate g θ).Z] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ s0]; exact this.trans (ContinuousLinearMap.le_of_opNorm_le _ (good_rotate g θ).norm _)
  have m₁ {e : ℚ} (l : speed r K₀ * |(e : ℝ)| ≤ β / 2) : ((τ 1).comap (s.T e)).mass X ≤ C * (C * (2 * (K₀ / sin β * ‖s.χ X‖))) := by
    grw [Stability.mass_comap, (mass 1 _).1, (mass 0 _).2, g.mass_twist (l.trans (by angles)), m₀]
  obtain ⟨cl, build⟩ := build s α X
  have lo := (build _ _ (chain.comap e)).1 x; have hi := (build _ _ (chain.comap (-e))).2 y
  grw [(Stability.mass_lo_eq_zero _).2 x, m₁ e₁] at lo; grw [(Stability.mass_hi_eq_zero _).2 y, m₁ e₂] at hi
  have main : Total (fun j => |H ((α.apply V X)⟦j⟧) - if j = 0 then s.χ (α.apply V X) 0 else 0| / N) (ε / 2 * ‖s.χ X‖) := fun J => by
    rw [← Finset.sum_div, div_le_iff₀ N0]; grw [sees _ J, lo, hi, ← small.le]; exact le_of_eq (by ring)
  replace cl : s.χ (α.apply V X) 0 = N * (fold steps (charge r 1) (s.χ X)).re := by
    simpa [centralCharge_apply, Fin.sum_univ_succ, Polynomial.coeff_one] using congrArg Complex.re (cl (charge r 1))
  replace near := near 1 _ hs (s.χ X)
  rw [a1] at near; grw [l₄] at near
  refine (main.add (.single (e := ε / 2 * ‖s.χ X‖) (by positivity))).mono (fun j => ?_) (by linarith only)
  refine (abs_sub_le _ ((if j = 0 then s.χ (α.apply V X) 0 else 0) / (N / k 1)) _).trans (add_le_add ?_ ?_)
  · rw [len.iso (α.shift V X j).some, ← sub_div, abs_div]; gcongr; exact (le_div_self N0.le (hk 1).1 (hk 1).2).trans (le_abs_self _)
  · split; swap; simp
    rw [cl, div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ N0.ne', mul_comm _ (k 1)]; simpa using near

end FormsAsCovers.Hall.Angles.Ordinary
