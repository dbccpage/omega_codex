import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.ConeCentralCharge
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.PolynomialRootPath
import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Straightening Filter Topology FormsAsCovers.Hall.Angles.Regular

variable {r : ℕ} {s : Setting r} {σ τ : Stability s.D} {z : CentralCharge r} {K : ℝ}

theorem charge_additive (s : Setting r) (z : CentralCharge r) : TriAdditive fun X => z (s.χ X) := s.additive.map z.toAddMonoidHom

theorem good_rotate (h : Good σ z K) (a : ℝ) : Good (σ.rotate a) (Complex.exp (a * .I) • z) K where
  Z X := congrArg (Complex.exp (a * .I) * ·) (h.Z X)
  complete := by rw [Stability.mass_rotate]; exact h.complete.of_bounded fun _ ⟨_, _, k⟩ => ⟨_, _, fun n => ⟨(k n).1, (k n).2⟩⟩
  norm := by simpa [norm_smul] using h.norm
  bound := by simpa using h.bound
  rough := let ⟨β, l, ε, p, t⟩ := h.rough; ⟨β, l, ε, p, fun b k =>
    ⟨fun θ _ x => show σ.below _ _ from ((t b k).below (θ := θ - a) x).mono, fun θ _ x => show σ.above _ _ from ((t b k).above (θ := θ - a) x).mono⟩⟩

def ImChain (ζ : ℝ) (σ : Stability s.D) (z : CentralCharge r) : ℕ → Stability s.D → CentralCharge r → Prop
  | 0, τ, w => σ = τ ∧ z = w
  | l + 1, τ, w => ∃ ρ u η, ImChain ζ σ z l ρ u ∧ IsStep ρ τ η (-Complex.I) ∧ |(η : ℝ)| < ζ ∧ w = step η (-Complex.I) u ∧ ∀ X, τ.Z X = w (s.χ X)

theorem ImChain.mono {ζ ζ' l w} (h : ImChain ζ σ z l τ w) (le : ζ ≤ ζ') : ImChain ζ' σ z l τ w := by
  induction l generalizing τ w with
  | zero => exact h
  | succ l ih => obtain ⟨_, _, _, a, b, c, d⟩ := h; exact ⟨_, _, _, ih a, b, c.trans_le le, d⟩

variable (r) in
theorem exists_flat_step (K0 : 0 < K) : ∃ K' > 0, ∃ C ≥ 0, ∃ φ ∈ Ico 0 (π / 2), ∀ (s : Setting r) (σ : Stability s.D) z, Good σ z K →
    ∃ τ, Good τ (step 0 (-Complex.I) z) K' ∧ Offset σ τ (-(π / 2)) φ ∧ ∀ X, τ.mass X ≤ C * σ.mass X ∧ σ.mass X ≤ 4 * τ.mass X := by
  have := two_le_pi
  have big : 1 / 2 ≤ 2 * K * K + 1 := by nlinarith
  have mem := sectorAngle_mem one_half_pos big
  have cp := cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos pi_pos)).trans_le mem.1, mem.2⟩
  obtain ⟨ε, pos, near⟩ := Metric.eventually_nhds_iff.1 (((by fun_prop : Continuous fun a => K * (‖quot (r := r) a - der‖ * K)).tendsto' 0 0 (by simp)).eventually_le_const
    (u := 1 / 8) (by simp))
  obtain ⟨η, n, small⟩ := exists_narrow r K pos
  have η0 : (0 : ℝ) < η := mod_cast n.1
  have η1 : (η : ℝ) ≤ 1 := by nlinarith only [n.2, two_le_speed r K, η0]
  replace near := @near η (by rwa [Real.dist_0_eq_abs, abs_of_pos η0])
  refine ⟨4 * K, by positivity, (2 * K * K + 1) / cos _, div_nonneg (by positivity) cp.le, _, mem, fun s σ z h => ?_⟩
  have norm : ‖step 0 (-Complex.I) z‖ ≤ 2 * K := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [step_apply, quot_zero]; grw [norm_add_le, norm_mul, z.le_of_opNorm_le h.norm, z.le_of_opNorm_le h.norm, norm_der]; simp; linarith
  have bd (X) : ‖step 0 (-Complex.I) z (s.χ X)‖ ≤ (2 * K * K + 1) * (σ.rotate (-(π / 2))).mass X := by
    rw [Stability.mass_rotate]; linarith [ContinuousLinearMap.le_of_opNorm_le_of_le _ norm (h.bound X), σ.mass_nonneg X]
  have ahead : Ahead (σ.rotate (-(π / 2))) (fun X => step 0 (-Complex.I) z (s.χ X)) (1 / 2) := ⟨η / 8, by positivity, fun θ X b => by
    replace b : σ.Between (θ + π / 2 - η / 8) (θ + π / 2) X := Between.mono (a := θ - η / 8 - -(π / 2)) (b := θ - -(π / 2)) ⟨b.1, b.2⟩
    have m0 := σ.mass_nonneg X
    have h₁ := σ.proj_nonneg (θ := θ) ⟨((h.turns _ (n.mem ⟨n.1.le, le_rfl⟩)).above b.1).mono, h.speed.up (speed_nonneg r K) n.1.le b.2⟩
    have h₂ := σ.rk_eq_proj (θ := θ) b.mono ▸ rk_le_of_above σ (θ := θ) (η := η / 8) b.1 (by positivity)
    have h₃ := σ.mass_mul_cos_le (θ := θ + π / 2) (w := 1 / 2) b.mono (by angles)
    have h₄ := le_of_abs_le ((abs_re_le (θ := θ)).trans (z.le_of_opNorm_le_of_le h.norm ((quot η - der).le_opNorm_of_le (h.bound X))))
    have h₅ : 0 ≤ σ.mass X / 8 + re θ (z (quot η (s.χ X))) := nonneg_of_mul_nonneg_right (by simp [Stability.proj, h.Z_twist, re] at h₁ h₂ ⊢; linarith) η0
    simp [Stability.proj, re, step_apply, h.Z, cos_add_pi_div_two, sin_add_pi_div_two] at h₃ h₄ h₅ ⊢
    linarith [mul_le_mul_of_nonneg_right near m0, mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := 2⁻¹)) m0]⟩
  obtain ⟨τ, eZ, t⟩ := ahead.exists (good_rotate h _).complete (charge_additive s _) one_half_pos big bd
  have ge (X) : σ.mass X ≤ 4 * τ.mass X := by have := (eZ ▸ ahead).le_mass (by simp) t mem X; rw [Stability.mass_rotate] at this; linarith
  have le (X) : τ.mass X ≤ (2 * K * K + 1) / cos (sectorAngle (1 / 2) (2 * K * K + 1)) * σ.mass X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ cp, ← σ.mass_rotate (a := -(π / 2))]
    exact Stability.mass_le_of_turns _ (F := id) (fun _ _ _ t => t) t mem (eZ ▸ bd) X
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (sub_pos.2 mem.2) (speed r K)
  exact ⟨τ, ⟨congrFun eZ, ((good_rotate h _).complete.of_turns t).of_le τ.isNorm (by simpa using ge) (by rw [Stability.mass_rotate]; exact le), by linarith,
    fun X => by grw [h.bound, ge]; linarith, _, by rw [sub_self, abs_zero]; linarith [mem.2], ε, p, fun a k =>
      Offset.turns t t (h.turns a (mul_le_mul_of_nonneg_left k (speed_nonneg r K)))⟩, t, fun X => ⟨le X, ge X⟩⟩

theorem exists_flat_steps (z : CentralCharge r) (K0 : 0 < K) (l : ℕ) : ∃ K' > 0, ∃ C ≥ 0, ∀ ε > 0, ∃ ζ > 0, ∀ (s : Setting r) (σ : Stability s.D), Good σ z K →
    ∃ ρ, Good ρ ((step 0 (-Complex.I))^[l] z) K' ∧ (∀ X, ρ.mass X ≤ C * σ.mass X ∧ σ.mass X ≤ 4 ^ l * ρ.mass X) ∧
      (∀ k ≤ l, ∀ X, ‖(step 0 (-Complex.I))^[k] z (s.χ X)‖ ≤ 4 ^ l * ρ.mass X) ∧
        ∀ τ w, ImChain ζ σ z l τ w → dist w ((step 0 (-Complex.I))^[l] z) < ε ∧ ρ.Turns τ.toSlicing id ε := by
  induction l with
  | zero =>
    exact ⟨K, K0, 1, zero_le_one, fun ε p => ⟨1, one_pos, fun s σ h => ⟨σ, h, by simp, by simpa [h.Z] using σ.norm_Z_le, by
      rintro _ _ ⟨rfl, rfl⟩; exact ⟨by simpa, (Turns.refl _).mono p.le⟩⟩⟩⟩
  | succ l ih =>
    obtain ⟨K₁, K1, C, C0, ih⟩ := ih
    obtain ⟨K₂, K2, C', C1, φ, ⟨_, _⟩, next⟩ := exists_flat_step r K1
    refine ⟨K₂, K2, C' * C, by positivity, fun ε pos => ?_⟩
    obtain ⟨d, d0, d1, d2, d3⟩ := ((eventually_le_nhds pos).and (((continuous_mul_const K₂).tendsto' 0 0 (by simp)).eventually ((eventually_le_nhds (half_pos pos)).and
      (eventually_lt_nhds (Stability.rigidBound_pos (β := φ / 2 + 3 * π / 4) (by angles) (by angles)))))).exists_gt
    obtain ⟨e, e0, cont⟩ := Metric.continuous_iff.1 (continuous_step (r := r) continuous_fst (continuous_const (y := -Complex.I)) continuous_snd) (0, (step 0 (-Complex.I))^[l] z) d d0
    obtain ⟨ζ, ζ0, ih⟩ := ih (min e (π / 4 - φ / 2)) (lt_min e0 (by angles))
    refine ⟨min ζ e, lt_min ζ0 e0, fun s σ h => ?_⟩
    obtain ⟨ρ, g, mass, jets, ih⟩ := ih s σ h
    obtain ⟨ρ', g', off, mass'⟩ := next s ρ _ g
    rw [Function.iterate_succ_apply']
    refine ⟨ρ', g', fun X => ⟨by grw [(mass' X).1, (mass X).1, mul_assoc], by grw [(mass X).2, (mass' X).2, pow_succ, mul_assoc]⟩, fun k le X => ?_, ?_⟩
    · obtain le | rfl := Nat.of_le_succ le; grw [jets k le, (mass' X).2, pow_succ, mul_assoc]
      rw [Function.iterate_succ_apply', ← g'.Z]; exact (ρ'.norm_Z_le X).trans (le_mul_of_one_le_left (by simp) (one_le_pow₀ (by simp)))
    rintro τ' _ ⟨τ, u, η, chain, st, small, rfl, Z⟩
    obtain ⟨near, t⟩ := ih τ u (chain.mono (min_le_left ..))
    replace near := cont (η, u) (max_lt ((Real.dist_0_eq_abs _).trans_lt (lt_min_iff.1 small).2) (lt_min_iff.1 near).1)
    have o : Offset τ τ' (-(π / 2)) (π / 2) :=
      ⟨fun θ _ b => (st.lower (θ := θ - -(π / 2)) b).mono, fun θ _ b => (raises_id_iff.1 st.upper (θ := θ - -(π / 2)) b).mono⟩
    refine ⟨near.trans_le d1, (Stability.rigid (off.turns o (t.mono (min_le_right ..)) |>.mono (by simp; angles)) (fun X => ?_) (by angles) (by positivity) d3).mono⟩
    rw [g'.Z, Z, mul_assoc]; exact ContinuousLinearMap.le_of_opNorm_le_of_le _ ((dist_eq_norm' ..).symm.trans_le near.le) (g'.bound X)

def ideal (r : ℕ) : CentralCharge r := charge r ((.X + .C (-Complex.I)) ^ (4 * (r + 1)))

variable (r) in
theorem exists_reference : ∃ K₀ > 0, ∀ β > 0, ∃ δ > 0, ∀ z : CentralCharge r, dist z (charge r 1) < δ → ∀ K > 0, ∃ ζ > 0, ∃ C, ∀ (s : Setting r) (σ : Stability s.D),
    Good σ z K → ∃ ρ, Good ρ (ideal r) K₀ ∧ Shear.Comparable σ ρ C ∧ ∀ τ w, ImChain ζ σ z (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id β := by
  have big : r ≤ 4 * (r + 1) := by omega
  unfold ideal; generalize 4 * (r + 1) = J at big
  obtain ⟨c, c0, sep⟩ := exists_separate r
  obtain ⟨L, L0, hL⟩ : ∃ L > 0, L * c = 2 * 4 ^ J := ⟨_, by positivity, div_mul_cancel₀ _ c0.ne'⟩
  refine ⟨max ‖charge r ((.X + .C (-Complex.I)) ^ J)‖ (L * 2), by positivity, fun β pos => ?_⟩
  obtain ⟨ε, ε0, ε1, ε2, ε3⟩ := ((eventually_le_nhds (half_pos c0)).and (((continuous_mul_const L).tendsto' 0 0 (by simp)).eventually
    ((eventually_le_nhds (b := 1 / 4) (by simp)).and (eventually_le_nhds (b := β / 4) (by positivity))))).exists_gt
  have cont : Continuous (step (r := r) 0 (-Complex.I)) := continuous_step (η := fun _ => 0) (γ := fun _ => -Complex.I) (z := fun z => z) continuous_const continuous_const continuous_id
  have lim (k : ℕ) : Tendsto (step 0 (-Complex.I))^[k] (𝓝 (charge r 1)) (𝓝 (charge r ((.X + .C (-Complex.I)) ^ k))) := by
    induction k with
    | zero => rw [pow_zero]; exact tendsto_id
    | succ k ih => rw [Function.iterate_succ', pow_succ, ← step_centralCharge]; exact (cont.tendsto _).comp ih
  obtain ⟨δ, δ0, near⟩ := Metric.eventually_nhds_iff.1 ((finite_Iic J).eventually_all.2 fun k _ => Metric.tendsto_nhds.1 (lim k) ε ε0)
  refine ⟨δ, δ0, fun z d K K0 => ?_⟩
  replace near (k : ℕ) (l : k ≤ J) (v : Jet r) : ‖charge r ((.X + .C (-Complex.I)) ^ k) v - (step 0 (-Complex.I))^[k] z v‖ ≤ ε * ‖v‖ :=
    (charge r ((.X + .C (-Complex.I)) ^ k) - (step 0 (-Complex.I))^[k] z).le_of_opNorm_le (by rw [← dist_eq_norm']; exact (near d k l).le) v
  obtain ⟨K', -, C, C0, h⟩ := exists_flat_steps z K0 J
  obtain ⟨ζ, ζ0, h⟩ := h _ (half_pos pos)
  refine ⟨ζ, ζ0, max C (4 ^ J) * 2, fun s σ g => ?_⟩
  obtain ⟨ρ, g, mass, jets, h⟩ := h s σ g
  have bd (X) : ‖s.χ X‖ ≤ L * ρ.mass X := by
    obtain ⟨k, l, h⟩ := sep (s.χ X)
    refine le_of_mul_le_mul_right ?_ c0
    rw [mul_right_comm, hL]
    linarith [near k (l.trans big) (s.χ X), jets k (l.trans big) X, norm_le_insert' (charge r ((.X + .C (-Complex.I)) ^ k) (s.χ X)) ((step 0 (-Complex.I))^[k] z (s.χ X)),
      mul_le_mul_of_nonneg_right ε1 (norm_nonneg (s.χ X))]
  replace near := near J le_rfl
  generalize charge r ((.X + .C (-Complex.I)) ^ J) = u at near ⊢
  have close (X) : ‖u (s.χ X) - ρ.Z X‖ ≤ ε * L * ρ.mass X := by
    rw [g.Z, mul_assoc]; exact (near (s.χ X)).trans (mul_le_mul_of_nonneg_left (bd X) ε0.le)
  obtain ⟨τ, eZ, complete, t, m⟩ := Shear.exists_deform (σ := ρ) (Z := fun X => u (s.χ X)) g.complete (charge_additive s u) ⟨by positivity, ε2⟩ close
  obtain ⟨e, p, l⟩ := exists_pos_mul_lt one_pos (speed r K')
  exact ⟨τ, ⟨congrFun eZ, complete, le_max_left .., fun X => by have := τ.mass_nonneg X; grw [bd, m.2, ← le_max_right, mul_assoc], _, by linarith [two_le_pi], e, p,
    fun a k => (t.symm.comp (g.turns a (mul_le_mul_of_nonneg_left k (speed_nonneg r K')))).comp t⟩,
    Shear.Comparable.trans ⟨fun X => (mass X).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by simp)),
      fun X => (mass X).2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by simp))⟩ m (by positivity) zero_le_two,
    fun τ' w chain => (t.symm.comp (h τ' w chain).2).mono⟩

end FormsAsCovers.Hall.Angles.Ordinary
