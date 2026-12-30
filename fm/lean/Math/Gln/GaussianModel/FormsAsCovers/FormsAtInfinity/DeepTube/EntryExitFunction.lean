import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.FlatWithErrors

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.𝔸 Grand.Entry FormsAsCovers.Tube Tests.Flat Set Metric Filter Topology MeasureTheory Real WithLp
open scoped SchwartzMap

variable {n : ℕ} {w τ : ℝ} {g : Label n} {a y b : (Fin n → ℤ) → ℝ}

noncomputable def teeth (w : ℝ) (g : Label n) (a : (Fin n → ℤ) → ℝ) (u : Fin n → ℝ) : ℝ := ∑' t, a t * β w (comb g (int t) - u)

structure Fine (w : ℝ) (g : Label n) : Prop where
  pos : 0 < w
  le : w ≤ 8⁻¹
  near : n * dist g std ≤ 8⁻¹

namespace Fine

variable (h : Fine w g)
include h

theorem exists_tooth (u) : ∃ t, ∀ k ≠ t, β w (comb g (int k) - u) = 0 := by
  by_cases! e : ∃ t, ‖comb g (int t) - u‖ < w
  · refine e.imp fun t l k ne => β_eq_zero h.pos ?_
    have := le_norm_comb h.near (sub_ne_zero.2 ne)
    rw [map_sub, map_sub, ← sub_sub_sub_cancel_right _ _ u] at this
    linarith [this.trans (norm_sub_le ..), h.le]
  · exact ⟨0, fun k _ => β_eq_zero h.pos (e k)⟩

theorem exists_teeth (u) : ∃ t, ∀ a, teeth w g a u = a t * β w (comb g (int t) - u) :=
  (h.exists_tooth u).imp fun t e a => tsum_eq_single t fun k ne => by simp [e k ne]

theorem le_teeth (p : ∀ t, 0 ≤ a t) (u t) : a t * β w (comb g (int t) - u) ≤ teeth w g a u :=
  let ⟨k, e⟩ := h.exists_tooth u
  (hasSum_single (f := fun t => a t * β w (comb g (int t) - u)) k fun k ne => by simp [e k ne]).summable.le_tsum t fun _ _ => mul_nonneg (p _) (β_mem h.pos _).1

theorem teeth_zero (a) : teeth w g a 0 = a 0 := by
  rw [teeth, tsum_eq_single 0 fun t z => by rw [β_eq_zero h.pos (by simpa using by linarith [le_norm_comb h.near z, h.le]), mul_zero]]
  simp [β, (isBump_round h.pos).zero]

theorem continuous_teeth (a) : Continuous (teeth w g a) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  obtain ⟨N, hN⟩ := exists_int_gt (2 * ‖u‖ + 2)
  refine (show ContinuousAt (fun u => ∑ t ∈ Finset.Icc (fun _ => -N) fun _ => N, a t * β w (comb g (int t) - u)) u by fun_prop).congr ?_
  filter_upwards [closedBall_mem_nhds u one_pos] with v m
  refine (tsum_eq_sum fun t k => mul_eq_zero_of_right _ (β_eq_zero h.pos ?_)).symm
  contrapose! k
  have this i : |t i| ≤ N := by
    have : ‖(t i : ℝ)‖ ≤ ‖int t‖ := norm_le_pi_norm (int t) i
    have : ‖(t i : ℝ)‖ ≤ N := by
      linarith [(norm_comb h.near (int t)).1, norm_le_norm_add_norm_sub' (comb g (int t)) v, norm_le_of_mem_closedBall m, h.le, norm_nonneg u]
    exact_mod_cast Real.norm_eq_abs _ ▸ this
  exact Finset.mem_Icc.2 ⟨fun i => (abs_le.1 (this i)).1, fun i => (abs_le.1 (this i)).2⟩

theorem poisson : (∀ l, 0 ≤ coef w g l) ∧ ∀ s, HasSum (fun l => coef w g l * cos (2 * π * s ⬝ᵥ int l)) (teeth w g 1 (comb g s)) := by
  obtain ⟨hw, l, d⟩ := h
  let A := (LinearEquiv.ofInjectiveEndo _ (comb_injective d)).toContinuousLinearEquiv
  let A' : Euc (Fin n) ≃L[ℝ] Euc (Fin n) := (EuclideanSpace.equiv ..).trans (A.trans (EuclideanSpace.equiv ..).symm)
  obtain ⟨F, eF, B⟩ : ∃ F, (∀ u, F u = β w (comb g u.ofLp)) ∧ ∀ ξ, 0 ≤ cosine (⇑(F : 𝓢(Euc (Fin n), ℝ))) ξ :=
    ⟨subst A' (Entry.round _ w), fun _ => rfl, ((isBump_round hw).subst (w' := (‖A'.symm.toContinuousLinearMap‖ + 1) * w) A' fun u k => by
      have := A'.symm.toContinuousLinearMap.le_opNorm (A' u)
      rw [ContinuousLinearEquiv.coe_coe, A'.symm_apply_apply] at this
      nlinarith [norm_nonneg A'.symm.toContinuousLinearMap]).definite⟩
  have even (u) : F (-u) = F u := by simpa [eF, β] using (isBump_round hw).even _
  have co (l) : cosine F ((-2 * π) • innerSL ℝ (ι l)) = coef w g l := by
    rw [coef, ← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding, cosine]
    congr 1 with u
    simp [eF, EuclideanSpace.inner_eq_star_dotProduct, show (ι l).ofLp = int l from rfl]
  refine ⟨fun l => co l ▸ B _, fun s => ?_⟩
  let φ := bump F 1 (vec (toLp 2 s) 0)
  have lev : φ.level ∣ 1 := level_bump_dvd (by simp) dvd_rfl
  have val t : φ (diag t) = β w (comb g (int t) - comb g s) := by
    rw [bump_of_mem (by simpa using finite_diag_mem t), eF, ← map_sub (comb g), real_diag]; rfl
  convert hasSum_diag ((Test.level_mirror_dvd _).trans lev) using 1
  · ext l; exact (co l ▸ mirror_bump even s l).symm
  · rw [tsum_mirror, ← (hasSum_diag lev).tsum_eq]; simp [teeth, val]

theorem exists_expands (zero : y 0 = 0) (early : ∀ t ≠ 0, y t ≤ τ) (late : ∀ l, τ ≤ b l) {Q F : (Fin n → ℝ) → ℝ} (cF : Continuous F) (le : Q ≤ F)
    (sum : ∀ s, HasSum (fun l => (b l - τ) * coef w g l * (1 - cos (2 * π * s ⬝ᵥ int l))) (Q s)) :
    ∃ T, Continuous T ∧ Expands w T g y b ∧ ∀ s, T (comb g s) = τ - teeth w g (τ - y ·) (comb g s) + Q s := by
  let A := (LinearEquiv.ofInjectiveEndo _ (comb_injective h.near)).toContinuousLinearEquiv
  have inv s : A.symm (comb g s) = s := A.symm_apply_apply s
  have pos l := mul_nonneg (sub_nonneg.2 (late l)) (h.poisson.1 l)
  have one : HasSum (coef w g) 1 := by simpa [h.teeth_zero] using h.poisson.2 0
  have total : Summable fun l => (b l - τ) * coef w g l := by
    have nn (s : Fin n → ℝ) l := mul_nonneg (pos l) (sub_nonneg.2 (cos_le_one (2 * π * s ⬝ᵥ int l)))
    refine (summable_of_sum_le (c := ∫ s in cube _, F s) (fun l => integral_nonneg (μ := volume.restrict (cube _)) (nn · l)) fun S => ?_).congr_cofinite ?_
    · rw [← integral_finsetSum _ fun _ _ => integrable_cube]
      exact integral_mono integrable_cube (integrable_cube cF) fun s => (sum_le_hasSum S (fun l _ => nn s l) (sum s)).trans (le s)
    filter_upwards [eventually_cofinite_ne 0] with l z
    have k : kern (int l) ^ 2 ≤ 0 := (kern_far (by linarith [one_le_int z])).trans (by rw [← dev_sub_int_eq _ l]; simp [dev])
    have := integral_cos_cube 0 (int l)
    simp only [add_zero] at this
    rw [integral_const_mul, integral_sub integrable_cube integrable_cube, this, integral_const_cube, (sq_nonpos_iff _).1 k]; ring
  have cQ := IsSeries.continuous (δ := 0) ⟨pos, total, int, by simp, sum⟩
  refine ⟨fun u => τ - teeth w g (τ - y ·) u + Q (A.symm u), by have := h.continuous_teeth (τ - y ·); fun_prop,
    ⟨h.pos, h.le, h.near, zero, fun z l => mul_nonneg (by linarith [early _ z, late l]) (h.poisson.1 l),
      fun r => (total.add (one.summable.mul_left (τ - r))).congr fun _ => by ring, fun r s => ?_⟩, by simp [inv]⟩
  obtain ⟨t, e⟩ := h.exists_teeth (comb g s)
  convert (sum s).add ((one.sub (h.poisson.2 s)).mul_left (τ - r)) using 1
  · ext; ring
  · rw [rest, ← teeth]; simp only [e, inv, Pi.one_apply]; ring

end Fine

end FormsAsCovers.Infinity.Deep
