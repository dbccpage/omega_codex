import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Subobjects.SumIntersectionRanks
import Gln.GaussianModel.Ramanujan.Stability.Rigidity

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing MeasureTheory

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ τ : Stability D} {X : D} {u v : ℝ}

theorem sum_rk_le (σ : Stability D) (θ X) (J : Finset ℤ) : ∑ j ∈ J, σ.rk (θ + j * π) X ≤ σ.mass X := by
  simp only [Stability.rk]
  rw [← integral_finsetSum _ fun _ _ => σ.integrable (by fun_prop) X]
  refine (integral_mono (σ.integrable (by fun_prop) X) (integrable_const 1) fun t => ?_).trans (by simp)
  obtain ⟨n, ⟨a, b⟩, -⟩ := existsUnique_zsmul_near_of_pos pi_pos (t - θ + π / 2)
  simp at a b
  refine (Finset.sum_le_sum (g := fun j => if j = n then (1 : ℝ) else 0) fun j _ => ?_).trans (by rw [Finset.sum_ite_eq']; split <;> simp)
  split; exact Stability.arch_le_one _
  obtain l | l : (j + 1 : ℝ) ≤ n ∨ (n + 1 : ℝ) ≤ j := by norm_cast; omega
  exacts [(Stability.arch_of_ge (le_abs.2 (.inl (by nlinarith [pi_pos])))).le, (Stability.arch_of_ge (le_abs.2 (.inr (by nlinarith [pi_pos])))).le]

theorem mass_le_of_grid (w : σ.Between u v X) {M : ℝ} (h : ∀ θ, |θ| = π / 4 → ∀ J : Finset ℤ, (∀ j ∈ J, u - π / 4 ≤ θ + j * π ∧ θ + j * π ≤ v + π / 4) →
    ∑ j ∈ J, σ.rk (θ + j * π) X ≤ M) : σ.mass X ≤ 4 * M := by
  obtain ⟨J, mem⟩ : ∃ J : ℝ → Finset ℤ, ∀ θ j, j ∈ J θ ↔ u - π / 4 ≤ θ + j * π ∧ θ + j * π ≤ v + π / 4 :=
    ⟨fun θ => .Icc ⌈(u - π / 4 - θ) / π⌉ ⌊(v + π / 4 - θ) / π⌋, fun θ j => by
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ pi_pos, le_div_iff₀ pi_pos, sub_le_iff_le_add' (b := θ), le_sub_iff_add_le']⟩
  have le (θ e) : ∫ t, ∑ j ∈ J θ, Stability.arch (t - (θ + j * π)) ∂σ.meas X ≤ M :=
    (integral_finsetSum _ fun _ _ => σ.integrable (by fun_prop) X).trans_le (h θ e _ fun j => (mem θ j).1)
  have := σ.mass_mul_le_integral (c := 1 / 2) (f := fun t => ∑ j ∈ J (-(π / 4)), Stability.arch (t - (-(π / 4) + j * π)) +
    ∑ j ∈ J (π / 4), Stability.arch (t - (π / 4 + j * π))) (σ.integrable (by fun_prop) X) <| (σ.ae_of_between w).mono fun t ⟨_, _⟩ => by
      have big (θ) (n : ℤ) (a : -(π / 4) ≤ t - (θ + n * π)) (b : t - (θ + n * π) ≤ π / 4) : 1 / 2 ≤ ∑ j ∈ J θ, Stability.arch (t - (θ + j * π)) := by
        refine le_trans ?_ (Finset.single_le_sum (by simp) ((mem θ n).2 ⟨by angles, by angles⟩))
        rw [← cos_pi_div_three]
        exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by angles) (min_le_of_left_le (abs_le.2 ⟨by angles, by angles⟩))
      obtain ⟨n, ⟨a, b⟩, -⟩ := existsUnique_zsmul_near_of_pos pi_pos (t + π / 2)
      simp at a b
      obtain l | l := le_total t (n * π)
      exacts [le_add_of_le_of_nonneg (big _ n (by angles) (by angles)) (Finset.sum_nonneg (by simp)),
        le_add_of_nonneg_of_le (Finset.sum_nonneg (by simp)) (big _ n (by angles) (by angles))]
  rw [integral_add (σ.integrable (by fun_prop) X) (σ.integrable (by fun_prop) X)] at this
  linarith [le (π / 4) (abs_of_pos (by angles)), le (-(π / 4)) ((abs_neg _).trans (abs_of_pos (by angles)))]

def Alike (σ τ : Stability D) : Prop :=
  ∀ θ, |θ| = π / 4 → ∀ X (J : Finset ℤ), ∑ j ∈ J, |σ.rk (θ + j * π) X - τ.rk (θ + j * π) X| ≤ (σ.mass X + τ.mass X) / 100

namespace Alike

variable (h : Alike σ τ)

include h

theorem symm : Alike τ σ := fun θ e X J => by simpa only [abs_sub_comm, add_comm (σ.mass X)] using h θ e X J

theorem le (θ) (e : |θ| = π / 4) (X) (J : Finset ℤ) : ∑ j ∈ J, σ.rk (θ + j * π) X ≤ (σ.mass X + τ.mass X) / 100 + ∑ j ∈ J, τ.rk (θ + j * π) X := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]; exact (Finset.sum_le_sum fun _ _ => le_abs_self _).trans (h θ e X J)

theorem mass (X) : σ.mass X ≤ 5 * τ.mass X := by
  obtain ⟨R, -, w⟩ := σ.exists_between X
  linarith [mass_le_of_grid w fun θ e J _ => (h.le θ e X J).trans (add_le_add le_rfl (sum_rk_le τ θ X J)), τ.mass_nonneg X]

theorem lo (a : τ.above u X) : σ.mass (σ.lo (u - 3 * π / 4) X) ≤ τ.mass X / 2 := by
  obtain ⟨R, w⟩ := σ.exists_above X
  have := mass_le_of_grid (w.between_lo (u - 3 * π / 4)) fun θ e J m => (Finset.sum_le_sum fun _ _ => σ.rk_lo_le ..).trans ((h.le θ e X J).trans
    (add_le_add le_rfl (Finset.sum_eq_zero fun j k => τ.rk_of_above a (by linarith [(m j k).2])).le))
  linarith [h.mass X, τ.mass_nonneg X]

theorem hi (b : τ.below (u - 3 * π / 4) X) : σ.mass (σ.hi u X) ≤ τ.mass X := by
  obtain ⟨R, w⟩ := σ.exists_below X
  have := mass_le_of_grid (w.between_hi u) fun θ e J m => (Finset.sum_le_sum fun _ _ => σ.rk_hi_le ..).trans ((h.le θ e X J).trans
    (add_le_add le_rfl (Finset.sum_eq_zero fun j k => τ.rk_of_below b (by linarith [(m j k).1])).le))
  linarith [h.mass X, τ.mass_nonneg X]

theorem raises : σ.Raises τ.toSlicing id π := fun t X b => by
  have key (θ) (n : ℕ) {Q} (a : τ.above (t + π) Q) (f : X ⟶ Q) : (τ.rankFn θ).r f ≤ (1 / 2) ^ n * τ.mass Q := by
    induction n generalizing Q with
    | zero => exact (RankFn.le_tgt ..).trans (by simpa using τ.rk_le_mass θ Q)
    | succ n ih =>
      refine ((RankFn.le_of_left _ (a.desc (σ.loι _ Q)) (by simp)).trans
        (ih (τ.above_hi ..) ((b.mono (θ := t + π - 3 * π / 4)).lift f ≫ τ.hiπ _ _))).trans ?_
      grw [h.symm.hi (σ.below_lo ..), h.lo a, pow_succ]; linarith
  have zero (θ) : τ.rk θ (τ.hi (t + π) X) = 0 := (le_total (θ + π / 2) (t + π)).elim (τ.rk_of_above (τ.above_hi ..) ·) fun l => by
    rw [← dim_rankFn, ← rank_of_below' (τ.isTri _ X) (τ.below_lo ..) l]
    exact le_antisymm (by simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) one_half_lt_one).mul_const _) (key θ · (τ.above_hi _ X) (τ.hiπ _ X)))
      (by simp)
  exact τ.mass_hi_eq_zero.1 (by simpa [zero] using τ.integral_rk (τ.hi (t + π) X))

theorem eq (z : σ.Z = τ.Z) : σ = τ := Stability.eq_of_turns ⟨h.raises, raises_id_iff.1 h.symm.raises⟩ z

end Alike

end FormsAsCovers.Hall.Angles.Ordinary
