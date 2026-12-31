import Gln.GaussianModel.FormsAsCovers.Boundary.HodgeClass.CompositionRank

noncomputable section
namespace FormsAsCovers.Boundary.Hodge
open CategoryTheory Limits Real RamanujanBound FormsAsCovers.Bound.Layers MeasureTheory
variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  [IsTriangulated D'] {σ : Stability D} {τ : Stability D'} {A B C X : D} {a b θ : ℝ} {f : A ⟶ B} {g : B ⟶ C}

theorem rank_le_mono (t : IsTri f g) (u : X ⟶ A) : rankAt σ a u ≤ rankAt σ a (u ≫ f) + σ.rk (a - π / 2) C := by
  obtain ⟨e, t⟩ := t.inv
  have := (rankAt_ghost σ a t u (𝟙 _)).trans (add_le_add_right ((rankAt_left ..).trans (by simpa using rankAt_comp_le σ a (𝟙 _) e)) _)
  rw [Category.comp_id, σ.rk_shift] at this
  convert this using 3; push_cast; ring

theorem rank_le_epi (t : IsTri f g) (v : C ⟶ X) : rankAt σ a v ≤ rankAt σ a (g ≫ v) + σ.rk (a + 3 * π / 2) A := by
  obtain ⟨e, t⟩ := t.rot
  have x := rankAt_ghost σ a t (𝟙 _) v
  have y := rankAt_comp_le σ a e (𝟙 _)
  rw [σ.rk_shift, show a + π / 2 + (1 : ℤ) * π = a + 3 * π / 2 by push_cast; ring] at y
  simp only [Category.id_comp, Category.comp_id] at x y; linarith

theorem mass_le_rk (h : σ.Between (θ - π / 3) (θ + π / 3) X) : σ.mass X / 2 ≤ σ.rk θ X := by
  refine le_of_eq_of_le (by simp [div_eq_mul_inv]) (integral_mono_ae (integrable_const (2⁻¹ : ℝ)) (σ.integrable (by fun_prop) _) ((σ.ae_of_between h).mono fun t m => ?_))
  have l : |t - θ| ≤ π / 3 := abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩
  simpa [Stability.arch_of_le (l.trans (by linarith [pi_pos]))] using cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) l

theorem rk_le_edge (h : σ.Between (a - 1 / 40) (a + 1 / 40) X) (e : |a - θ| = π / 2) : σ.rk θ X ≤ σ.mass X / 40 := by
  refine (integral_mono_ae (σ.integrable (by fun_prop) _) (integrable_const (40⁻¹ : ℝ)) ((σ.ae_of_between h).mono fun t m => ?_)).trans_eq (by simp [div_eq_mul_inv])
  have l : |a - t| ≤ 1 / 40 := abs_le.2 ⟨by linarith [m.2], by linarith [m.1]⟩
  exact (sin_pi_div_two_sub _).ge.trans ((sin_le (sub_nonneg.2 (min_le_right ..))).trans
    (sub_le_comm.1 (le_min (by linarith [abs_sub_le a t θ]) (by simp))))

variable {U : D ⥤ D'} [U.CommShift ℤ] [U.IsTriangulated] (turn : σ.Turns τ.toSlicing U.obj (1 / 80))
include turn

theorem exists_small_image (t : IsTri f g) (x : σ.Between θ (θ + π / 4) A) (y : σ.above (θ - π / 8) B) :
    ∃ I φ, IsExt A I (σ.lo φ C) ∧ τ.mass (U.obj I) ≤ 6 * rankAt τ (θ - 3 * π / 8) (U.map f) := by
  have := two_le_pi
  obtain ⟨I, p, i, rfl, bi, t₁, q, s₁⟩ := σ.exists_image (θ := θ - 3 * π / 8 - 1 / 80) t x.2.mono y.mono
  obtain ⟨J, p', j, rfl, -, t₂, q', s₂⟩ := σ.exists_image (θ := θ - 3 * π / 8 + 1 / 80) t₁ bi.2.mono y.mono
  have bi := s₁.isExt.below₂ x.2 (σ.below_lo ..).mono
  have bj := s₂.isExt.below₂ bi (σ.below_lo ..).mono
  have mi := mass_le_rk (σ := τ) (θ := θ - 3 * π / 8 + π / 2) ⟨(turn.above (t₁.isExt.above₁ y (σ.above_hi ..))).mono, (turn.below bi).mono⟩
  have mj := mass_le_rk (σ := τ) (θ := θ - 3 * π / 8 + π / 2) ⟨(turn.above (t₂.isExt.above₁ y (σ.above_hi ..))).mono, (turn.below bj).mono⟩
  have edge {φ} := rk_le_edge (σ := τ) (a := θ - 3 * π / 8) (θ := φ) (X := U.obj (σ.lo (θ - 3 * π / 8 + 1 / 80) (σ.hi (θ - 3 * π / 8 - 1 / 80) C)))
    ⟨(turn.above ((σ.above_hi ..).lo _)).mono, (turn.below (σ.below_lo ..)).mono⟩
  have e₁ := edge (φ := θ - 3 * π / 8 - π / 2) (by simp; linarith)
  have e₂ := edge (φ := θ - 3 * π / 8 + π / 2) (by simp; linarith)
  have ghost {A B C : D} {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (a) : τ.rk (a + π / 2) (U.obj B) ≤ τ.rk (a + π / 2) (U.obj C) + rankAt τ a (U.map f) := by
    have x := rankAt_ghost τ a (t.map U) (𝟙 _) (𝟙 _)
    have y := rankAt_comp_le τ a (U.map g) (𝟙 _)
    simp only [Category.id_comp, Category.comp_id, rankAt_id] at x y; linarith
  have r₁ := ghost s₁ (θ - 3 * π / 8)
  rw [τ.rk_of_below (turn.below (σ.below_lo ..))] at r₁
  have r₂ := rank_le_mono (σ := τ) (a := θ - 3 * π / 8) (s₂.map U) (U.map p)
  have r₃ := rank_le_mono (σ := τ) (a := θ - 3 * π / 8) (t₂.map U) (U.map p ≫ U.map p')
  rw [τ.rk_of_above (turn.above (σ.above_hi ..)), Category.assoc] at r₃
  refine ⟨I, _, s₁.isExt, ?_⟩
  simp only [U.map_comp]
  linarith [τ.rk_le₂ (s₂.isExt.map U) (θ - 3 * π / 8 + π / 2), τ.isNorm.le₃ (s₂.isExt.map U), τ.mass_nonneg (U.obj I), τ.mass_nonneg (U.obj J)]

variable {T : D ⥤ D} [T.CommShift ℤ] [T.IsTriangulated] (low : σ.Lowers σ.toSlicing T.obj (π / 8)) {y : ∀ X, X ⟶ T.obj X}
  (comm : ∀ {A B} (f : A ⟶ B), f ≫ y B = y A ≫ T.map f)
include low comm

theorem rank_slice (X) : rankAt τ (θ - 3 * π / 8) (U.map (y (σ.slice θ (θ + π / 4) X))) ≤ rankAt τ (θ - 3 * π / 8) (U.map (y X)) := by
  have := two_le_pi
  obtain ⟨⟨_, p, t⟩, lo, -⟩ := σ.cuts_lo (show θ ≤ θ + π / 4 by linarith) X
  grw [rank_le_epi (t.map U), τ.rk_of_below (turn.below lo), ← U.map_comp, comm, U.map_comp, rankAt_left,
    rank_le_mono (((σ.isTri (θ + π / 4) X).map T).map U), τ.rk_of_above (turn.above (low (σ.above_hi ..))), ← U.map_comp, ← comm, U.map_comp, rankAt_right]
  simp

theorem abs_le_ranks (mass : ∀ X, σ.mass X ≤ τ.mass (U.obj X)) {t : D → ℝ} (add : TriAdditive t) {N Δ : ℝ} (p : 0 ≤ N) (q : 0 ≤ Δ)
    (le : ∀ X, |t X| ≤ N * σ.mass X) (small : ∀ X, ∃ (C : D) (g : _ ⟶ C), IsTri (y X) g ∧ ∀ φ, |t (σ.lo φ C)| ≤ Δ * σ.mass (σ.lo φ C)) (X) :
    ∃ s : Finset ℤ, |t X| ≤ Δ * σ.mass X + 6 * (N + Δ) * ∑ k ∈ s, rankAt τ (k * (π / 4) - 3 * π / 8) (U.map (y X)) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (σ.exists_above X) (σ.exists_below X)
  have pos : 0 < π / 4 := by positivity
  obtain ⟨i, li⟩ := exists_int_lt (a / (π / 4))
  have (j) (l : i ≤ j) : |t (σ.lo (j * (π / 4)) X)| ≤ Δ * σ.mass (σ.lo (j * (π / 4)) X) +
      6 * (N + Δ) * ∑ k ∈ .Ico i j, rankAt τ (k * (π / 4) - 3 * π / 8) (U.map (y X)) := by
    induction j, l using Int.leInduction with
    | base =>
      have z := σ.mass_zero ((IsZero.iff_id_eq_zero _).2 ((σ.below_lo (i * (π / 4)) X).perp ((ha.lo _).mono ((lt_div_iff₀ pos).1 li).le) le_rfl _))
      simpa [z] using le (σ.lo (i * (π / 4)) X)
    | succ j l ih =>
      rw [← Finset.insert_Ico_right_eq_Ico_add_one l, Finset.sum_insert (by simp), Int.cast_add, Int.cast_one, add_one_mul]
      have cut := σ.cuts_lo (le_add_of_nonneg_right (a := j * (π / 4)) pos.le) X
      obtain ⟨C, g, tri, small⟩ := small (σ.slice (j * (π / 4)) (j * (π / 4) + π / 4) X)
      obtain ⟨I, φ, e, m⟩ := exists_small_image turn tri (σ.between_slice ..) (low (σ.between_slice ..).1)
      replace m := (mass I).trans (m.trans (mul_le_mul_of_nonneg_left (rank_slice turn low comm X) (by simp)))
      grw [add cut.1, σ.mass_cuts cut, eq_sub_of_add_eq (add e).symm, abs_add_le, abs_sub, ih, le I, small, σ.isNorm.le₃ e]
      nlinarith
  obtain ⟨j, lj⟩ := exists_int_gt (max (i : ℝ) (b / (π / 4)))
  rw [max_lt_iff, div_lt_iff₀ pos] at lj
  have e := (hb.mono lj.2.le).loIso
  exact ⟨_, by simpa only [add.iso e, σ.mass_iso e] using this j (mod_cast lj.1.le)⟩

end FormsAsCovers.Boundary.Hodge
