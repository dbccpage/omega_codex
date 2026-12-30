import Gln.GaussianModel.AllRanks.Ball.DirichletEnergy

noncomputable section
namespace Grand.Ball
open Filter Topology Set intervalIntegral
open Space (A L)

variable {X : Type*} [Space X] {g h : C(X, ℝ)}

def cut (g : C(X, ℝ)) : C(ℝ, C(X, ℝ)) := ContinuousMap.curry ⟨fun p => max (g p.2 - p.1) 0, by fun_prop⟩

@[simp] theorem cut_apply (g : C(X, ℝ)) (t x) : cut g t x = max (g x - t) 0 := rfl
theorem cut_deg (d : g ∈ D X) (t) : Deg (cut g t) (2 * ‖Δ g‖) := by convert deg_cut d t using 1; ext; simp

theorem integral_max {F : ℝ → ℝ → ℝ} (c : Continuous F.uncurry) {y M : ℝ} (a : 0 ≤ y) (b : y ≤ M) :
    ∫ t in 0..M, F t (max y t) = (∫ t in 0..y, F t y) + ∫ t in y..M, F t t := by
  have : Continuous fun t => F t (max y t) := by fun_prop
  rw [← integral_add_adjacent_intervals (b := y) (this.intervalIntegrable ..) (this.intervalIntegrable ..)]
  congr 1 <;> refine integral_congr fun t m => ?_
  · simp [(uIcc_of_le a ▸ m).2]
  · simp [(uIcc_of_le b ▸ m).1]

theorem apply_pow (p : ∀ x, 0 ≤ g x) (Λ : Meas X) (k : ℕ) : Λ (g ^ (k + 2)) = (k + 1) * (k + 2) * ∫ t in 0..‖g‖, t ^ k * Λ (cut g t) := by
  have key (Λ : Meas X) : Λ (∫ t in 0..‖g‖, t ^ k • cut g t) = ∫ t in 0..‖g‖, t ^ k * Λ (cut g t) := by
    simpa using (Λ.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (((continuous_pow k).smul (cut g).2).intervalIntegrable 0 ‖g‖)).symm
  rw [← key, ← smul_eq_mul, ← map_smul]; congr 1; ext x
  refine Eq.trans ?_ (congrArg (_ * ·) (key (dirac x))).symm
  have := integral_max (F := fun t m => t ^ k * (m - t)) (by fun_prop) (p x) (le_of_abs_le (abs_le_norm g x))
  simp only [← max_sub_sub_right, sub_self] at this
  simp only [dirac_apply, cut_apply, this, mul_sub, ← pow_succ]
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)]
  simp; field_simp; ring

theorem exists_nonneg (d : g ∈ D X) : ∃ h ∈ D X, (∀ x, 0 ≤ h x) ∧ ∃ c : ℝ, g = h + c • 1 :=
  ⟨_, add_mem d (const_mem ‖g‖), fun x => by simp; linarith [(abs_le.1 (abs_le_norm g x)).1], -‖g‖, by simp⟩

theorem sq_add_const (h : C(X, ℝ)) (c : ℝ) : (h + c • 1) ^ 2 = h ^ 2 + (2 * c) • h + c ^ 2 • 1 := by ext; simp; ring

theorem sq_mem (d' : g ∈ D X) : g ^ 2 ∈ D X := by
  obtain ⟨g, d, p, c, rfl⟩ := exists_nonneg d'
  rw [sq_add_const]
  refine add_mem (add_mem (deg_of_bound (C := 4 * ‖Δ g‖ * ‖g‖) (by positivity) fun h m => ?_).1 (Submodule.smul_mem _ _ d)) (const_mem _)
  have := norm_integral_le_of_norm_le_const (a := 0) (b := ‖g‖) (f := fun t => L.Δ h (cut g t)) fun t _ => isPot (cut_deg d t).1 h m ▸ (cut_deg d t).bound h
  rw [apply_pow p _ 0]; simp at this ⊢; linarith

theorem mul_mem_D (a : g ∈ D X) (b : h ∈ D X) : g * h ∈ D X := by
  convert (D X).smul_mem 4⁻¹ (sub_mem (sq_mem (add_mem a b)) (sq_mem (sub_mem a b))) using 1; ext; simp; ring

theorem cubic (d' : g ∈ D X) : 3 * Δ (g ^ 2) (g ^ 2) = 4 * Δ g (g ^ 3) := by
  obtain ⟨g, d, p, c, rfl⟩ := exists_nonneg d'
  suffices 3 * Δ (g ^ 2) (g ^ 2) = 4 * Δ g (g ^ 3) by
    rw [sq_add_const, show (g + c • 1) ^ 3 = g ^ 3 + (3 * c) • g ^ 2 + (3 * c ^ 2) • g + c ^ 3 • 1 by ext; simp; ring]
    simp [Δ_apply_one d, Δ_apply_one (sq_mem d), Δ_symm (sq_mem d) d]; linarith
  have con : Continuous fun t => Δ g (cut g t) := by fun_prop
  have le {s t} (l : s ≤ t) : Δ (cut g s) (cut g t) = Δ g (cut g t) := by
    simpa [sub_eq_zero] using Δ_local (f := cut g t) (sub_mem (cut_deg d s).1 d) (-s) fun x => by simp; grind
  have key (s t) : Δ (cut g s) (cut g t) = Δ g (cut g (max s t)) := by
    rcases le_total s t with l | l
    · rw [le l, max_eq_right l]
    · rw [Δ_symm (cut_deg d s).1 (cut_deg d t).1, le l, max_eq_left l]
  have := integral_eq_sub_of_hasDerivAt (a := 0) (b := ‖g‖) (f := fun t => t * (2 * ∫ s in t..‖g‖, Δ g (cut g s)))
    (f' := fun t => Δ (g ^ 2) (cut g t) - 4 * (t * Δ g (cut g t))) (fun t m => by
      rw [uIcc_of_le (norm_nonneg g)] at m
      refine ((hasDerivAt_id' t).mul ((integral_hasDerivAt_left (con.intervalIntegrable ..) (con.stronglyMeasurableAtFilter ..) con.continuousAt).const_mul 2)).congr_deriv ?_
      rw [Δ_symm (sq_mem d) (cut_deg d t).1, apply_pow p _ 0]
      simp [key, integral_max (F := fun _ m => Δ g (cut g m)) (by fun_prop) m.1 m.2]; ring) (Continuous.intervalIntegrable (by fun_prop) ..)
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)] at this
  rw [apply_pow p _ 0, apply_pow p _ 1]; simp at this ⊢; linarith

end Grand.Ball
