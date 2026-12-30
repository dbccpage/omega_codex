import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.LowFiltrations.FiniteFiltrations

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Kt
variable {L : Type} [RkLat L] {G : ℝ → L → Prop} {H R m : ℝ} {Lq : Nat.Primes → Type} [∀ q, RkLat (Lq q)] {r : ∀ q, LengthPreservingMonotoneMap L (Lq q)}
theorem LowFiltrationHypotheses.up (g : LowFiltrationHypotheses G r m) {H' x} (l : H ≤ H') (h : IsLowFiltrationFor G H R x) : IsLowFiltrationFor G H' R x := ⟨h.1, h.2.1, fun c => g.mono l (h.2.2 c)⟩
theorem LowFiltrationHypotheses.sum (g : LowFiltrationHypotheses G r m) (hm : mass L = 1) (hq : ∀ q, mass (Lq q) = 1) {c C : ℕ} (hc : m ≤ c) (hC : 7 * (c + 8) + 2 ≤ C) (t : G 1 ⊤) (b : G 1 ⊥)
    {N : ℕ} {y : ℕ → Fil L} (R2 : 2 ≤ R) (NR : N ≤ R) (H1 : 1 ≤ H) (h : ∀ i < N, IsLowFiltrationFor G H R (y i)) : ∃ x, IsLowFiltrationFor G (R ^ (C * N) * H) (R ^ 7) x ∧
    x.mean = ∑ i ∈ Finset.range N, (y i).mean ∧ dist x (JetTheory.boxSum y N) ≤ R⁻¹ ∧ ∃ f : Nat.Primes → ℝ, HasTotalWeightAtMost (R ^ (C * N) * H) (fun q => f q ^ 2) ∧
      ∀ q, dist ((r q).fil x) (JetTheory.boxSum (fun i => (r q).fil (y i)) N) ≤ R⁻¹ + f q := by
  have R0 : 0 < R := by linarith
  have R1 : 1 ≤ R := by linarith
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ = (2 * R ^ 2)⁻¹ := ⟨_, by positivity, rfl⟩
  have δ1 : δ ≤ 1 := e ▸ inv_le_one_of_one_le₀ (by nlinarith)
  have R3 : 8 ≤ R ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two R2 3)
  have R4 : 16 ≤ R ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two R2 4)
  have R7 : 8 * R ^ 4 ≤ R ^ 7 := by rw [show R ^ 7 = R ^ 3 * R ^ 4 by ring]; gcongr
  have R5 : R * (R + 1) ≤ 3 / 2 * R ^ 2 := by nlinarith
  have R6 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ R1 (by norm_num)
  have R8 : R ≤ R ^ 7 := le_self_pow₀ R1 (by norm_num)
  have key : ∀ k ≤ N, ∃ x, IsLowFiltrationFor G (R ^ (C * k) * H) (R ^ 7) x ∧ x.Within (k * (R + 1)) ∧ dist x (JetTheory.boxSum y k) ≤ k * δ ∧ ∃ f : Nat.Primes → ℝ,
      HasTotalWeightAtMost (R ^ (C * k) * H) (fun q => f q ^ 2) ∧ ∀ q, dist ((r q).fil x) (JetTheory.boxSum (fun i => (r q).fil (y i)) k) ≤ k * δ + f q := fun k l => by
    induction k with
    | zero =>
      have w : (0 : Fil L).Within 0 := ⟨fun a k => if_pos (by linarith), fun a k => if_neg (by linarith)⟩
      refine ⟨0, ⟨(Set.encard_le_encard (t := {⊤, ⊥}) ?_).trans ((Set.encard_insert_le _ _).trans ?_), filtration_within_mono w (by positivity), fun a => ?_⟩,
        filtration_within_mono w (by simp), by simp [JetTheory.boxSum], 0, fun _ => by simp; linarith, fun q => ?_⟩
      · rintro _ ⟨a, rfl⟩; rw [Fil.zero_step]; split_ifs <;> simp
      · rw [Set.encard_singleton]
        exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 2 ≤ ⌊R ^ 7⌋₊)
      · rw [Fil.zero_step]; split_ifs
        exacts [g.mono (by simpa) t, g.mono (by simpa) b]
      · rw [show (r q).fil 0 = 0 from Fil.mapVal_const _ _ _ _]; simp [JetTheory.boxSum]
    | succ k ih =>
      obtain ⟨x, a₁, a₂, a₃, f, a₄, a₅⟩ := ih (by omega)
      have kR : (k + 1 : ℝ) ≤ R := le_trans (by exact_mod_cast l) NR
      have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
      generalize hM : R ^ (C * k) * H = M at *
      have HM : H ≤ M := hM ▸ le_mul_of_one_le_left (by linarith) (one_le_pow₀ R1)
      obtain ⟨b₁, b₂, -⟩ := g.box (c := c) (hc.trans (le_mul_of_one_le_right c.cast_nonneg (H1.trans HM))) (by linarith) (R2.trans R8) a₁
        ((g.up HM (h k l)).mono R8)
      have w := within_boxAdd a₂ (h k l).2.1
      have u : M ≤ (R ^ 7) ^ (c + 8) * M := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (R1.trans R8))
      have v : 4 * ((R ^ 7) ^ (c + 8) * M) ≤ R ^ (C * (k + 1)) * H := by
        rw [mul_add_one, add_comm (C * k), pow_add R C, mul_assoc, hM, ← mul_assoc, ← pow_mul]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ R1 hC)) (by linarith)
        rw [pow_add, mul_comm]; gcongr; nlinarith
      have ρ : k * (R + 1) + R ≤ 3 / 2 * R ^ 2 := by nlinarith
      refine ⟨(x ⊞₂ y k).round δ 0 δ0, ⟨cnt_round w δ0 (by positivity) ?_, filtration_within_mono (within_round₂ w δ0) (by linarith), fun a => g.mono (by linarith) (b₁.2.2 _)⟩,
        filtration_within_mono (within_round₂ w δ0) (by push_cast; linarith), ?_, fun q => f q + dist ((r q).fil (x ⊞₂ y k)) ((r q).fil x ⊞₂ (r q).fil (y k)), fun s => ?_, fun q => ?_⟩
      · rw [e, div_inv_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right ρ (sq_nonneg R)]
      · have d := Fil.dist_round (θ := 0) δ0 (x ⊞₂ y k)
        have d' := dist_box x (y k) (JetTheory.boxSum y k) (y k)
        rw [hm, Real.sqrt_one, dist_comm] at d
        rw [dist_self] at d'
        exact (dist_triangle _ _ _).trans ((add_le_add d d').trans (by push_cast; linarith))
      · refine (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (add_sq_le (a := f q)) (Real.log_natCast_nonneg _)).trans ?_
        rw [Finset.sum_congr rfl fun q _ => (mul_left_comm _ _ _).trans (congrArg _ (mul_add _ _ _)), ← Finset.mul_sum, Finset.sum_add_distrib]
        exact (mul_le_mul_of_nonneg_left (add_le_add (a₄ s) (b₂ s)) zero_le_two).trans (by linarith)
      · have d := Fil.dist_round (θ := 0) δ0 ((r q).fil (x ⊞₂ y k))
        have d' := dist_box ((r q).fil x) ((r q).fil (y k)) (JetTheory.boxSum (fun i => (r q).fil (y i)) k) ((r q).fil (y k))
        rw [hq, Real.sqrt_one, dist_comm] at d
        rw [dist_self] at d'
        exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d le_rfl) d').trans (by push_cast; linarith [a₅ q]))
  obtain ⟨x, a₁, a₂, a₃, f, a₄, a₅⟩ := key N le_rfl
  have me : ∀ k, (JetTheory.boxSum y k).mean = ∑ i ∈ Finset.range k, (y i).mean := fun k => by
    induction k with
    | zero => exact Fil.mean_zero
    | succ k ih => rw [JetTheory.boxSum, Fil.mean_box, ih, Finset.sum_range_succ]
  have Nδ : 2 * (N * δ) ≤ R⁻¹ := by
    rw [show R⁻¹ = 2 * (R * δ) by rw [e]; field_simp]; gcongr
  have i1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ R1
  have s := (mean_le hm).trans (dist_comm x _ ▸ a₃)
  refine ⟨x.addConst ((JetTheory.boxSum y N).mean - x.mean), a₁.add (filtration_within_mono (within_addConst₂ a₂ s) (by nlinarith)), by rw [Fil.mean_addConst, hm, me]; ring,
    (dist_triangle _ x _).trans ?_, f, a₄, fun q => (dist_triangle _ ((r q).fil x) _).trans ?_⟩
  · rw [Fil.dist_addConst_self hm]; linarith
  · rw [show (r q).fil (x.addConst _) = ((r q).fil x).addConst _ from rfl, Fil.dist_addConst_self (hq q)]; linarith [a₅ q]

end Kt
end JetModuleSystems.U
