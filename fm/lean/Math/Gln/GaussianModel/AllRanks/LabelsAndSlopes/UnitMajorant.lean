import Gln.GaussianModel.AllRanks.LabelsAndSlopes.DualLattices
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Majorant

namespace Grand.Label
open MeasureTheory Matrix Set Tube Entry 𝔸 Chain
open scoped SchwartzMap
variable {n : ℕ} {N : Window} {f : 𝓢(Euc (Fin n), ℝ)} {ξ : Fin n → 𝔸}

theorem mirror_shrink_inv {k : ℚ} (h : k ≠ 0) (φ : Test (Fin n) ℝ) (ξ) : Test.mirror (shrink k⁻¹ φ) ξ = Test.mirror φ (k • ξ) := by
  simp only [shrink, dite_eq_right (inv_ne_zero h), Test.mirror_dilate, map_inv, Test.dilate_apply, Test.smul_apply]
  rw [inorm_of_rat (.mk0 _ (inv_ne_zero h)) rfl, inv_one, one_pow, one_smul, inv_inv, ← algebraMap_smul 𝔸 k]
  simp

theorem smul_mem_lattice {k : ℚ} (h : k ≠ 0) {y : Fin n → 𝔸f} : k • y ∈ lattice (Fin n) k ↔ y ∈ lattice (Fin n) 1 := by
  simp [mem_lattice, mem_multiples_iff h, h]

open Classical in
theorem cell_one_apply (f : 𝓢(Euc (Fin n), ℝ)) (x) : Test.cell f 0 1 x = if finite x ∈ lattice (Fin n) 1 then f (real x) else 0 := by
  rw [Test.cell_apply _ _ one_ne_zero, sub_zero]

theorem mirror_mirror_cell (even : ∀ u, f (-u) = f u) : Test.mirror (Test.mirror (Test.cell f 0 1)) = Test.cell f 0 1 := by
  ext x
  rw [Test.mirror_mirror, cell_one_apply, cell_one_apply, map_neg, map_neg, neg_mem_iff, even, add_self_div_two]

open Classical in
theorem mirror_cell_one (even : ∀ u, f (-u) = f u) (ξ) :
    Test.mirror (Test.cell f 0 1) ξ = if finite ξ ∈ lattice (Fin n) 1 then cosine f ((-2 * Real.pi) • innerSL ℝ (real ξ)) else 0 := by
  simpa [bump_zero] using mirror_cell (M := 1) even ξ

theorem exists_le_mirror (φ : Test (Fin n) ℝ) : ∃ F : Test (Fin n) ℝ, (∀ x, 0 ≤ F x) ∧ (∀ ξ, |φ ξ| ≤ Test.mirror F ξ) ∧
    ∀ ξ, real ξ = 0 → finite ξ ∈ lattice (Fin n) 1 → Test.mirror F ξ = Test.mirror F 0 := by
  have q : (φ.level : ℚ) ≠ 0 := by simp
  obtain ⟨M, pos, even, definite, le⟩ := exists_majorant real _ fun k => ⟨_, (shrink (φ.level : ℚ)⁻¹ φ).le_seminorm k⟩
  refine ⟨shrink (φ.level : ℚ)⁻¹ (Test.mirror (Test.cell M 0 1)), fun x => ?_, fun ξ => ?_, fun ξ a b => ?_⟩
  · rw [shrink_apply (inv_ne_zero q), mirror_cell_one even]; split_ifs; exacts [definite _, le_rfl]
  · rw [mirror_shrink_inv q, mirror_mirror_cell even, cell_one_apply]
    split_ifs with m
    · simpa [shrink_apply] using le ((φ.level : ℚ) • ξ)
    refine abs_nonpos_iff.2 (not_not.1 fun z => m ?_)
    rw [← smul_mem_lattice (inv_ne_zero q), map_smul, inv_smul_smul₀ q]; exact φ.hasLevel.support z
  · simp only [mirror_shrink_inv q, mirror_mirror_cell even]
    simp only [cell_one_apply, Nat.cast_smul_eq_nsmul, map_nsmul, a, nsmul_mem b, smul_zero, map_zero, zero_mem]

theorem exists_bound (U : Chart n N) (φ : Exponent n) : ∃ (F B : Test (Fin n) ℝ) (a R : ℝ) (d : ℕ), d ≠ 0 ∧ N.Fits B ∧ (∀ x, B x ≠ 0 → ‖real x‖ ≤ R) ∧
    ∀ c, U.IsSharp c → ¬c.leg ∣ d → |c.val φ| ≤ c.G F + a * U.enter c + c.before N.mod (U.enter c) B := by
  obtain ⟨ρ, hρ, short⟩ := exists_dual_radius U
  obtain ⟨f, eG, f0, supp, per⟩ : ∃ f : Test (Fin n) ℝ, (∀ c : Chain n, c.val φ = c.G f) ∧ f 0 = 0 ∧ (∀ x, f x ≠ 0 → finite x ∈ lattice (Fin n) 1) ∧
      ∀ ξ, real ξ = 0 → finite ξ ∈ lattice (Fin n) 1 → Test.mirror f ξ = 0 := by
    have q : (φ.level : ℚ) ≠ 0 := by simp
    refine ⟨shrink (φ.level : ℚ)⁻¹ φ.val, fun c => by simp [c.G_shrink (inv_ne_zero q)], by simp [shrink_apply], fun x z => ?_, fun ξ a b => ?_⟩
    · rw [shrink_apply (inv_ne_zero q)] at z
      exact (smul_mem_lattice (inv_ne_zero q)).1 (φ.val.hasLevel.support z)
    rw [mirror_shrink_inv q, (Test.hasLevel_iff.2 ⟨φ.val.level_ne_zero, φ.val.level_mirror_dvd⟩).periodic (y := 0) (by simp [a])
      (by simpa using (smul_mem_lattice q).2 b)]
    simp
  obtain ⟨ψ, lψ, eψ⟩ : ∃ ψ : Test (Fin n) ℝ, Test.HasLevel ψ 1 ∧ Test.mirror ψ = Test.cell (Entry.round _ ρ) 0 1 :=
    ⟨_, Test.hasLevel_iff.2 ⟨one_ne_zero, (Test.level_mirror_dvd _).trans (by simp)⟩, mirror_mirror_cell (isBump_round hρ).even⟩
  obtain ⟨F, big, wide, const⟩ : ∃ F : Test (Fin n) ℝ, (∀ x, |f x| + ‖real x‖ * |ψ x| ≤ F x) ∧ (∀ ξ, |Test.mirror f ξ| ≤ Test.mirror F ξ) ∧
      ∀ ξ, real ξ = 0 → finite ξ ∈ lattice (Fin n) 1 → Test.mirror F ξ = Test.mirror F 0 := by
    obtain ⟨F, pos, wide, const⟩ := exists_le_mirror (Test.mirror f)
    obtain ⟨M, -, even, definite, le⟩ := exists_majorant real (fun x => ‖f x‖ + (1 + ‖real x‖) * ‖ψ x‖)
      fun k => ⟨_, fun x => le_of_eq_of_le (by ring) (add_le_add (f.le_seminorm k x) (ψ.le_seminorm (k + 1) x))⟩
    refine ⟨F + Test.cell M 0 1, fun x => le_add_of_nonneg_of_le (pos x) ?_, fun ξ => ?_, fun ξ a b => ?_⟩
    · rw [cell_one_apply]; split_ifs with m
      · exact le_trans (by simp only [Real.norm_eq_abs]; gcongr; simp) (le x)
      · simp [not_imp_comm.1 (supp x) m, not_imp_comm.1 (lψ.support (x := x)) (by simpa using m)]
    · rw [map_add, Test.add_apply, mirror_cell_one even]
      exact le_add_of_le_of_nonneg (wide ξ) (by split_ifs; exacts [definite _, le_rfl])
    · simp only [map_add, Test.add_apply, mirror_cell_one even, const ξ a b, a, b, map_zero, zero_mem]
  generalize em : Test.mirror F 0 = m at const
  have hm : 0 ≤ m := em ▸ (abs_nonneg _).trans (wide 0)
  obtain ⟨B, lB, sB, leB⟩ : ∃ B : Test (Fin n) ℝ, B.level ∣ 1 ∧ (∀ x, B x ≠ 0 → ‖real x‖ ≤ m + 2) ∧ ∀ x, (m - ‖real x‖) * |ψ x| ≤ B x := by
    let b : ContDiffBump (0 : Euc (Fin n)) := ⟨m + 1, m + 2, by linarith, by linarith⟩
    have s := ψ.seminorm_nonneg 0
    refine ⟨Test.cell ((m * ψ.seminorm 0) • b.hasCompactSupport.toSchwartzMap b.contDiff) 0 1, by simp, fun x => ?_, fun x => ?_⟩ <;>
      rw [cell_one_apply] <;> split_ifs with h
    · exact fun z => (mem_ball_zero_iff.1 (b.support_eq.le (right_ne_zero_of_mul z))).le
    · simp
    · change _ ≤ _ * b _
      obtain l | l := le_total m ‖real x‖
      · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) (abs_nonneg _)).trans (mul_nonneg (by positivity) b.nonneg)
      rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (l.trans (lt_add_one m).le)), mul_one]
      exact mul_le_mul (by simp) (ψ.norm_le_seminorm 0 x) (abs_nonneg _) hm
    · simp [not_imp_comm.1 (lψ.support (x := x)) (by simpa using h)]
  let Φ (s : ℝ) := F - m • ψ + s • f
  have key (c) (h : U.IsSharp c) (s : ℝ) (hs : |s| = 1) (a : ¬c.leg ∣ (Φ s + B).level) (b : ¬c.leg ∣ N.mod) :
      (F - m • ψ + B) 0 * U.enter c ≤ c.G (F - m • ψ) + s * c.G f + c.before N.mod (U.enter c) B := by
    have abs (r : ℝ) : -|r| ≤ s * r := by simpa [hs] using neg_abs_le (s * r)
    have e (ξ) : Test.mirror (Φ s) ξ = Test.mirror F ξ - m * Test.cell (Entry.round _ ρ) 0 1 ξ + s * Test.mirror f ξ := by
      simp only [Φ, map_add, map_sub, map_smul, eψ]; rfl
    have zero (ξ) (a : real ξ = 0) (b : finite ξ ∈ lattice (Fin n) 1) : Test.mirror (Φ s) ξ = 0 := by
      simp [e, const ξ a b, per ξ a b, cell_one_apply, a, b, (isBump_round hρ).zero]
    have early := le_before_of_leg h.z_eq (enter_mem h) a b dvd_rfl fun x => by
      change 0 ≤ F x - m * ψ x + s * f x + B x
      linarith [big x, leB x, abs (f x), mul_le_mul_of_nonneg_left (le_abs_self (ψ x)) hm]
    have late := before_le_G (φ := Φ s) (M := N.mod) (τ := U.enter c) h.z_eq (by simpa using zero 0) fun t l ξ ann => by
      by_cases z : Test.cell (Entry.round _ ρ) 0 1 ξ = 0
      · rw [e, z]; linarith [wide ξ, abs (Test.mirror f ξ)]
      obtain ⟨a, b⟩ := lt_of_cell_ne hρ one_ne_zero z
      refine (zero ξ (short c h _ (fun v hv => isDual_of_psi ?_ ann v (c.atoms_mono N l.le ((atoms_enter h).ge hv))) b) a).ge
      have q : (N.mod : ℚ) ≠ 0 := NeZero.ne _
      rw [← inv_smul_smul₀ q (finite ξ), smul_mem_lattice (inv_ne_zero q), Nat.cast_smul_eq_nsmul]; exact nsmul_mem a _
    rw [before_add (enter_mem h), show (Φ s + B) 0 = (F - m • ψ + B) 0 by simp [Φ, f0]] at early
    rw [show c.G (Φ s) = c.G (F - m • ψ) + s * c.G f by simp [Φ]] at late
    linarith
  refine ⟨F - m • ψ, B, -(F - m • ψ + B) 0, _, (Φ 1 + B).level * (Φ (-1) + B).level * N.mod, by simp [NeZero.ne],
    Window.fits_of_level (lB.trans (one_dvd _)) (lB.trans (one_dvd _)), sB, fun c h l => ?_⟩
  simp only [c.leg_prime.dvd_mul, not_or] at l
  rw [eG, abs_le]
  constructor <;> linarith [key c h 1 abs_one l.1.1 l.2, key c h (-1) (by simp) l.1.2 l.2]

end Grand.Label
