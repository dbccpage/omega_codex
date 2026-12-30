import Gln.GaussianModel.AllRanks.TestFunctions.Defs
import Gln.GaussianModel.AllRanks.TestFunctions.WaveExpansion

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸 Test

theorem Test.exists_bump (ι : Type) [Fintype ι] {r : ℝ} (p : 0 < r) {N : ℕ} (n : N ≠ 0) : ∃ β : Test ι ℝ, β.level ∣ N ∧ β 0 = 1 ∧ 0 < ∫ x, β x ∧
    (∀ x, 0 ≤ β x ∧ β x ≤ 1 ∧ β (-x) = β x) ∧ ∀ x, β x ≠ 0 → ‖real x‖ < r ∧ finite x ∈ lattice ι N := by
  classical
  let b : ContDiffBump (0 : Euc ι) := ⟨r / 2, r, half_pos p, half_lt_self p⟩
  have q : (N : ℚ) ≠ 0 := mod_cast n
  have e (x : ι → 𝔸) : cell (b.hasCompactSupport.toSchwartzMap b.contDiff) 0 N x = if finite x ∈ lattice ι N then b (real x) else 0 := by
    rw [cell_apply _ _ q, sub_zero]; rfl
  refine ⟨cell (b.hasCompactSupport.toSchwartzMap b.contDiff) 0 N, level_cell_dvd _ (zero_mem _) dvd_rfl, ?_, ?_, fun x => ?_, fun x h => ?_⟩
  · simpa [e] using b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  · rw [integral_cell _ _ q]; exact mul_pos (by positivity) b.integral_pos
  · by_cases m : finite x ∈ lattice ι N <;> simp [e, m, b.nonneg, b.le_one, b.neg]
  · obtain ⟨m, h⟩ := ite_ne_right_iff.1 (e x ▸ h)
    exact ⟨mem_ball_zero_iff.1 (b.support_eq.le h), m⟩

theorem Test.exists_pair (ι : Type) [Fintype ι] [Nonempty ι] (a b : ℝ) :
    ∃ φ : Test ι ℝ, φ.level = 1 ∧ φ 0 = a ∧ ∫ x, φ x = b ∧ (∀ x, φ (-x) = φ x) ∧ ∀ x, φ x ≠ 0 → ‖real x‖ < 1 := by
  obtain ⟨β, l, z, p, e, s⟩ := exists_bump ι (r := 2⁻¹) (by simp) one_ne_zero
  let γ := dilate (idele (.mk0 2 two_ne_zero) 1) β
  have m : γ.level ∣ 1 := (level_dilate_dvd one_ne_zero (by simp) (by simp) β).trans (by rwa [one_mul])
  have i : mass γ = 2 ^ Fintype.card ι * mass β := (integral_idele_smul _ β).trans (by simp [inorm_idele])
  have o : (2 : ℝ) ^ Fintype.card ι - 1 ≠ 0 := sub_ne_zero.2 (one_lt_pow₀ one_lt_two Fintype.card_ne_zero).ne'
  refine ⟨a • β + ((b - a * mass β) / ((2 ^ Fintype.card ι - 1) * mass β)) • (γ - β),
    Nat.dvd_one.1 (level_add_dvd ((level_smul_dvd ..).trans l) ((level_smul_dvd ..).trans (level_sub_dvd m l))), by simp [γ, z], ?_,
    fun x => by simp [γ, (e _).2.2], fun x h => by_contra fun n => h ?_⟩
  · change 0 < mass β at p
    rw [← mass_apply, map_add, map_smul, map_smul, map_sub, i, smul_eq_mul, smul_eq_mul]; field_simp; ring
  · have a : β x = 0 := by_contra fun h => n (by linarith [(s x h).1])
    have b : γ x = 0 := by_contra fun h => n (by have := (s _ h).1; simpa [real_smul, norm_smul] using this)
    simp [a, b]

namespace Exponent

theorem exists_balance (n : ℕ) : ∃ P : Test (Fin n) ℝ →ₗ[ℝ] Exponent n, (∀ φ : Exponent n, P φ = φ) ∧ (∀ φ, (P φ).level ∣ φ.level) ∧
    ∀ k, ∃ C > 0, ∀ φ, (P φ).gauge k ≤ C * φ.gauge (k + (n + 1)) := by
  obtain ⟨α, β, a, b, h⟩ : ∃ α β : Test (Fin n) ℝ, α.level = 1 ∧ β.level = 1 ∧ ∀ φ : Test (Fin n) ℝ,
      (φ - φ 0 • α - mass φ • β) 0 = 0 ∧ mass (φ - φ 0 • α - mass φ • β) = 0 := by
    obtain _ | n := n
    · obtain ⟨α, l, z, -⟩ := exists_bump (Fin 0) one_pos one_ne_zero
      refine ⟨α, 0, Nat.dvd_one.1 l, level_zero, fun φ => ?_⟩
      rw [show φ - φ 0 • α = 0 from Test.ext fun x => by rw [Subsingleton.elim x 0, Test.sub_apply, Test.smul_apply, z]; simp]; simp
    · obtain ⟨α, a, p, q, -⟩ := exists_pair (Fin (n + 1)) 1 0
      obtain ⟨β, b, r, s, -⟩ := exists_pair (Fin (n + 1)) 0 1
      exact ⟨α, β, a, b, fun φ => ⟨by simp [p, r], by simp only [map_sub, map_smul]; simp [q, s]⟩⟩
  have l (φ : Test (Fin n) ℝ) : (φ - φ 0 • α - mass φ • β).level ∣ φ.level :=
    level_sub_dvd (level_sub_dvd dvd_rfl ((level_smul_dvd ..).trans (by simp [a]))) ((level_smul_dvd ..).trans (by simp [b]))
  refine ⟨⟨⟨fun φ => ⟨_, (h φ).1, (h φ).2⟩, fun φ ψ => ext ?_⟩, fun c φ => ext ?_⟩, fun φ => ext (by simp), l, fun k => ?_⟩
  · simp only [val_add, map_add, Test.add_apply]; module
  · simp only [val_smul, map_smul, Test.smul_apply, RingHom.id_apply]; module
  obtain ⟨C, p, c⟩ := Test.norm_integral_le (Fin n) ℝ
  rw [Fintype.card_fin] at c
  have := α.seminorm_nonneg k
  have := β.seminorm_nonneg k
  refine ⟨1 + (α.seminorm k + C * β.seminorm k), by positivity, fun φ => (gauge_le (l φ) (by simp) le_rfl).trans ?_⟩
  have e : (φ.level : ℝ) ^ k * φ.gauge (n + 1) ≤ φ.gauge (k + (n + 1)) := le_trans (by rw [pow_add, mul_assoc]; rfl) (φ.le_gauge le_rfl (Nat.le_add_left (n + 1) k))
  grw [seminorm_sub_le, seminorm_sub_le, seminorm_smul, seminorm_smul, mass_apply, c, φ.norm_le_gauge (n + 1)]
  linear_combination (α.seminorm k + C * β.seminorm k) * e + φ.le_gauge (k.le_add_right (n + 1)) (k.le_add_right (n + 1))

theorem nonempty_basis_zero : Nonempty (Basis 0) := by
  have z (φ : Exponent 0) (k : ℕ) : φ.gauge k = 0 := by
    rw [Exponent.gauge, show φ.val = 0 from Test.ext fun x => by rw [Subsingleton.elim x 0]; exact φ.apply_zero, Test.gauge_zero]
  exact ⟨0, 0, (2 ^ ·), fun _ => one_le_pow₀ one_le_two, by simpa using summable_geometric_two, fun k => ⟨0, 1, one_pos, by simp [z]⟩,
    fun a => ⟨0, 1, one_pos, by simp [z]⟩, by simp, by simp [z]⟩

theorem nonempty_basis_of {n : ℕ} (b : ℕ → Test (Fin n) ℝ) (c : ℕ → Test (Fin n) ℝ →ₗ[ℝ] ℝ) (w : ℕ → ℝ) (o : ∀ i, 1 ≤ w i) (s : Summable fun i => (w i)⁻¹)
    (g : ∀ k, ∃ C > 0, ∀ i, (b i).gauge k ≤ C * w i ^ k) (r : ∀ a : ℕ, ∃ k, ∃ C > 0, ∀ φ i, w i ^ a * ‖c i φ‖ ≤ C * φ.gauge k)
    (d : ∀ φ i, c i φ ≠ 0 → (b i).level ∣ φ.level) (t : ∀ φ, Sums (fun i => c i φ • b i) φ.level φ) : Nonempty (Basis n) := by
  obtain ⟨P, fix, lev, le⟩ := exists_balance n
  refine ⟨fun i => P (b i), fun i => c i ∘ₗ incl, w, o, s, fun k => ?_, fun a => (r a).imp fun k ⟨C, p, h⟩ => ⟨C, p, fun φ => h φ.val⟩,
    fun {φ i} h => (lev _).trans (d φ.val i h), fun φ k => ?_⟩ <;> obtain ⟨A, p, a⟩ := le k
  · obtain ⟨B, q, h⟩ := g (k + (n + 1))
    exact ⟨k + (n + 1), A * B, mul_pos p q, fun i => (a _).trans ((mul_le_mul_of_nonneg_left (h i) p.le).trans_eq (mul_assoc ..).symm)⟩
  · have := ((t φ.val).tendsto_gauge (k + (n + 1))).const_mul A
    rw [mul_zero] at this
    refine squeeze_zero (fun _ => Test.gauge_nonneg ..) (fun S => le_trans ?_ (a _)) this
    simp only [map_sub, map_sum, map_smul, fix, LinearMap.comp_apply, incl_apply, le_refl]

theorem nonempty_basis (n : ℕ) : Nonempty (Basis n) := by
  obtain rfl | _ := eq_zero_or_neZero n
  · exact nonempty_basis_zero
  obtain ⟨e⟩ : Nonempty (ℕ ≃ WaveIndex (Fin n)) := nonempty_equiv_of_countable
  refine nonempty_basis_of (fun i => modulatedWindow (e i)) (fun i => coeff (e i)) (fun i => (e i).weight) (fun i => (e i).one_le_weight) ?_
    (fun k => (gauge_wave_le_weight_pow (Fin n) k).imp fun C h => ⟨h.1, fun i => h.2 (e i)⟩) (fun a => (coeff_le (Fin n) ℝ a).imp fun k ⟨C, p, h⟩ => ⟨C, p, fun φ i => h φ (e i)⟩)
    (fun φ i h => (fits_of_coeff h).level_dvd) fun φ => φ.sums_real.equiv e
  simpa only [Function.comp_def] using e.summable_iff.2 (WaveIndex.summable_weight (Fin n))

instance : HasBasis := ⟨nonempty_basis⟩

end Exponent

end Grand
