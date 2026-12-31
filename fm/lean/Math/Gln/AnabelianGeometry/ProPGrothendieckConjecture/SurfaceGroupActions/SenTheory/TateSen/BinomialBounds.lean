import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
private theorem dn_bin {R : Type} [CommRing R] (z : R) (r : ℕ) : ∃ q, (1 + z) ^ r = 1 + r * z + z ^ 2 * q := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih => obtain ⟨q, h⟩ := ih; exact ⟨q + r + z * q, by rw [pow_succ, h]; push_cast; ring⟩
theorem dn_pow {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) {b : ℤ_[p]} (hb : (p : ℤ_[p]) ^ k ∣ b - 1) (m : ℕ) : ∃ j : ℕ, (p : ℤ_[p]) ^ (k + m) ∣ b - (1 + p ^ k) ^ j := by
  induction m with
  | zero => exact ⟨0, by simpa using hb⟩
  | succ m ih =>
    obtain ⟨j, a, ha⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℤ_[p]) (u := p ^ (k + 1)) (v := p) hp.out (dvd_pow_self _ (by omega)) (by
      rw [← pow_succ', ← pow_succ, ← pow_mul]; exact pow_dvd_pow _ (by nlinarith [hp.out.two_le])) 1 m
    obtain ⟨a', ha'⟩ : (p : ℤ_[p]) ∣ a - a.zmodRepr := by
      have := a.sub_zmodRepr_mem
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    generalize a.zmodRepr = r at ha'
    obtain ⟨q, hq⟩ := dn_bin ((p : ℤ_[p]) ^ m * p ^ (k + 1) * (1 + p * y)) r
    obtain ⟨q', hq'⟩ := dn_bin ((p : ℤ_[p]) ^ (k + 1)) j
    rw [mul_one] at hy
    refine ⟨j + p ^ m * r, a' - r * y - (j * p ^ k + p ^ (2 * k + 1) * q') * r * (1 + p * y) - (1 + p ^ (k + 1)) ^ j * p ^ (k + m) * (1 + p * y) ^ 2 * q, ?_⟩
    rw [pow_add _ j, pow_mul, hy, hq, sub_eq_iff_eq_add.1 ha, sub_eq_iff_eq_add.1 ha', hq']
    ring
private theorem dn_small {p : ℕ} [hp : Fact p.Prime] {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ∀ (k : ℕ) (x : ℤ_[p]), (p : ℤ_[p]) ^ (k + m) ∣ x → ‖x‖ ≤ ε := by
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  exact ⟨m, fun k x hx => ((PadicInt.norm_le_pow_iff_mem_span_pow x m).2 (Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (by omega)).trans hx))).trans hm.le⟩
theorem dn_holds₂ : GeneratorPowersDense := by
  intro p hp G E _ _ _ X κ χ k e H 𝒩 h
  have hn := h.normal
  obtain ⟨t, t1, t2⟩ := (h.rng (p ^ k) 1).2 ⟨dvd_rfl, by simp⟩
  refine ⟨hn, ⟨t, t1, Units.ext t2⟩, (h.rng 0 (1 + e)).2 ⟨dvd_zero _, by simp⟩, fun t g s t1 t2 g1 g2 N hN ε hε => ?_⟩
  obtain ⟨η, η0, hη⟩ := h.opn N hN
  obtain ⟨m, hm⟩ := dn_small (p := p) (lt_min hε η0)
  obtain ⟨⟨a, ha⟩, hb⟩ := (h.rng _ _).1 ⟨s, rfl, rfl⟩
  have k1 : κ 1 = 0 := ((h.ker 1).1 (one_mem _)).1
  obtain ⟨i, i0, hi⟩ : ∃ i : ℕ, (κ s = 0 → i = 0) ∧ ‖κ s - i * p ^ k‖ ≤ min ε η := by
    by_cases z : κ s = 0
    · exact ⟨0, fun _ => rfl, by simp [z, hε.le, η0.le]⟩
    refine ⟨a.appr m, fun w => absurd w z, hm k _ ?_⟩
    rw [ha, mul_comm _ ((p : ℤ_[p]) ^ k), ← mul_sub, pow_add]
    exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m a))
  obtain ⟨j, j0, hj⟩ : ∃ j : ℕ, (χ s = 1 → j = 0) ∧ ‖(χ s : ℤ_[p]) - (1 + e) ^ j‖ ≤ min ε η := by
    by_cases z : χ s = 1
    · exact ⟨0, fun _ => rfl, by simp [z, hε.le, η0.le]⟩
    rcases h.big with r | ⟨r, r'⟩
    · exact absurd (Units.ext (by simpa [r, sub_eq_zero] using hb)) z
    · obtain ⟨j, hj⟩ := dn_pow (by omega) (r' ▸ hb) m
      exact ⟨j, fun w => absurd w z, hm k _ (r' ▸ hj)⟩
  have kt : ∀ i : ℕ, κ (t ^ i) = i * p ^ k := fun i => by
    induction i with
    | zero => simp [k1]
    | succ i ih => rw [pow_succ, h.cocycleCondition₅, ih, t1, map_pow, t2]; simp [add_mul]
  have kg : ∀ i : ℕ, κ (g ^ i) = 0 := fun i => by
    induction i with
    | zero => simp [k1]
    | succ i ih => rw [pow_succ, h.cocycleCondition₅, ih, g1]; simp
  set x := t ^ i * g ^ j with hx
  have kx : κ x = i * p ^ k := by rw [hx, h.cocycleCondition₅, kt, kg]; simp
  have cx : (χ x : ℤ_[p]) = (1 + e) ^ j := by rw [hx, map_mul, map_pow, map_pow, t2]; simp [g2]
  have e1 := h.cocycleCondition₅ x (x⁻¹ * s)
  rw [mul_inv_cancel_left] at e1
  have e2 : (χ s : ℤ_[p]) = χ x * χ (x⁻¹ * s) := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have := hη (x⁻¹ * s) (by
      rw [← kx, e1, add_sub_cancel_left, norm_mul, PadicInt.norm_units, one_mul] at hi; exact hi.trans (min_le_right _ _)) (by
      rw [← cx, e2, ← mul_sub_one, norm_mul, PadicInt.norm_units, one_mul] at hj; exact hj.trans (min_le_right _ _))
  rw [sup_comm, ← SetLike.mem_coe, Subgroup.normal_mul] at this
  obtain ⟨b, hb, n, hn, e3⟩ := this
  exact ⟨i, j, b, hb, n, hn, by rw [mul_assoc, show b * n = x⁻¹ * s from e3, mul_inv_cancel_left], j0, i0, hi.trans (min_le_left _ _), hj.trans (min_le_left _ _)⟩
end ProPGrothendieck.SenTheoryCharts
