import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Subgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.LatticeQuotientFinite

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

theorem norm_prime_pow_eq_inv_pow (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ‖((p : ℚ_[p]) ^ N)‖ = ((p : ℝ)⁻¹) ^ N := by
  rw [norm_pow, Padic.norm_p]

theorem finiteTorsionClassesMod_holds : finiteTorsionClassesMod := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hN ν
  classical
  obtain ⟨n0, hn0⟩ := hN.T_sub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.isOpen_small₂ S) 0
    ((expLattice_stable_subgroup p Cp G S).1)
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hp)
  set N := n0 + ν with hNdef
  refine ⟨Finset.univ.image (fun k : Fin S.h → Fin (p ^ (N + M)) =>
    fun i => ((p : ℚ_[p]) ^ N)⁻¹ * (((k i : ℕ) : ℚ_[p]))), ?_⟩
  intro a ha
  have hlat := hn0 ha
  have hai : ∀ i, ‖(p : ℚ_[p]) ^ N * a i‖ ≤ 1 := by
    intro i
    have h1 : ‖((p : ℚ_[p]) ^ ν • a) i‖ ≤ (p : ℝ) ^ n0 := hlat i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_prime_pow_eq_inv_pow] at h1
    rw [norm_mul, norm_prime_pow_eq_inv_pow, hNdef, pow_add]
    have hpn : 0 < ((p : ℝ)⁻¹) ^ ν := pow_pos (inv_pos.mpr hp0) ν
    have h2 : ‖a i‖ ≤ (p : ℝ) ^ n0 / ((p : ℝ)⁻¹) ^ ν := by
      rw [le_div_iff₀ hpn, mul_comm]; exact h1
    have h3 : ((p : ℝ)⁻¹) ^ n0 * (p : ℝ) ^ n0 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hp0), one_pow]
    calc ((p : ℝ)⁻¹) ^ n0 * ((p : ℝ)⁻¹) ^ ν * ‖a i‖
        ≤ ((p : ℝ)⁻¹) ^ n0 * ((p : ℝ)⁻¹) ^ ν * ((p : ℝ) ^ n0 / ((p : ℝ)⁻¹) ^ ν) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((p : ℝ)⁻¹) ^ n0 * (p : ℝ) ^ n0 := by field_simp
      _ = 1 := h3
  let z : Fin S.h → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ N * a i, hai i⟩
  let k : Fin S.h → Fin (p ^ (N + M)) := fun i => ⟨(z i).appr (N + M), PadicInt.appr_lt _ _⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
  intro i
  have hz : ((z i : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ N * a i := rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec (N + M) (z i))
  have hpN : ((p : ℚ_[p]) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hdiff : (a - fun i => ((p : ℚ_[p]) ^ N)⁻¹ * (((k i : ℕ) : ℚ_[p]))) i =
      ((p : ℚ_[p]) ^ N)⁻¹ * (((z i - ((z i).appr (N + M) : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) := by
    rw [Pi.sub_apply, PadicInt.coe_sub, hz, mul_sub, ← mul_assoc, inv_mul_cancel₀ hpN, one_mul]
    simp [k]
  rw [hdiff, ← hc, norm_mul, norm_inv, norm_prime_pow_eq_inv_pow, PadicInt.coe_mul, norm_mul,
    ← PadicInt.norm_def, ← PadicInt.norm_def, norm_pow, PadicInt.norm_p, pow_add ((p : ℝ)⁻¹) N M]
  have hcn : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
  have hpos : 0 < ((p : ℝ)⁻¹) ^ N := pow_pos (inv_pos.mpr hp0) N
  calc (((p : ℝ)⁻¹) ^ N)⁻¹ * (‖c‖ * (((p : ℝ)⁻¹) ^ N * ((p : ℝ)⁻¹) ^ M))
      = ‖c‖ * ((p : ℝ)⁻¹) ^ M := by field_simp
    _ ≤ 1 * ((p : ℝ)⁻¹) ^ M := mul_le_mul_of_nonneg_right hcn (by positivity)
    _ = ((p : ℝ)⁻¹) ^ M := one_mul _
    _ < δ := hM

end AbsoluteGrothendieck.UniformSenBounds.Core
