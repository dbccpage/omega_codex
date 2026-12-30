import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.FieldTheory.Finite.Basic

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_sub_mul_pow_eq_of_norm_untilt_lt_one (u a : TiltIntegers p) (hu : ‖untiltHom p u‖ < 1) :
    ∃ b : TiltIntegers p, b - u * b ^ p = a := by
  let S : Set (TiltField p) := Metric.closedBall 0 1
  have hS : IsClosed S := Metric.isClosed_closedBall
  have : CompleteSpace S := hS.completeSpace_coe
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hmap : ∀ y : S, tiltIntegersInclusion p a + tiltIntegersInclusion p u * (y : TiltField p) ^ p ∈ S := by
    intro y
    have hy : ‖(y : TiltField p)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
    show _ ∈ Metric.closedBall (0 : TiltField p) 1
    rw [mem_closedBall_zero_iff]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [tiltField_norm_eq_norm_untiltHom]; exact untiltHom_le a
    · rw [norm_mul, norm_pow, tiltField_norm_eq_norm_untiltHom]
      exact mul_le_one₀ hu.le (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hy)
  let f : S → S := fun y => ⟨_, hmap y⟩
  have hf : ContractingWith ‖untiltHom p u‖₊ f := by
    refine ⟨by rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact hu,
      LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    have hy : ‖(y : TiltField p)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
    have hz : ‖(z : TiltField p)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    have hz' : ‖-(z : TiltField p)‖ ≤ 1 := by rw [norm_neg]; exact hz
    have hyz : ‖(y : TiltField p) - z‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max (y : TiltField p) (-(z : TiltField p))).trans
        (max_le hy hz')
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have e : (tiltIntegersInclusion p a + tiltIntegersInclusion p u * (y : TiltField p) ^ p) -
        (tiltIntegersInclusion p a + tiltIntegersInclusion p u * (z : TiltField p) ^ p) =
        tiltIntegersInclusion p u * ((y : TiltField p) - z) ^ p := by
      rw [sub_pow_char]; ring
    show ‖(tiltIntegersInclusion p a + tiltIntegersInclusion p u * (y : TiltField p) ^ p) -
        (tiltIntegersInclusion p a + tiltIntegersInclusion p u * (z : TiltField p) ^ p)‖ ≤ _
    rw [e, norm_mul, norm_pow, tiltField_norm_eq_norm_untiltHom, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hyz hp.out.ne_zero)
      (norm_nonneg _)
  have hfix := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt (f := f) hf)
  set y : S := ContractingWith.fixedPoint f hf
  have hy0 : ‖(y : TiltField p)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
  have hy : ‖tiltFieldSharp p (y : TiltField p)‖ ≤ 1 := hy0
  obtain ⟨b, hb⟩ := exists_tiltIntegers_of_norm_tiltFieldSharp_le_one hy
  refine ⟨b, tiltIntegersInclusion_inj ?_⟩
  have h2 : tiltIntegersInclusion p a + tiltIntegersInclusion p u * (y : TiltField p) ^ p = y := hfix
  rw [map_sub, map_mul, map_pow, ← hb]
  linear_combination -h2

theorem exists_eq_natCast_mul_of_pow_eq_pow_mul (α x : TiltIntegers p) (h : x ^ p = α ^ (p - 1) * x) :
    ∃ m : ℕ, x = (m : TiltIntegers p) * α := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have hp2 := hp.out.two_le
  by_cases hα : α = 0
  · refine ⟨0, ?_⟩
    rw [hα, zero_pow (by omega : p - 1 ≠ 0), zero_mul, pow_eq_zero_iff hp.out.ne_zero] at h
    rw [h, Nat.cast_zero, zero_mul]
  have hι : tiltIntegersInclusion p α ≠ 0 := tiltIntegersInclusion_ne_zero hα
  have hαp : tiltIntegersInclusion p α ^ p = tiltIntegersInclusion p α ^ (p - 1) * tiltIntegersInclusion p α := by
    rw [← pow_succ, hp1]
  set t : TiltField p := tiltIntegersInclusion p x / tiltIntegersInclusion p α with ht
  have h2 := congrArg (tiltIntegersInclusion p) h
  rw [map_pow, map_mul, map_pow] at h2
  have htp : t ^ p = t := by
    rw [ht, div_pow, div_eq_div_iff (pow_ne_zero _ hι) hι, h2, hαp]; ring
  have hm : t ∈ (⊥ : Subfield (TiltField p)) :=
    (Subfield.mem_bot_iff_pow_eq_self (TiltField p) p).mpr htp
  rw [← ZMod.fieldRange_castHom_eq_bot p, RingHom.mem_fieldRange] at hm
  obtain ⟨z, hz⟩ := hm
  have htm : t = ((z.val : ℕ) : TiltField p) := by
    rw [← hz, ← map_natCast (ZMod.castHom (m := p) dvd_rfl (TiltField p)), ZMod.natCast_zmod_val]
  refine ⟨z.val, tiltIntegersInclusion_inj ?_⟩
  rw [map_mul, map_natCast, ← htm, ht, div_mul_cancel₀ _ hι]

theorem exists_untilt_pow_pred_eq (y : ℂ_[p]) (hy : ‖y‖ ≤ 1) :
    ∃ α : TiltIntegers p, untiltHom p α ^ (p - 1) = y := by
  have hp2 := hp.out.two_le
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (by omega : 0 < p - 1)
  have hz1 : ‖z‖ ≤ 1 := by
    have : ‖z‖ ^ (p - 1) ≤ 1 := by rw [← norm_pow, hz]; exact hy
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
  obtain ⟨α, hα⟩ := exists_untiltHom_eq_of_norm_le_one z hz1
  exact ⟨α, by rw [hα, hz]⟩

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
