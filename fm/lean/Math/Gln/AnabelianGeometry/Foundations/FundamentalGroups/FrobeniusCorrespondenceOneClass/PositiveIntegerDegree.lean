import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Statement

noncomputable section

namespace PadicSections
namespace G

theorem cHDegNat_holds : ConjugateOfPositiveDegree := by
  intro hLim P _ _ _ _ _ _ dg hker x x' d hd hx hx' hC1
  apply hLim P x x'
  intro N _ hN
  have := Subgroup.quotient_finite_of_isOpen N hN
  set o := orderOf (QuotientGroup.mk x : P ⧸ N) with ho
  have hopos : 0 < o := orderOf_pos _
  have hn : 0 < o * d := Nat.mul_pos hopos hd
  haveI : NeZero (o * d) := ⟨hn.ne'⟩
  have hN'o : IsOpen ((N ⊓ (dg (o * d)).ker : Subgroup P) : Set P) := hN.inter (hker _)
  obtain ⟨c, hc⟩ := hC1 (N ⊓ (dg (o * d)).ker) hN'o
  obtain ⟨c0, rfl⟩ := QuotientGroup.mk_surjective c
  have hmem : (QuotientGroup.mk x' : P ⧸ (N ⊓ (dg (o * d)).ker)) ∈
      Subgroup.zpowers ((QuotientGroup.mk c0 : P ⧸ (N ⊓ (dg (o * d)).ker)) * QuotientGroup.mk x *
        (QuotientGroup.mk c0)⁻¹) := by
    rw [hc]; exact Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hw : (c0 * x ^ k * c0⁻¹)⁻¹ * x' ∈ N ⊓ (dg (o * d)).ker := by
    rw [← QuotientGroup.eq, ← hk, ← conj_zpow]
    simp [QuotientGroup.mk_zpow]
  have hwN := (Subgroup.mem_inf.mp hw).1
  have hwK := (Subgroup.mem_inf.mp hw).2
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv, map_zpow,
    mul_comm (dg (o * d) c0), mul_assoc, mul_inv_cancel, mul_one] at hwK
  have hdeg := congrArg Multiplicative.toAdd hwK
  rw [toAdd_zpow, hx _ hn, hx' _ hn, zsmul_eq_mul] at hdeg
  have h0 : (((k - 1) * d : ℤ) : ZMod (o * d)) = 0 := by
    push_cast; rw [sub_mul, one_mul, hdeg, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hdiv : (o : ℤ) ∣ k - 1 := by
    push_cast at h0
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hd.ne') h0
  have hxk : (QuotientGroup.mk x : P ⧸ N) ^ k = QuotientGroup.mk x := by
    have h1 : (QuotientGroup.mk x : P ⧸ N) ^ (k - 1) = 1 := by
      rw [orderOf_dvd_iff_zpow_eq_one.symm]; exact hdiv
    calc (QuotientGroup.mk x : P ⧸ N) ^ k = (QuotientGroup.mk x) ^ (k - 1) * QuotientGroup.mk x := by
          rw [← zpow_add_one, sub_add_cancel]
      _ = _ := by rw [h1, one_mul]
  refine isConj_iff.mpr ⟨QuotientGroup.mk c0, ?_⟩
  have heq : (QuotientGroup.mk (c0 * x ^ k * c0⁻¹) : P ⧸ N) = QuotientGroup.mk x' :=
    QuotientGroup.eq.mpr hwN
  rw [← heq]
  simp [QuotientGroup.mk_zpow, hxk]

end G
end PadicSections

end
