import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.TrivialClasses
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem abel_for_disc_divisors_of (hN : N1) (hL3 : L3) (hX : AbelFactorisation) : AbelForDiscDivisors := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U
  obtain ⟨c, hc⟩ := hX l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  refine ⟨c, fun N jj yy nn h hy hv hd => ?_⟩
  obtain ⟨x, hxA, y, hyB, t, ht1, hxt, heq⟩ := hc N jj yy nn h hy hv hd
  set Cc := U.C.toCe with hCc
  have hL := hL3 _ _ _ _ _ U.C
  set p : Fin N → U.K := fun s => U.C.pt (jj s) (yy s) with hp
  have hp1 : ∀ s, U1 (p s) := fun s => principalUnit_pt U.C (jj s) (hy s)
  set up := ∏ s, p s ^ (l ^ c * (nn s).toNat) with hup
  set um := ∏ s, p s ^ (l ^ c * (-nn s).toNat) with hum
  have hup1 : U1 up := principalUnit_prod₄ Cc _ _ fun s => principalUnit_pow₃ Cc (hp1 s) _
  have hum1 : U1 um := principalUnit_prod₄ Cc _ _ fun s => principalUnit_pow₃ Cc (hp1 s) _
  have ht0 : t ≠ 0 := by intro h0; rw [h0, norm_zero] at ht1; exact zero_ne_one ht1
  have hct : U.C.c t * U.C.c t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
  have hnc : ‖U.C.c t⁻¹‖ ≤ 1 := by
    refine (U.C.nr _ 1 zero_le_one).2 fun j i => ?_
    rw [U.C.cs]; split_ifs
    · rw [norm_inv, ht1, inv_one]
    · rw [norm_zero]; exact zero_le_one
  set x' := x * U.C.c t⁻¹ with hx'
  set y' := U.C.c t * y with hy'
  have hx'A : x' ∈ Cc.A := Cc.A.mul_mem hxA (hL.2.1 t⁻¹ 0).1
  have hy'B : y' ∈ Cc.B := Cc.B.mul_mem (hL.2.1 t 0).2.1 hyB
  have hx'1 : U1 x' := by
    have e : x' - 1 = (x - U.C.c t) * U.C.c t⁻¹ := by
      rw [hx', sub_mul, hct]
    unfold U1; rw [e]
    calc ‖(x - U.C.c t) * U.C.c t⁻¹‖ ≤ ‖x - U.C.c t‖ * ‖U.C.c t⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖x - U.C.c t‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hxt
  have heq' : up = x' * um * y' := by
    show up = x' * um * y'
    rw [heq, hx', hy']
    calc x * y * um = x * (U.C.c t * U.C.c t⁻¹) * y * um := by rw [hct, mul_one]
      _ = _ := by ring
  have hw1 : U1 (x' * um) := principalUnit_mul₆ Cc hx'1 hum1
  obtain ⟨v, hvn, hwv, -⟩ := (hN U.K Cc).1 _ hw1
  have hv1 : U1 v := lt_of_le_of_lt hvn hw1
  have hyv : y' = v * up := by
    rw [heq', ← mul_assoc, mul_comm v, hwv, one_mul]
  have hy'1 : U1 y' := by rw [hyv]; exact principalUnit_mul₆ Cc hv1 hup1
  have hu : ∀ w : U.K, U1 w → IsUnit w := fun w hw => isUnit_of_principalUnit₄ hN Cc hw
  have hcl : Cc.cl up = Cc.cl um := by
    rw [heq', ((hN U.K Cc).2.1 _ _ (hu _ hw1) (hu _ hy'1)).1, ((hN U.K Cc).2.1 _ _ (hu _ hx'1) (hu _ hum1)).1,
      cl_eq_zero_of_mem_A hN Cc hx'A hx'1, cl_eq_zero_of_mem_B hN Cc hy'B hy'1, zero_add, add_zero]
  have hclp : ∀ g : Fin N → ℤ, Cc.cl (∏ s, p s ^ (l ^ c * (g s).toNat)) = ∑ s, (l ^ c * (g s).toNat) • Cc.cl (p s) := by
    intro g
    rw [cl_prod_eq_sum hN Cc _ _ (fun s => (hu _ (hp1 s)).pow _)]
    exact Finset.sum_congr rfl fun s _ => cl_pow_eq_nsmul hN Cc (hu _ (hp1 s)) _
  have key := hcl
  rw [hup, hum, hclp, hclp] at key
  show l ^ c • ∑ s, nn s • Cc.cl (p s) = 0
  rw [Finset.smul_sum]
  have e2 : ∀ s, l ^ c • (nn s • Cc.cl (p s)) = (l ^ c * (nn s).toNat) • Cc.cl (p s) - (l ^ c * (-nn s).toNat) • Cc.cl (p s) := by
    intro s
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (nn s)]
    rw [sub_smul, natCast_zsmul, natCast_zsmul, smul_sub, mul_smul, mul_smul]
  rw [Finset.sum_congr rfl fun s _ => e2 s, Finset.sum_sub_distrib, key, sub_self]
end PadicSections.G.LocalCurveModels
