import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardCokernelBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.UnitGroupAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZeroDivisorConstant
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_eq_mul_pow_of_isDivOf {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
    (hF : IsFunField k F) {n : ℕ} (hn : n ≠ 0) {a b : Fˣ} {A : HDiv k F}
    (ha : IsDivOf k F (a : F) A) (hb : IsDivOf k F (b : F) A) :
    ∃ w : Fˣ, a = b * w ^ n := by
  have h0 : IsDivOf k F ((a : F) * (b : F)⁻¹) (A + -A) := CutNOPushA_mul ha (CutNOPushA_inv hb)
  rw [add_neg_cancel] at h0
  obtain ⟨c, hc⟩ := PadicSections.O.exists_eq_algebraMap_of_isDivOf_zero₃ PadicSections.V.CBaseT_base k F hF _ h0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact mul_ne_zero a.ne_zero (inv_ne_zero b.ne_zero) hc
  obtain ⟨c0, hc0'⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
  have hw : algebraMap k F c0 ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap k F).injective]
    rintro rfl
    rw [zero_pow hn] at hc0'
    exact hc0 hc0'.symm
  refine ⟨Units.mk0 _ hw, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hc0', ← hc]
  field_simp [b.ne_zero]

theorem exists_pow_mem_of_isDivOf_pow_nsmul {k F : Type} [Field k] [Field F] [Algebra k F] (hk : IsAlgClosed k)
    (hF : IsFunField k F) {q : ℕ} (s : ConstantPreservingAut₃ k F)
    (hq : ∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d)
    (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q)
    (ho : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) (S' : Set (HPlace k F)) :
    ∃ E : ℕ, ∀ c : ℕ, ∀ (h : Fˣ) (D1 : HDiv k F), IsDivOf k F (h : F) ((l ^ c) • D1) →
      h ^ (l ^ E) ∈ twistImageSupPowers s q S' (l ^ c) := by
  have : IsAlgClosed k := hk
  have hd : PlaceDegreeAutInvariant.{0} := placeDegreeAutInvariant_holds
  obtain ⟨E, hE⟩ := exists_pow_smul_eq_smul_sub_push_of_torsion hk hF hd s hq hs ho hl hlk
  refine ⟨E, fun c h D1 hD => ?_⟩
  set n := l ^ c with harderNarasimhan_def
  have hn : n ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hdp := PadicSections.K.deg_principal_eq_zero k F hF
  have hdeg0 : HDiv.deg (n • D1) = 0 := hdp _ ⟨h, h.ne_zero, hD⟩
  have hdeg : D1 ∈ DegreeZeroDivisors k F := by
    change degHom k F D1 = 0
    have : degHom k F (n • D1) = 0 := hdeg0
    rw [map_nsmul, smul_eq_zero] at this
    exact this.resolve_left hn
  let D1' : DegreeZeroDivisors k F := ⟨D1, hdeg⟩
  have hnx : n • (QuotientAddGroup.mk D1' : PicardZero k F) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨h, h.ne_zero, hD⟩
  obtain ⟨y, hy, hxy⟩ := hE c _ hnx
  obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨g0, hg0, hg0D⟩ := hy
  have e1 : PicardZero.push hd s (QuotientAddGroup.mk Y : PicardZero k F) =
      QuotientAddGroup.mk (DegreeZeroDivisors.push hd s Y) := rfl
  rw [e1] at hxy
  have hP : (QuotientAddGroup.mk (l ^ E • D1' - (q • Y - DegreeZeroDivisors.push hd s Y)) : PicardZero k F) = 0 := by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.mk_nsmul, hxy, sub_self]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hP
  obtain ⟨u0, hu0, huD⟩ := hP
  have eY : ((n • Y : DegreeZeroDivisors k F) : HDiv k F) = n • (Y : HDiv k F) := rfl
  have eP : ((l ^ E • D1' - (q • Y - DegreeZeroDivisors.push hd s Y) : DegreeZeroDivisors k F) : HDiv k F) =
      l ^ E • D1 - (q • (Y : HDiv k F) - HDiv.push s (Y : HDiv k F)) := rfl
  rw [eY] at hg0D
  rw [eP] at huD
  let g : Fˣ := Units.mk0 g0 hg0
  let u : Fˣ := Units.mk0 u0 hu0
  have hgU : g ∈ unitsDivisibleOff S' n := ⟨n • (Y : HDiv k F), hg0D, fun V _ => by
    rw [Finsupp.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _⟩
  have hT : IsDivOf k F ((powMulInvAutUnits s q g * u ^ n : Fˣ) : F)
      (q • (n • (Y : HDiv k F)) + -(HDiv.push s (n • (Y : HDiv k F))) +
        n • (l ^ E • D1 - (q • (Y : HDiv k F) - HDiv.push s (Y : HDiv k F)))) := by
    rw [powMulInvAutUnits_apply, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      autUnitsMap_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact CutNOPushA_mul (CutNOPushA_mul (CutNOPushA_pow hg0D q)
      (CutNOPushA_inv (CutNOPushA_push s hg0D))) (CutNOPushA_pow huD n)
  have hH : IsDivOf k F ((h ^ (l ^ E) : Fˣ) : F) (l ^ E • (n • D1)) := by
    rw [Units.val_pow_eq_pow_val]; exact CutNOPushA_pow hD _
  have eq : l ^ E • (n • D1) = q • (n • (Y : HDiv k F)) + -(HDiv.push s (n • (Y : HDiv k F))) +
        n • (l ^ E • D1 - (q • (Y : HDiv k F) - HDiv.push s (Y : HDiv k F))) := by
    rw [map_nsmul, smul_sub, smul_sub, smul_comm n q, smul_comm n (l ^ E)]
    abel
  rw [eq] at hH
  obtain ⟨w, hw⟩ := exists_eq_mul_pow_of_isDivOf hF hn hH hT
  rw [hw, mul_assoc, ← mul_pow]
  exact (twistImageSupPowers s q S' n).mul_mem (twistImageSupPowers_T s q S' n hgU) (twistImageSupPowers_pow s q S' n _)

end G
end PadicSections

end
