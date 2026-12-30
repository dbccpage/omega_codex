import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.GroupOfPairs

noncomputable section

namespace PadicSections
namespace G
namespace ThetaGroupSections

open B V K UnramifiedGaloisCover DivisorAutomorphismAction DivisorThetaGroup

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

def unitNthRoot [IsAlgClosed k] (a : kˣ) (n : ℕ) : kˣ :=
  if hn : n = 0 then 1 else
    Units.mk0 (Classical.choose (IsAlgClosed.exists_pow_nat_eq (a : k) (Nat.pos_of_ne_zero hn)))
      (by
        intro h0
        have h := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (a : k) (Nat.pos_of_ne_zero hn))
        rw [h0, zero_pow hn] at h
        exact a.ne_zero h.symm)

theorem unitNthRoot_pow [IsAlgClosed k] (a : kˣ) {n : ℕ} (hn : n ≠ 0) : unitNthRoot a n ^ n = a := by
  apply Units.ext
  rw [unitNthRoot, dif_neg hn, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (a : k) (Nat.pos_of_ne_zero hn))

@[instance_reducible]
def divNat [IsAlgClosed k] : DivisibleBy (Additive kˣ) ℕ where
  div x n := Additive.ofMul (unitNthRoot x.toMul n)
  div_zero x := by simp [unitNthRoot]
  div_cancel {n} x hn := by
    rw [← ofMul_pow, unitNthRoot_pow _ hn]
    rfl

theorem sec_cyclic [IsAlgClosed k] (hF : IsFunField k F') (hfin : FiniteDimensional F F')
    {M : HDiv k F'} {h : (F' ≃ₐ[F] F') → F'} (hh : IsFam M h) (τ₀ : F' ≃ₐ[F] F')
    (hgen : ∀ σ, σ ∈ Subgroup.zpowers τ₀) :
    ∃ s : (F' ≃ₐ[F] F') → DivisorPairGroup k F M, (∀ σ, piE F M (s σ) = σ) ∧
      ∀ σ τ, s (σ * τ) = s σ * s τ := by
  classical
  have := hfin
  set n := orderOf τ₀ with hn
  have hn0 : n ≠ 0 := (orderOf_pos τ₀).ne'
  set x := lift F hh τ₀
  have hxn : piE F M (x ^ n) = 1 := by
    rw [map_pow, piE_lift, hn, pow_orderOf_eq_one]
  obtain ⟨a, ha⟩ := exists_eq_iota_of_piE_eq_one hF M _ hxn
  set b := unitNthRoot a⁻¹ n
  set y := x * iota F M b
  have hy1 : y ^ n = 1 := by
    have hc : Commute x (iota F M b) := (iota_comm M b x).symm
    rw [hc.mul_pow, ha, ← map_pow, unitNthRoot_pow _ hn0, ← map_mul, mul_inv_cancel, map_one]
  have hyp : piE F M y = τ₀ := by
    rw [map_mul, piE_lift, piE_iota_eq_one, mul_one]
  have key : ∀ i j : ℤ, τ₀ ^ i = τ₀ ^ j → y ^ i = y ^ j := by
    intro i j hij
    have h1 : τ₀ ^ (i - j) = 1 := by rw [zpow_sub, hij, mul_inv_cancel]
    obtain ⟨m, hm⟩ := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h2 : y ^ (i - j) = 1 := by
      rw [← hn] at hm
      rw [hm, zpow_mul, zpow_natCast, hy1, one_zpow]
    rw [zpow_sub, mul_inv_eq_one] at h2
    exact h2
  let ii : (F' ≃ₐ[F] F') → ℤ := fun σ => Classical.choose (Subgroup.mem_zpowers_iff.1 (hgen σ))
  have hii : ∀ σ, τ₀ ^ ii σ = σ := fun σ => Classical.choose_spec (Subgroup.mem_zpowers_iff.1 (hgen σ))
  refine ⟨fun σ => y ^ ii σ, fun σ => ?_, fun σ τ => ?_⟩
  · rw [map_zpow, hyp, hii]
  · show y ^ ii (σ * τ) = y ^ ii σ * y ^ ii τ
    rw [← zpow_add]
    apply key
    rw [zpow_add, hii, hii, hii]


theorem divisorPairGroup_mul_comm [IsAlgClosed k] (hF : IsFunField k F') {M : HDiv k F'}
    {h : (F' ≃ₐ[F] F') → F'} (hh : IsFam M h) (hcomm : ∀ σ τ : F' ≃ₐ[F] F', σ * τ = τ * σ)
    (hom : ∀ σ τ, omega h σ τ = 1) (x y : DivisorPairGroup k F M) : x * y = y * x := by
  obtain ⟨a, -, ha⟩ := left_const hF hh x
  obtain ⟨b, -, hb⟩ := left_const hF hh y
  apply Subtype.ext
  apply SemidirectProduct.ext
  · apply Units.ext
    show (x.1.left : F') * ((phi F F' x.1.right y.1.left : F'ˣ) : F') =
      (y.1.left : F') * ((phi F F' y.1.right x.1.left : F'ˣ) : F')
    rw [phi_apply, phi_apply, ha, hb, map_mul, map_mul, ClPerf_keep, ClPerf_keep]
    have e := hom x.1.right y.1.right
    unfold omega at e
    have hne : h y.1.right * y.1.right (h x.1.right) ≠ 0 :=
      mul_ne_zero (hh _).1 (by simpa using (hh x.1.right).1)
    rw [div_eq_one_iff_eq hne] at e
    linear_combination (algebraMap k F' a * algebraMap k F' b) * e
  · exact hcomm _ _

theorem sec_comm [IsAlgClosed k] (hF : IsFunField k F') {M : HDiv k F'}
    {h : (F' ≃ₐ[F] F') → F'} (hh : IsFam M h) (hcomm : ∀ σ τ : F' ≃ₐ[F] F', σ * τ = τ * σ)
    (hom : ∀ σ τ, omega h σ τ = 1) :
    ∃ s : (F' ≃ₐ[F] F') → DivisorPairGroup k F M, (∀ σ, piE F M (s σ) = σ) ∧
      ∀ σ τ, s (σ * τ) = s σ * s τ := by
  letI : CommGroup (DivisorPairGroup k F M) := { (inferInstance : Group (DivisorPairGroup k F M)) with
    mul_comm := divisorPairGroup_mul_comm hF hh hcomm hom }
  letI : DivisibleBy (Additive kˣ) ℕ := divNat
  letI : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  have inj : Module.Injective ℤ (Additive kˣ) := (Module.Baer.of_divisible (Additive kˣ)).injective
  have hi : Function.Injective (MonoidHom.toAdditive (iota F M)).toIntLinearMap :=
    iota_injective M
  obtain ⟨r, hr⟩ := inj.out _ hi LinearMap.id
  let ρ : DivisorPairGroup k F M → kˣ := fun x => Additive.toMul (r (Additive.ofMul x))
  have hρm : ∀ x y, ρ (x * y) = ρ x * ρ y := fun x y => by
    show Additive.toMul (r (Additive.ofMul x + Additive.ofMul y)) = _
    rw [map_add]
    rfl
  have hρi : ∀ x, ρ x⁻¹ = (ρ x)⁻¹ := fun x => by
    show Additive.toMul (r (-Additive.ofMul x)) = _
    rw [map_neg]
    rfl
  have hρι : ∀ a, ρ (iota F M a) = a := fun a => hr (Additive.ofMul a)
  let s : (F' ≃ₐ[F] F') → DivisorPairGroup k F M := fun σ => lift F hh σ * iota F M (ρ (lift F hh σ))⁻¹
  have hs1 : ∀ σ, ρ (s σ) = 1 := fun σ => by
    show ρ (lift F hh σ * iota F M (ρ (lift F hh σ))⁻¹) = 1
    rw [hρm, hρι, mul_inv_cancel]
  have hsp : ∀ σ, piE F M (s σ) = σ := fun σ => by
    show piE F M (lift F hh σ * iota F M (ρ (lift F hh σ))⁻¹) = σ
    rw [map_mul, piE_lift, piE_iota_eq_one, mul_one]
  refine ⟨s, hsp, fun σ τ => ?_⟩
  have hu : piE F M (s σ * s τ * (s (σ * τ))⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hsp, hsp, hsp, mul_inv_cancel]
  obtain ⟨a, ha⟩ := exists_eq_iota_of_piE_eq_one hF M _ hu
  have h1 : ρ (s σ * s τ * (s (σ * τ))⁻¹) = 1 := by
    rw [hρm, hρm, hρi, hs1, hs1, hs1]
    simp
  rw [ha, hρι] at h1
  rw [h1, map_one, mul_inv_eq_one] at ha
  exact ha.symm

end ThetaGroupSections
end G
end PadicSections
