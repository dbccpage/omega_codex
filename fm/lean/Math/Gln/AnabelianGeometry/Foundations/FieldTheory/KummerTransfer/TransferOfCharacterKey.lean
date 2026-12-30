import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTransfer.NormAsProductKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.Basic
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Transfer

noncomputable section

namespace PadicSections
namespace G
namespace GaloisKeyTransferCosetRestriction

open IntermediateField

variable {L T : Type} [Field L] [Field T] [Algebra L T]

theorem pow_zmod {l : ℕ} {ζ : T} (hζ : IsPrimitiveRoot ζ l) {a b : ℕ} (hab : (a : ZMod l) = b) :
    ζ ^ a = ζ ^ b := by
  rw [ZMod.natCast_eq_natCast_iff' a b l] at hab
  rw [← Nat.mod_add_div a l, ← Nat.mod_add_div b l, pow_add, pow_add, pow_mul, pow_mul,
    hζ.pow_eq_one, one_pow, one_pow, hab]

theorem step {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H) {l : ℕ} (ζ : T)
    (hζfix : ∀ s : T ≃ₐ[L] T, s ζ = ζ) (h : T) (y : T) (hy : y ^ l = h)
    (χ : H₁ →* Multiplicative (ZMod l))
    (hχ : ∀ (g : H₁) (y : T), y ^ l = h → (g : T ≃ₐ[L] T) y = ζ ^ (Multiplicative.toAdd (χ g)).val * y)
    (s g t : H) (hm : s⁻¹ * g * t ∈ H₁.subgroupOf H) :
    (g : T ≃ₐ[L] T) ((t : T ≃ₐ[L] T) y) =
      ζ ^ (Multiplicative.toAdd (χ (Subgroup.subgroupOfEquivOfLe h1 ⟨_, hm⟩))).val *
        (s : T ≃ₐ[L] T) y := by
  have hu := hχ (Subgroup.subgroupOfEquivOfLe h1 ⟨_, hm⟩) y hy
  rw [Subgroup.subgroupOfEquivOfLe_apply_coe] at hu
  have hgt : (g : T ≃ₐ[L] T) * t = s * ((s⁻¹ * g * t : H) : T ≃ₐ[L] T) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]
  have := congrArg (fun e : T ≃ₐ[L] T => e y) hgt
  simp only [AlgEquiv.mul_apply] at this
  rw [this, hu, map_mul, map_pow, hζfix]

theorem core [IsGalois L T] {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H)
    (hH : IsClosed (H : Set (T ≃ₐ[L] T))) (hH₁ : IsClosed (H₁ : Set (T ≃ₐ[L] T)))
    (hN : (H₁.subgroupOf H).Normal) [(H₁.subgroupOf H).FiniteIndex] {l : ℕ} (hl : l ≠ 0)
    (ζ : T) (hζ : IsPrimitiveRoot ζ l) (hζfix : ∀ s : T ≃ₐ[L] T, s ζ = ζ)
    (h : fixedField H₁) (hy : ∃ y : T, y ^ l = (h : T)) (χ : H₁ →* Multiplicative (ZMod l))
    (hχ : ∀ (g : H₁) (y : T), y ^ l = (h : T) →
      (g : T ≃ₐ[L] T) y = ζ ^ (Multiplicative.toAdd (χ g)).val * y)
    (n : fixedField H)
    (hn : letI := alg h1; algebraMap (fixedField H) (fixedField H₁) n = PadicSections.K.ConjugateProduct (fixedField H) h)
    (g : H) (y' : T) (hy' : y' ^ l = (n : T)) :
    (g : T ≃ₐ[L] T) y' = ζ ^ (Multiplicative.toAdd (UnramifiedCharacterTransfer.cor h1 χ g)).val * y' := by
  classical
  have : NeZero l := ⟨hl⟩
  obtain ⟨y, hy⟩ := hy
  let _ := (H₁.subgroupOf H).fintypeQuotientOfFiniteIndex
  let σ : H ⧸ H₁.subgroupOf H → H := Quotient.out
  have hσ : ∀ q, (σ q : H ⧸ H₁.subgroupOf H) = q := fun q => Quotient.out_eq' q
  set Y : T := ∏ q, ((σ q : H) : T ≃ₐ[L] T) y with hY
  have hYl : Y ^ l = (n : T) := by
    have h2 := norm_eq_prod_coset_representatives h1 hH hH₁ hN σ hσ h
    have h3 : ((letI := alg h1; PadicSections.K.ConjugateProduct (fixedField H) h : fixedField H₁) : T) = (n : T) := by
      rw [← hn]; rfl
    rw [← h3, h2, hY, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun q _ => by rw [← map_pow, hy]
  set a : H ⧸ H₁.subgroupOf H → ZMod l := fun q => Multiplicative.toAdd
    (χ (Subgroup.subgroupOfEquivOfLe h1
      ⟨_, TransferViaSection.sec_mem (H₁.subgroupOf H) σ hσ g q⟩)) with ha
  have hcor : Multiplicative.toAdd (UnramifiedCharacterTransfer.cor h1 χ g) = ∑ q, a q := by
    unfold UnramifiedCharacterTransfer.cor
    rw [TransferViaSection.transfer_sec (H₁.subgroupOf H) _ σ hσ g, toAdd_prod]
    rfl
  have hgY : (g : T ≃ₐ[L] T) Y = ζ ^ (Multiplicative.toAdd (UnramifiedCharacterTransfer.cor h1 χ g)).val * Y := by
    rw [hY, map_prod]
    rw [Fintype.prod_equiv (MulAction.toPerm g) (fun q => (g : T ≃ₐ[L] T) (((σ q : H) : T ≃ₐ[L] T) y))
      (fun q => (g : T ≃ₐ[L] T) (((σ (g⁻¹ • q) : H) : T ≃ₐ[L] T) y))
      (fun q => by simp only [MulAction.toPerm_apply, inv_smul_smul])]
    rw [Finset.prod_congr rfl fun q _ => step h1 ζ hζfix (h : T) y hy χ hχ (σ q) g (σ (g⁻¹ • q))
      (TransferViaSection.sec_mem (H₁.subgroupOf H) σ hσ g q)]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcor]
    congr 1
    apply pow_zmod hζ
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    rfl
  by_cases hY0 : Y = 0
  · have hn0 : (n : T) = 0 := by rw [← hYl, hY0, zero_pow hl]
    have : y' = 0 := by rw [hn0] at hy'; exact pow_eq_zero_iff hl |>.1 hy'
    rw [this, map_zero, mul_zero]
  · have hω : (y' / Y) ^ l = 1 := by
      rw [div_pow, hy', ← hYl, div_self (pow_ne_zero _ hY0)]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hω
    have hy'e : y' = ζ ^ i * Y := by rw [hi, div_mul_cancel₀ _ hY0]
    rw [hy'e, map_mul, map_pow, hζfix, hgY]
    ring

end GaloisKeyTransferCosetRestriction
end G
end PadicSections

end
