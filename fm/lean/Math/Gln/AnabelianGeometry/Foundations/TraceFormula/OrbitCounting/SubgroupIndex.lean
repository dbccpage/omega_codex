import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

section
variable {A : Type} [CommGroup A]

theorem inf_sup_zpowers_eq_sup_inf_of_le_ker (U Γ S : Subgroup A) (dg : A →* Multiplicative ℤ) (a : A) (hS : S ≤ U)
    (hK : U ⊔ Γ ≤ dg.ker) (ha : (dg a).toAdd ≠ 0) :
    U ⊓ (Γ ⊔ S ⊔ Subgroup.zpowers a) = S ⊔ (U ⊓ Γ) := by
  apply le_antisymm
  · rintro u ⟨hu, hb⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hb
    obtain ⟨γ, hγ, s, hs, rfl⟩ := Subgroup.mem_sup.1 hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    have hγk : dg γ = 1 := hK (le_sup_right (a := U) hγ)
    have hsk : dg s = 1 := hK (le_sup_left (b := Γ) (hS hs))
    have hk : k = 0 := by
      have h1 : dg (γ * s * a ^ k) = 1 := hK (le_sup_left (b := Γ) hu)
      rw [map_mul, map_mul, hγk, hsk, one_mul, one_mul, map_zpow] at h1
      have := congrArg Multiplicative.toAdd h1
      rw [toAdd_zpow, toAdd_one, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right ha
    subst hk
    rw [zpow_zero, mul_one] at hu ⊢
    have hγU : γ ∈ U := by
      have := U.mul_mem hu (U.inv_mem (hS hs))
      rwa [mul_inv_cancel_right] at this
    exact Subgroup.mem_sup.2 ⟨s, hs, γ, ⟨hγU, hγ⟩, mul_comm _ _⟩
  · exact sup_le (le_inf hS ((le_sup_right.trans le_sup_left)))
      (inf_le_inf_left U (le_sup_left.trans le_sup_left))

theorem card_subgroupOf_inf_eq_card_inf (U Γ S : Subgroup A) (hS : S ≤ U) :
    Nat.card ↥(S.subgroupOf (U ⊓ Γ)) = Nat.card ↥(Γ ⊓ S) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2.2, Subgroup.mem_subgroupOf.1 x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, ⟨hS y.2.2, y.2.1⟩⟩, Subgroup.mem_subgroupOf.2 y.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

theorem index_sup_zpowers_mul_card_inf_eq (U Γ S : Subgroup A) (dg : A →* Multiplicative ℤ) (a : A) (hS : S ≤ U)
    (hK : U ⊔ Γ ≤ dg.ker) (ha : (dg a).toAdd ≠ 0) :
    (Γ ⊔ S ⊔ Subgroup.zpowers a).index * Nat.card ↥(U ⊓ Γ)
      = (U ⊔ Γ ⊔ Subgroup.zpowers a).index * S.relIndex U * Nat.card ↥(Γ ⊓ S) := by
  have hle : Γ ⊔ S ⊔ Subgroup.zpowers a ≤ U ⊔ Γ ⊔ Subgroup.zpowers a :=
    sup_le (sup_le (le_sup_right.trans le_sup_left) (hS.trans (le_sup_left.trans le_sup_left)))
      le_sup_right
  have hsup : U ⊔ (Γ ⊔ S ⊔ Subgroup.zpowers a) = U ⊔ Γ ⊔ Subgroup.zpowers a := by
    apply le_antisymm
    · exact sup_le (le_sup_left.trans le_sup_left) hle
    · refine sup_le (sup_le le_sup_left ?_) ?_
      · exact (le_sup_left.trans le_sup_left : Γ ≤ Γ ⊔ S ⊔ Subgroup.zpowers a).trans le_sup_right
      · exact (le_sup_right : Subgroup.zpowers a ≤ Γ ⊔ S ⊔ Subgroup.zpowers a).trans le_sup_right
  have e1 := Subgroup.relIndex_mul_index hle
  have e2 : (Γ ⊔ S ⊔ Subgroup.zpowers a).relIndex (U ⊔ Γ ⊔ Subgroup.zpowers a)
      = (S ⊔ (U ⊓ Γ)).relIndex U := by
    rw [← hsup, Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, inf_comm,
      inf_sup_zpowers_eq_sup_inf_of_le_ker U Γ S dg a hS hK ha]
  have e4 := Subgroup.relIndex_mul_relIndex S (S ⊔ (U ⊓ Γ)) U le_sup_left (sup_le hS inf_le_left)
  have e5 : S.relIndex (S ⊔ (U ⊓ Γ)) = S.relIndex (U ⊓ Γ) := Subgroup.relIndex_sup_left (U ⊓ Γ) S
  have e6 : Nat.card ↥(U ⊓ Γ) = S.relIndex (U ⊓ Γ) * Nat.card ↥(Γ ⊓ S) := by
    have := Subgroup.card_mul_index (S.subgroupOf (U ⊓ Γ))
    rw [card_subgroupOf_inf_eq_card_inf U Γ S hS] at this
    rw [← this, mul_comm]
    rfl
  rw [← e1, e2, e6, ← e4, e5]
  ring

end
