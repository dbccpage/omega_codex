import Mathlib

namespace PadicSections
namespace G

theorem grdOne2R4Grp_two {G : Type*} [Group G] {P H A B : Subgroup G}
    (hcomm : ∀ a ∈ P, ∀ b ∈ P, a * b * a⁻¹ * b⁻¹ ∈ H) (hAP : A ≤ P)
    (hHB : H ≤ B) (hBP : B ≤ P) (hfin : H.relIndex A ≠ 0) :
    H.relIndex (A ⊔ B) ≤ H.relIndex A * H.relIndex B := by
  have hBn : (B.subgroupOf P).Normal := by
    constructor
    intro n hn g
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hc := hcomm g g.2 n n.2
    have : (g : G) * n * (g : G)⁻¹ = ((g : G) * n * (g : G)⁻¹ * (n : G)⁻¹) * n := by group
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [this]
    exact B.mul_mem (hHB hc) hn
  have hsup : B.relIndex (A ⊔ B) = B.relIndex A := by
    rw [← Subgroup.relIndex_subgroupOf (sup_le hAP hBP), Subgroup.subgroupOf_sup hAP hBP,
      Subgroup.relIndex_sup_right, Subgroup.relIndex_subgroupOf hAP]
  have h1 := Subgroup.relIndex_mul_relIndex H B (A ⊔ B) hHB le_sup_right
  have h2 : B.relIndex A ≤ H.relIndex A :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hfin) (Subgroup.relIndex_dvd_of_le_left A hHB)
  rw [← h1, hsup, mul_comm]
  exact Nat.mul_le_mul_right _ h2

theorem grdOne2R4Grp_fin {G ι : Type*} [Group G] {P H : Subgroup G} (hHP : H ≤ P)
    (hcomm : ∀ a ∈ P, ∀ b ∈ P, a * b * a⁻¹ * b⁻¹ ∈ H) (K : ι → Subgroup G)
    (hKP : ∀ i, K i ≤ P) (hfin : ∀ i, H.relIndex (K i) ≠ 0) (s : Finset ι) :
    H.relIndex (H ⊔ ⨆ i ∈ s, K i) ≤ ∏ i ∈ s, H.relIndex (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Subgroup.relIndex_self]
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.prod_insert ha, sup_left_comm]
    have hX : H ⊔ ⨆ i ∈ s, K i ≤ P := sup_le hHP (iSup₂_le fun i _ => hKP i)
    calc H.relIndex (K a ⊔ (H ⊔ ⨆ i ∈ s, K i))
        ≤ H.relIndex (K a) * H.relIndex (H ⊔ ⨆ i ∈ s, K i) :=
          grdOne2R4Grp_two hcomm (hKP a) le_sup_left hX (hfin a)
      _ ≤ H.relIndex (K a) * ∏ i ∈ s, H.relIndex (K i) := Nat.mul_le_mul_left _ ih

end G
end PadicSections
