import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def kummerDescentOpenNormal : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∀ cz : HPlace k L → (A ≃ₐ[L] A), isTameInertiaGenerator (l := l) z cz →
    ∀ pi : (A ≃ₐ[L] A) →* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), (∀ si, cntRes si (pi si)) →
    ∀ M : Subgroup (A ≃ₐ[L] A), M.Normal → IsOpen (M : Set (A ≃ₐ[L] A)) →
      (∀ V, pi (cz V) = 1 → cz V ∈ M) → (∃ a : ℕ, (M.subgroupOf pi.ker).index = l ^ a) →
      pi.ker ≤ M

theorem normal_fixingSubgroup_of_normal {L A : Type} [Field L] [Field A] [Algebra L A]
    [Normal L A] (E : IntermediateField L A) [Normal L E] : E.fixingSubgroup.Normal := by
  constructor
  intro u hu g
  rw [IntermediateField.mem_fixingSubgroup_iff] at hu ⊢
  intro x hx
  have hm : E.map ((g⁻¹ : A ≃ₐ[L] A) : A →ₐ[L] A) = E :=
    (IntermediateField.normal_iff_forall_map_eq'.1 inferInstance) g⁻¹
  have hx' : (g⁻¹ : A ≃ₐ[L] A) x ∈ E := by
    rw [← hm]
    exact ⟨x, hx, rfl⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hu _ hx', ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

theorem kummerKernelDescent_of_openNormal (hU : kummerDescentOpenNormal) : kummerKernelDescent := by
  intro k L A _ _ _ _ _ l hT z hz cz hcz pi hpi c b hb hadd hcz0 y hy
  have : IsAlgClosure L A := ⟨hT.2.2.2.1, hT.2.2.2.2.1⟩
  have hl : l.Prime := hT.2.2.2.2.2.1
  have h0 : b 1 = 0 := by
    have := (hadd 1 1 (map_one pi)).1
    simp only [mul_one] at this
    exact (left_eq_add.1 this)
  let N : Subgroup (A ≃ₐ[L] A) :=
    { carrier := {x | pi x = 1 ∧ b x = 0}
      mul_mem' := fun {x x'} hx hx' => ⟨by rw [map_mul, hx.1, hx'.1, mul_one],
        by rw [(hadd x x' hx'.1).1, hx.2, hx'.2, add_zero]⟩
      one_mem' := ⟨map_one pi, h0⟩
      inv_mem' := fun {x} hx => by
        have hi : pi x⁻¹ = 1 := by rw [map_inv, hx.1, inv_one]
        refine ⟨hi, ?_⟩
        have := (hadd x x⁻¹ hi).1
        rw [mul_inv_cancel, h0, hx.2, zero_add] at this
        exact this.symm }
  have hN : N.Normal := by
    constructor
    intro n hn g
    have hp : pi (g * n * g⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hn.1, mul_one, mul_inv_cancel]
    refine ⟨hp, ?_⟩
    have e1 := (hadd g n hn.1).1
    have e2 := (hadd g (g * n * g⁻¹) hp).2
    rw [show g * n * g⁻¹ * g = g * n by group, e1, hn.2, add_zero] at e2
    exact left_eq_add.1 (e2.trans (add_comm _ _))
  have hop : IsOpen (b ⁻¹' {0}) := hb.isOpen_fiber 0
  obtain ⟨E, hEf, hEn, hEs⟩ := (krullTopology_mem_nhds_one_iff_of_normal L A _).1
    (hop.mem_nhds (by simp [h0]))
  have hUn : E.fixingSubgroup.Normal := normal_fixingSubgroup_of_normal E
  have hEf' := hEf
  let M : Subgroup (A ≃ₐ[L] A) := N ⊔ E.fixingSubgroup
  have hMn : M.Normal := Subgroup.sup_normal _ _
  have hMo : IsOpen (M : Set (A ≃ₐ[L] A)) :=
    Subgroup.isOpen_mono le_sup_right (E.fixingSubgroup_isOpen)
  have hMc : ∀ V, pi (cz V) = 1 → cz V ∈ M := fun V hV =>
    (le_sup_left : N ≤ M) ⟨hV, hcz0 V⟩
  let φ : pi.ker →* Multiplicative (ZMod (l ^ c)) :=
    { toFun := fun x => Multiplicative.ofAdd (b x)
      map_one' := by simp [h0]
      map_mul' := fun x x' => by
        simp only [Subgroup.coe_mul]
        rw [(hadd x x' x'.2).1, ofAdd_add] }
  have hker : φ.ker ≤ M.subgroupOf pi.ker := by
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    exact (le_sup_left : N ≤ M) ⟨x.2, by simpa [φ] using hx⟩
  have hdv : (M.subgroupOf pi.ker).index ∣ l ^ c := by
    refine (Subgroup.index_dvd_of_le hker).trans ?_
    rw [Subgroup.index_ker]
    refine (Subgroup.card_subgroup_dvd_card _).trans ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hl).1 hdv
  have hK := hU k L A l hT z hz cz hcz pi hpi M hMn hMo hMc ⟨a, ha⟩ hy
  have hK' : y ∈ ((N ⊔ E.fixingSubgroup : Subgroup _) : Set (A ≃ₐ[L] A)) := hK
  rw [Subgroup.normal_mul] at hK'
  obtain ⟨n, hn, u, hu, rfl⟩ := hK'
  have hpu : pi u = 1 := by
    have : pi (n * u) = 1 := hy
    rwa [map_mul, hn.1, one_mul] at this
  rw [(hadd n u hpu).1, hn.2, zero_add]
  exact hEs hu

end G
end PadicSections

end
