import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Subgroup

theorem commute_zpowers_subtype_subtype {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) :
    ∀ (m : zpowers s) (n : B), Commute ((zpowers s).subtype m) (B.subtype n) := by
  intro m n
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 m.2
  simp only [Subgroup.coe_subtype, ← hi]
  exact (hcomm n n.2).zpow_left i

noncomputable def ZpowersProdHom {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) : zpowers s × B →* G :=
  MonoidHom.noncommCoprod (zpowers s).subtype B.subtype (commute_zpowers_subtype_subtype s B hcomm)

theorem zpowersProdHom_apply {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (x : zpowers s × B) :
    ZpowersProdHom s B hcomm x = (x.1 : G) * (x.2 : G) := rfl

theorem zpowersProdHom_injective {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (hdisj : ∀ a ∈ zpowers s, a ∈ B → a = 1) :
    Function.Injective (ZpowersProdHom s B hcomm) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨a, b⟩ h
  rw [zpowersProdHom_apply] at h
  have h1 : (a : G) = (b : G)⁻¹ := eq_inv_of_mul_eq_one_left h
  have h2 : (a : G) = 1 := hdisj a a.2 (by rw [h1]; exact B.inv_mem b.2)
  have h3 : (b : G) = 1 := by rw [h2, one_mul] at h; exact h
  exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)

noncomputable def ZpowersProdRangeEquiv {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (hdisj : ∀ a ∈ zpowers s, a ∈ B → a = 1) :
    zpowers s × B ≃* (ZpowersProdHom s B hcomm).range :=
  MonoidHom.ofInjective (zpowersProdHom_injective s B hcomm hdisj)

noncomputable def ZpowersProdRangeFst {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (hdisj : ∀ a ∈ zpowers s, a ∈ B → a = 1) :
    (ZpowersProdHom s B hcomm).range →* zpowers s :=
  (MonoidHom.fst _ _).comp (ZpowersProdRangeEquiv s B hcomm hdisj).symm.toMonoidHom

theorem zpowersProdRangeFst_iff {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (hdisj : ∀ a ∈ zpowers s, a ∈ B → a = 1)
    (h : (ZpowersProdHom s B hcomm).range) :
    ZpowersProdRangeFst s B hcomm hdisj h = ⟨s, mem_zpowers s⟩ ↔ s⁻¹ * (h : G) ∈ B := by
  set p := (ZpowersProdRangeEquiv s B hcomm hdisj).symm h with hp
  have hh : (h : G) = (p.1 : G) * (p.2 : G) := by
    have : h = ZpowersProdRangeEquiv s B hcomm hdisj p := by rw [hp]; simp
    rw [this]
    rfl
  have hpi : ZpowersProdRangeFst s B hcomm hdisj h = p.1 := rfl
  rw [hpi, hh]
  constructor
  · intro h1
    rw [h1]
    simp
  · intro h1
    have h2 : s⁻¹ * (p.1 : G) ∈ B := by
      have := B.mul_mem h1 (B.inv_mem p.2.2)
      simpa [mul_assoc] using this
    have h3 : s⁻¹ * (p.1 : G) ∈ zpowers s :=
      (zpowers s).mul_mem ((zpowers s).inv_mem (mem_zpowers s)) p.1.2
    have h4 := hdisj _ h3 h2
    apply Subtype.ext
    simpa using (inv_mul_eq_one.1 h4).symm

theorem mem_range_zpowersProdHom_of_inv_mul_mem {G : Type} [Group G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (z : G) (hz : s⁻¹ * z ∈ B) :
    z ∈ (ZpowersProdHom s B hcomm).range :=
  ⟨(⟨s, mem_zpowers s⟩, ⟨s⁻¹ * z, hz⟩), by rw [zpowersProdHom_apply]; simp⟩

theorem card_range_zpowersProdHom {G : Type} [Group G] [Finite G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (hdisj : ∀ a ∈ zpowers s, a ∈ B → a = 1) :
    Nat.card (ZpowersProdHom s B hcomm).range = orderOf s * Nat.card B := by
  rw [← Nat.card_congr (ZpowersProdRangeEquiv s B hcomm hdisj).toEquiv, Nat.card_prod, Nat.card_zpowers]

theorem isNilpotent_range_zpowersProdHom {G : Type} [Group G] [Finite G] (s : G) (B : Subgroup G)
    (hcomm : ∀ b ∈ B, Commute s b) (hdisj : ∀ a ∈ zpowers s, a ∈ B → a = 1)
    (hB : Group.IsNilpotent B) : Group.IsNilpotent (ZpowersProdHom s B hcomm).range := by
  letI : CommGroup (zpowers s) := IsCyclic.commGroup
  have : Group.IsNilpotent (zpowers s) := inferInstance
  exact Group.nilpotent_of_surjective (ZpowersProdRangeEquiv s B hcomm hdisj).toMonoidHom
    (ZpowersProdRangeEquiv s B hcomm hdisj).surjective

end GreenBrauerCharacters
end G
end PadicSections
