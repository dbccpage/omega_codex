import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G

theorem injective_of_proL_of_dense_closure_range {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H]
    (l : ℕ) (hl : l.Prime) (r : G →* H) (hrc : Continuous r) (hrs : Function.Surjective r)
    {d : ℕ} (x : Fin d → H) (hx : CgFreeOn l x) (hG : CgProL l G) (g : Fin d → G)
    (hg : Dense ((Subgroup.closure (Set.range g) : Subgroup G) : Set G)) :
    Function.Injective r := by
  have : T2Space G := by
    rw [IsTopologicalGroup.t2Space_iff_one_closed]
    have h := isClosed_connectedComponent (x := (1 : G))
    rwa [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance] at h
  rw [injective_iff_map_eq_one]
  intro s hs
  by_contra hs1
  have hUo : IsOpen ({s}ᶜ : Set G) := isClosed_singleton.isOpen_compl
  have h1U : (1 : G) ∈ ({s}ᶜ : Set G) := by simpa [eq_comm] using hs1
  obtain ⟨N, hNU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  have hsN : s ∉ N.toSubgroup := fun h => hNU h rfl
  haveI hNn : (N.toSubgroup).Normal := N.isNormal'
  have hNo : IsOpen (N.toSubgroup : Set G) := N.isOpen'
  obtain ⟨k, hk⟩ := hG N.toSubgroup hNn hNo
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : N.toSubgroup.FiniteIndex := ⟨by rw [hk]; exact pow_ne_zero _ hl.ne_zero⟩
  have hpg : IsPGroup l (G ⧸ N.toSubgroup) := IsPGroup.of_card (n := k) hk
  set Q := G ⧸ N.toSubgroup
  let A := {φ : H →* Q // IsOpen ((φ.ker : Subgroup H) : Set H)}
  let B := {ψ : G →* Q // IsOpen ((ψ.ker : Subgroup G) : Set G)}
  let evB : B → (Fin d → Q) := fun ψ i => ψ.1 (g i)
  have hevB : Function.Injective evB := by
    intro ψ₁ ψ₂ h
    apply Subtype.ext
    let E := ψ₁.1.eqLocus ψ₂.1
    have hle : ψ₁.1.ker ⊓ ψ₂.1.ker ≤ E := by
      intro y hy
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hy
      show ψ₁.1 y = ψ₂.1 y
      rw [hy.1, hy.2]
    have hEo : IsOpen (E : Set G) :=
      Subgroup.isOpen_mono hle (by
        have := ψ₁.2.inter ψ₂.2
        simpa [Subgroup.coe_inf] using this)
    have hEc : IsClosed (E : Set G) := Subgroup.isClosed_of_isOpen E hEo
    have hcl : Subgroup.closure (Set.range g) ≤ E := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact congrFun h i
    have hall : (E : Set G) = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hg.closure_eq]
      exact closure_minimal hcl hEc
    ext y
    have : y ∈ (E : Set G) := by rw [hall]; trivial
    exact this
  haveI : Finite Q := inferInstance
  haveI : Finite B := Finite.of_injective evB hevB
  let rs : A → B := fun φ => ⟨φ.1.comp r, by
    have : (((φ.1.comp r).ker : Subgroup G) : Set G) = r ⁻¹' ((φ.1.ker : Subgroup H) : Set H) := by
      ext y; simp
    rw [this]; exact φ.2.preimage hrc⟩
  have hrsi : Function.Injective rs := by
    intro φ₁ φ₂ h
    apply Subtype.ext
    have h' : φ₁.1.comp r = φ₂.1.comp r := congrArg Subtype.val h
    ext y
    obtain ⟨z, rfl⟩ := hrs y
    exact DFunLike.congr_fun h' z
  haveI : Finite A := Finite.of_injective rs hrsi
  let evA : A → (Fin d → Q) := fun φ i => φ.1 (x i)
  have hevA : Function.Surjective evA := by
    intro f
    obtain ⟨φ, hφo, hφ⟩ := hx.2 Q hpg f
    exact ⟨⟨φ, hφo⟩, funext hφ⟩
  have c1 := Nat.card_le_card_of_surjective evA hevA
  have c2 := Nat.card_le_card_of_injective evB hevB
  have hbij : Function.Bijective rs := hrsi.bijective_of_nat_card_le (c2.trans c1)
  have hmk : IsOpen (((QuotientGroup.mk' N.toSubgroup).ker : Subgroup G) : Set G) := by
    rw [QuotientGroup.ker_mk']; exact hNo
  obtain ⟨φ, hφ⟩ := hbij.2 ⟨QuotientGroup.mk' N.toSubgroup, hmk⟩
  have h1 : (QuotientGroup.mk' N.toSubgroup) s = φ.1 (r s) := by
    have := congrArg Subtype.val hφ
    exact (DFunLike.congr_fun this s).symm
  rw [hs, map_one] at h1
  apply hsN
  have : s ∈ (QuotientGroup.mk' N.toSubgroup).ker := h1
  rwa [QuotientGroup.ker_mk'] at this

end G
end PadicSections
