import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.ProperSubgroup

namespace PadicSections
namespace G

theorem cgStabGen_gen {l : ℕ} (hl : l.Prime) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hP : CgProL l G) (hfin : Finite (CgChar l (⊤ : Subgroup G))) :
    ∃ X : Set G, X.Finite ∧ ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) →
      Subgroup.closure X ⊔ N = ⊤ := by
  classical
  let pick : CgChar l (⊤ : Subgroup G) → G := fun χ =>
    if h : ∃ g : G, χ.1 ⟨g, Subgroup.mem_top g⟩ ≠ 1 then h.choose else 1
  have hkill : ∀ χ : CgChar l (⊤ : Subgroup G),
      (∀ x ∈ Set.range pick, χ.1 ⟨x, Subgroup.mem_top x⟩ = 1) →
      ∀ g : G, χ.1 ⟨g, Subgroup.mem_top g⟩ = 1 := by
    intro χ hχ g
    by_contra hg
    have h : ∃ g : G, χ.1 ⟨g, Subgroup.mem_top g⟩ ≠ 1 := ⟨g, hg⟩
    have hp : pick χ = h.choose := dif_pos h
    have := hχ (pick χ) ⟨χ, rfl⟩
    simp only [hp] at this
    exact h.choose_spec this
  refine ⟨Set.range pick, Set.finite_range pick, ?_⟩
  intro N hN hNo
  by_contra hK
  obtain ⟨k, hk⟩ := hP N hN hNo
  have hi : N.index ≠ 0 := by rw [hk]; exact pow_ne_zero _ hl.ne_zero
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero hi
  have hPG : IsPGroup l (G ⧸ N) := IsPGroup.of_card (n := k) hk
  let H := (Subgroup.closure (Set.range pick) ⊔ N).map (QuotientGroup.mk' N)
  have hH : H ≠ ⊤ := by
    intro hH
    apply hK
    rw [eq_top_iff]
    intro g _
    have hm : QuotientGroup.mk' N g ∈ H := by rw [hH]; exact Subgroup.mem_top _
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp hm
    have hyn : y⁻¹ * g ∈ N := QuotientGroup.eq.mp hyg
    have : g = y * (y⁻¹ * g) := by group
    rw [this]
    exact Subgroup.mul_mem _ hy (Subgroup.mem_sup_right hyn)
  obtain ⟨ψ, hψ1, hψH⟩ := exists_character_ker_ge_of_isPGroup hl hPG H hH
  let f : G →* Multiplicative (ZMod l) := ψ.comp (QuotientGroup.mk' N)
  have hfo : IsOpen ((f.ker : Subgroup G) : Set G) := by
    refine Subgroup.isOpen_mono ?_ hNo
    intro x hx
    simp only [f, MonoidHom.mem_ker, MonoidHom.comp_apply]
    have h1 : (QuotientGroup.mk' N) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [h1, map_one]
  let χ : CgChar l (⊤ : Subgroup G) := ⟨f.comp (⊤ : Subgroup G).subtype, by
    have he : (((f.comp (⊤ : Subgroup G).subtype).ker : Subgroup (⊤ : Subgroup G)) :
        Set (⊤ : Subgroup G)) = Subtype.val ⁻¹' ((f.ker : Subgroup G) : Set G) := by
      ext x; simp [MonoidHom.mem_ker]
    rw [he]; exact hfo.preimage continuous_subtype_val⟩
  have hall := hkill χ (by
    intro x hx
    show f x = 1
    have : QuotientGroup.mk' N x ∈ H :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure hx))
    exact hψH this)
  refine hψ1 (MonoidHom.ext fun q => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact hall g

end G
end PadicSections
