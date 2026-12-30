import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Cx.Lc

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {T₁ T₂ : Set (Pl K)} {J₁ J₂ : Subgroup (GA K N)}

theorem part_union (dis : Disjoint T₁ T₂) (g : GA K N) : part (T₁ ∪ T₂) g = part T₁ g * part T₂ g :=
  ga_ext fun v => by
    by_cases h₁ : v ∈ T₁
    · have h₂ : v ∉ T₂ := Set.disjoint_left.1 dis h₁
      simp [h₁, h₂]
    · by_cases h₂ : v ∈ T₂ <;> simp [h₁, h₂]

theorem part_eq_of {T T' : Set (Pl K)} {g : GA K N} (h : part T g = g) : part T' g = part (T' ∩ T) g := by
  rw [← part_part, h]

theorem isCompactOpenSubgroupAt_union (dis : Disjoint T₁ T₂) (h₁ : IsCompactOpenSubgroupAt T₁ J₁) (h₂ : IsCompactOpenSubgroupAt T₂ J₂) : IsCompactOpenSubgroupAt (T₁ ∪ T₂) (grp T₁ T₂ J₁ J₂) where
  compact := by
    have e : (grp T₁ T₂ J₁ J₂ : Set (GA K N)) = (J₁ : Set (GA K N)) * (J₂ : Set (GA K N)) := by
      ext g; constructor
      · rintro ⟨e, m₁, m₂⟩; exact ⟨_, m₁, _, m₂, (part_union dis g).symm.trans e⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        have ea := h₁.at_ a ha
        have eb := h₂.at_ b hb
        have a₂ : part T₂ a = 1 := by rw [part_eq_of ea, Set.inter_comm, dis.inter_eq, part_empty]
        have b₁ : part T₁ b = 1 := by rw [part_eq_of eb, dis.inter_eq, part_empty]
        have a₁₂ : part (T₁ ∪ T₂) a = a := by rw [part_eq_of ea, Set.union_inter_cancel_left, ea]
        have b₁₂ : part (T₁ ∪ T₂) b = b := by rw [part_eq_of eb, Set.union_inter_cancel_right, eb]
        refine ⟨by rw [map_mul, a₁₂, b₁₂], ?_, ?_⟩
        · rw [map_mul, ea, b₁, mul_one]; exact ha
        · rw [map_mul, eb, a₂, one_mul]; exact hb
    rw [e]
    exact h₁.compact.mul h₂.compact
  isOpen := by
    have e : part (T₁ ∪ T₂) ⁻¹' (grp T₁ T₂ J₁ J₂ : Set (GA K N)) =
        part T₁ ⁻¹' (J₁ : Set (GA K N)) ∩ part T₂ ⁻¹' (J₂ : Set (GA K N)) := by
      ext g
      simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_inter_iff, mem_grp, part_part, Set.inter_self,
        Set.inter_union_distrib_left, Set.union_inter_cancel_left]
      rw [Set.inter_comm T₂ T₁, dis.inter_eq, Set.empty_union]
      simp
    rw [e]
    exact h₁.isOpen.inter h₂.isOpen
  at_ := fun _ h => h.1

end ArtinAllFieldsProofs.EfAuto.S1OffLatP
