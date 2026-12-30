import Mathlib

namespace PadicSections
namespace G

def ConjRealisingSet {G : Type} [Group G] (J : Subgroup G) (R : G → G → Prop) (U : Subgroup G) :
    Set G :=
  {j | j ∈ J ∧ ∀ g g', R g g' → g' * (j * g * j⁻¹)⁻¹ ∈ U}

theorem isClosed_conjRealisingSet {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (J : Subgroup G) (hJ : IsClosed (J : Set G)) (R : G → G → Prop) (U : Subgroup G)
    (hU : IsOpen (U : Set G)) : IsClosed (ConjRealisingSet J R U) := by
  have hUc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen U hU
  have : ConjRealisingSet J R U = (J : Set G) ∩ ⋂ g, ⋂ g', ⋂ (_ : R g g'),
      (fun j => g' * (j * g * j⁻¹)⁻¹) ⁻¹' (U : Set G) := by
    ext j; simp [ConjRealisingSet]
  rw [this]
  refine hJ.inter (isClosed_iInter fun g => isClosed_iInter fun g' => isClosed_iInter fun _ => ?_)
  exact hUc.preimage (by fun_prop)

theorem exists_conj_of_forall_openNormal {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (J : Subgroup G) (hJ : IsClosed (J : Set G))
    (R : G → G → Prop)
    (h : ∀ U : Subgroup G, U.Normal → IsOpen (U : Set G) →
      ∃ j ∈ J, ∀ g g', R g g' → g' * (j * g * j⁻¹)⁻¹ ∈ U) :
    ∃ j ∈ J, ∀ g g', R g g' → g' = j * g * j⁻¹ := by
  let U0 : OpenNormalSubgroup G := { toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => OpenSubgroup.mem_top _⟩ }
  have : Nonempty (OpenNormalSubgroup G) := ⟨U0⟩
  let t : OpenNormalSubgroup G → Set G := fun U => ConjRealisingSet J R U.toSubgroup
  have hne : ∀ U, (t U).Nonempty := fun U => by
    obtain ⟨j, hj, hj'⟩ := h U.toSubgroup U.isNormal' U.isOpen'
    exact ⟨j, hj, hj'⟩
  have hcl : ∀ U, IsClosed (t U) := fun U => isClosed_conjRealisingSet J hJ R _ U.isOpen'
  have hdir : Directed (· ⊇ ·) t := by
    intro U V
    refine ⟨U ⊓ V, ?_, ?_⟩
    · rintro j ⟨hj, hj'⟩; exact ⟨hj, fun g g' hr => (hj' g g' hr).1⟩
    · rintro j ⟨hj, hj'⟩; exact ⟨hj, fun g g' hr => (hj' g g' hr).2⟩
  obtain ⟨j, hj⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun U => (hcl U).isCompact) hcl
  rw [Set.mem_iInter] at hj
  refine ⟨j, (hj U0).1, fun g g' hr => ?_⟩
  by_contra hne'
  have hx : g' * (j * g * j⁻¹)⁻¹ ≠ 1 := by
    intro h1; exact hne' (mul_inv_eq_one.mp h1)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g' * (j * g * j⁻¹)⁻¹)) (by simpa [eq_comm] using hx)
  exact hH ((hj H).2 g g' hr) rfl

end G
end PadicSections
