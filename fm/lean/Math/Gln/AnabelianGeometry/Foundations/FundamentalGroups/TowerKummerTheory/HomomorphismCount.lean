import Mathlib

noncomputable section

namespace PadicSections
namespace G

def openKerHomTrivialOn {G : Type} [Group G] [TopologicalSpace G] (l : ℕ) (P : Set (Subgroup G))
    (H : Subgroup G) : Type :=
  {χ : H →* Multiplicative (ZMod l) // IsOpen {x : H | χ x = 1} ∧
    ∀ I ∈ P, ∀ x : H, (x : G) ∈ I → χ x = 1}

theorem card_openKerHomTrivialOn_map {G G' : Type} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] (l : ℕ) (P : Set (Subgroup G)) (P' : Set (Subgroup G'))
    (al : G ≃ₜ* G')
    (hP : ∀ I : Subgroup G, I ∈ P ↔ I.map al.toMulEquiv.toMonoidHom ∈ P')
    (H : Subgroup G) :
    Nat.card (openKerHomTrivialOn l P H) =
      Nat.card (openKerHomTrivialOn l P' (H.map al.toMulEquiv.toMonoidHom)) := by
  set f : G →* G' := al.toMulEquiv.toMonoidHom with hf
  have finj : Function.Injective f := al.toMulEquiv.injective
  have fsurj : Function.Surjective f := al.toMulEquiv.surjective
  set e : H ≃* H.map f := H.equivMapOfInjective f finj with he
  have he1 : ∀ x : H, ((e x : H.map f) : G') = al (x : G) := fun x => rfl
  have he2 : ∀ y : H.map f, ((e.symm y : H) : G) = al.symm (y : G') := by
    intro y
    have h := he1 (e.symm y)
    rw [e.apply_symm_apply] at h
    rw [h]; exact (al.symm_apply_apply _).symm
  have ce : Continuous (fun x : H => e x) := by
    apply continuous_induced_rng.2
    have : (Subtype.val ∘ fun x : H => e x) = al ∘ Subtype.val := funext he1
    rw [this]; exact al.continuous.comp continuous_subtype_val
  have cs : Continuous (fun y : H.map f => e.symm y) := by
    apply continuous_induced_rng.2
    have : (Subtype.val ∘ fun y : H.map f => e.symm y) = al.symm ∘ Subtype.val := funext he2
    rw [this]; exact al.symm.continuous.comp continuous_subtype_val
  refine Nat.card_congr
    { toFun := fun χ => ⟨χ.1.comp e.symm.toMonoidHom, ?_, ?_⟩
      invFun := fun χ => ⟨χ.1.comp e.toMonoidHom, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact χ.2.1.preimage cs
  · intro I' hI' y hy
    have hmap : (I'.comap f).map f = I' := Subgroup.map_comap_eq_self_of_surjective fsurj I'
    have hI : I'.comap f ∈ P := (hP _).2 (by rw [hmap]; exact hI')
    refine χ.2.2 _ hI (e.symm y) ?_
    rw [Subgroup.mem_comap, he2]
    show al (al.symm (y : G')) ∈ I'
    rw [al.apply_symm_apply]; exact hy
  · exact χ.2.1.preimage ce
  · intro I hI x hx
    refine χ.2.2 _ ((hP I).1 hI) (e x) ?_
    rw [he1]; exact Subgroup.mem_map_of_mem f hx
  · intro χ; apply Subtype.ext; ext x; simp
  · intro χ; apply Subtype.ext; ext y; simp

end G
end PadicSections

end
