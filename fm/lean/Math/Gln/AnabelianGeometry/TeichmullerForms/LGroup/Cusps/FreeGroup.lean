import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n : ℕ}

variable (g n) in
def Cusps.freeEquiv : SurfaceGroup g (n + 1) ≃* FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) :=
  let u i : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) := .of (.inl i)
  let v i : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) := .of (.inr (.inl i))
  let w i : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) := .of (.inr (.inr i))
  MonoidHom.toMulEquiv (lift u v (Fin.snoc w (AnabelianReciprocityLaw.surfaceWord u v w)⁻¹) (by simp [surfaceWord_succ]))
    (FreeGroup.lift (Sum.elim a (Sum.elim b fun i => c i.castSucc)))
    (by
      refine hom_ext (by simp [u]) (by simp [v]) (Fin.lastCases ?_ (by simp [w]))
      simpa [map_surfaceWord, u, v, w] using
        inv_eq_of_mul_eq_one_right ((surfaceWord_succ ..).symm.trans (relation (g := g) (n := n + 1))))
    (FreeGroup.ext_hom _ _ (by simp [u, v, w]))

namespace Cusps

theorem exists_finite_quotient {ι : Type} {x : FreeGroup ι} (hx : x ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : FreeGroup ι →* Q), f x ≠ 1 := by
  classical
  have (S : Finset (FreeGroup ι)) (u : FreeGroup ι) :
      ∃ σ : Equiv.Perm S, ∀ y : S, u * y ∈ S → σ y = u * y := by
    let e : {y : S // u * y ∈ S} ≃ {y : S // u⁻¹ * y ∈ S} :=
      ⟨fun y => ⟨⟨_, y.2⟩, by simp⟩, fun y => ⟨⟨_, y.2⟩, by simp⟩, fun _ => by simp, fun _ => by simp⟩
    exact ⟨e.extendSubtype, fun y hy => congr($(e.extendSubtype_apply_of_mem y hy).1)⟩
  choose σ hσ using this
  let f S := FreeGroup.lift fun i => σ S (.of i)
  have mem (y : FreeGroup ι) : ∀ᶠ S : Finset (FreeGroup ι) in .atTop, y ∈ S :=
    (Filter.eventually_ge_atTop {y}).mono fun _ => Finset.singleton_subset_iff.1
  have key (u y : FreeGroup ι) : ∀ᶠ S : Finset (FreeGroup ι) in .atTop,
      ∀ z : S, z.1 = y → (f S u z).1 = u * y := by
    have hu : u ∈ Subgroup.closure (Set.range FreeGroup.of) := by simp
    induction hu using Subgroup.closure_induction generalizing y with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      filter_upwards [mem (.of i * y)] with S hS z hz
      simpa [f, hz] using hσ S (.of i) z (hz ▸ hS)
    | one => exact .of_forall fun S z hz => by simpa
    | mul u v _ _ hu hv =>
      filter_upwards [hu (v * y), hv y] with S hu hv z hz
      simpa [mul_assoc] using hu _ (hv z hz)
    | inv u _ hu =>
      filter_upwards [hu (u⁻¹ * y), mem (u⁻¹ * y)] with S hu hS z hz
      have : f S u ⟨_, hS⟩ = z := Subtype.ext (by simpa [hz] using hu ⟨_, hS⟩ rfl)
      simp [← this]
  obtain ⟨S, h, hS⟩ := ((key x 1).and (mem 1)).exists
  exact ⟨_, _, inferInstance, f S, fun e => hx (by simpa [e] using (h ⟨1, hS⟩ rfl).symm)⟩

theorem isCyclic_of_isFreeGroup {G : Type} [Group G] [IsFreeGroup G] (h : ∀ x y : G, x * y = y * x) :
    IsCyclic G := by
  classical
  have : Subsingleton (IsFreeGroup.Generators G) := ⟨fun i j => by
    by_contra hij
    have := congr(IsFreeGroup.lift (fun k => if k = j then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 0 2)
      $(h (IsFreeGroup.of i) (IsFreeGroup.of j)))
    simp only [map_mul, IsFreeGroup.lift_of, hij, ite_true, ite_false] at this
    exact absurd this (by decide)⟩
  rw [(IsFreeGroup.toFreeGroup G).isCyclic]
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (IsFreeGroup.Generators G)
  · infer_instance
  · have := uniqueOfSubsingleton i
    infer_instance

end Cusps

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
