import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FieldMapGluing.Statement

namespace PadicSections
namespace G

theorem glueLeaf : GlueLeaf := by
  intro F₂ F₁ _ _ ι L th hdir hcov hsurj hcomp
  choose c hc using hcov
  let f : F₂ → F₁ := fun x => th (c x) ⟨x, hc x⟩
  have key : ∀ i x (hx : x ∈ L i), f x = th i ⟨x, hx⟩ := by
    intro i x hx
    obtain ⟨k, hk1, hk2⟩ := hdir (c x) i
    have e1 := hcomp (c x) k hk1 ⟨x, hc x⟩
    have e2 := hcomp i k hk2 ⟨x, hx⟩
    show th (c x) ⟨x, hc x⟩ = _
    rw [← e1, ← e2]
  have two : ∀ x y, ∃ k, x ∈ L k ∧ y ∈ L k := by
    intro x y
    obtain ⟨k, hk1, hk2⟩ := hdir (c x) (c y)
    exact ⟨k, hk1 (hc x), hk2 (hc y)⟩
  let φ : F₂ →+* F₁ :=
    { toFun := f
      map_one' := by
        rw [key (c 1) 1 (L (c 1)).one_mem]; exact (th (c 1)).map_one
      map_mul' := by
        intro x y
        obtain ⟨k, hx, hy⟩ := two x y
        rw [key k x hx, key k y hy, key k (x * y) ((L k).mul_mem hx hy)]
        exact (th k).map_mul ⟨x, hx⟩ ⟨y, hy⟩
      map_zero' := by
        rw [key (c 0) 0 (L (c 0)).zero_mem]; exact (th (c 0)).map_zero
      map_add' := by
        intro x y
        obtain ⟨k, hx, hy⟩ := two x y
        rw [key k x hx, key k y hy, key k (x + y) ((L k).add_mem hx hy)]
        exact (th k).map_add ⟨x, hx⟩ ⟨y, hy⟩ }
  have hsur : Function.Surjective φ := by
    intro y
    obtain ⟨i, x, hx⟩ := hsurj y
    exact ⟨x.1, by show f x.1 = y; rw [key i x.1 x.2]; exact hx⟩
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hsur⟩, fun i x => ?_⟩
  show f x.1 = th i x
  rw [key i x.1 x.2]

end G
end PadicSections
