import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part22

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Topology

theorem isVar_moduliFunctionAlgebra_of_subsingleton (hV0 : V0) (I : Type) [Finite I] [Subsingleton I] : IsVar (ModuliFunctionAlgebra I) := by
  classical
  have a0 : PlaneConfiguration I := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  have : Subsingleton (M I) := by
    refine ⟨fun x y => Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_⟩
    refine ⟨1, if h : Nonempty I then b.1 h.some - a.1 h.some else 0, one_ne_zero, fun i => ?_⟩
    have hn : Nonempty I := ⟨i⟩
    rw [dif_pos hn, Subsingleton.elim i hn.some]; ring
  have : Inhabited (M I) := ⟨mk a0⟩
  have : Unique (M I) := Unique.mk' _
  let c : Empty → C(M I, ℂ) := fun e => e.elim
  let D : Empty → MvPolynomial Empty ℂ := fun e => e.elim
  refine hV0 (M I) Empty Empty c D (ModuliFunctionAlgebra I) ?_ ?_ ?_
  · have : (fun x i => c i x) = ⇑(Homeomorph.homeomorphOfUnique (M I) (Empty → ℂ)) :=
      funext fun x => Subsingleton.elim _ _
    rw [this]; exact Homeomorph.isEmbedding _
  · ext v
    constructor
    · intro _ j; exact j.elim
    · intro _; exact ⟨default, Subsingleton.elim _ _⟩
  · unfold ModuliFunctionAlgebra
    congr 1
    ext f
    constructor
    · rintro ⟨i, j, k, l, hkl, _⟩; exact absurd (Subsingleton.elim k l) hkl
    · rintro (⟨e, _⟩ | ⟨e, _⟩) <;> exact e.elim

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
