import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.GroupPart
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FixedFieldFinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramifiedKernelIsOpen_holds : UnramifiedKernelIsOpen := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hCv hGrp O hO hIn N hN
  haveI := twT_isGalois k₁ L A l (Set.range S)
  have hHo : IsOpen (grdOneH N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
    IntermediateField.fixingSubgroup_isOpen N
  have hc := hGrp.1 (grdOneH N) hHo
  haveI hf0 : Finite {f : grdOneH N →* Multiplicative (ZMod l) |
      IsOpen (f.ker : Set (grdOneH N))} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hl.ne_zero)
  have hfin : Finite {f : grdOneH N →* Multiplicative (ZMod l) //
      IsOpen (f.ker : Set (grdOneH N)) ∧ ∀ x : grdOneH N,
        (x : towerGaloisGroup₂ k₁ L A l (Set.range S)) ∈
          {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W} → f x = 1} := by
    refine Finite.of_injective (β := {f : grdOneH N →* Multiplicative (ZMod l) |
      IsOpen (f.ker : Set (grdOneH N))}) (fun f => ⟨f.1, f.2.1⟩) ?_
    intro f g h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h
  exact (GrdOne2A0Grp_fin l hl (grdOneH N) hHo _ (fun x hx => hx.1) hfin).1

end G
end PadicSections
