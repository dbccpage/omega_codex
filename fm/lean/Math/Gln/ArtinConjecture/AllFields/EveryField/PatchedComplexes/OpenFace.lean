import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Twist
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.PrincipalSeriesProduct
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.InductionInStages
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
namespace ArtinAllFields.EF.Sh.Face
open _root_.ArtinAllFields.Cx
variable {p n n' : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Side p K} {S : Set (Pl K)} {M : ℕ} {B : Sh.Blk (n + n') M K}

theorem blk_inv (lev : IsLev p S) (h : ∀ v ∈ B.V, B.o v + M ≤ n ∨ n ≤ B.o v) (E) : B.Inv X (X.allow S (types n n' E)) := by
  refine fun F a g _ t tri => (pos_mem_iff lev (g := g) (fun v _ => Matrix.ext fun i j => ?_) E F a).2
  have l : Fin.castAdd n' j < Fin.natAdd n i := Nat.lt_add_right _ j.2
  refine (tri.tri v _ _ l.le fun ⟨⟨m, _, x⟩, _, y, _⟩ => ?_).trans ?_
  · have := h v m
    simp only [Fin.val_natAdd, Fin.val_castAdd] at x y; omega
  · rw [Cx.End.tri_of_isTri (X := X) (t := t) (fun _ _ _ => rfl) (i := .natAdd n i) (j := .castAdd n' j) l, map_zero]; rfl

end ArtinAllFields.EF.Sh.Face
