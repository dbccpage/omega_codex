import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.ClassicalPointLoci
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.HeckeRoots
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]

structure Eig.IsClassical (e : Eig N S O) (k : F.Prime → Fin N → ℤ) : Prop where
  deep : S.IsDeep
  small : e.Small
  η : e.η = 0
  wt : e.HasWt k

variable {e : Eig (N + 1) S O} {k : F.Prime → Fin (N + 1) → ℤ} (cl : e.IsClassical k) (irr : e.IsIrr) (r : D.MultiplicityLowerBound e ⊥)
include cl irr r

theorem Num.MultiplicityLowerBound.multiplicitySumUpperBound_bot : D.MultiplicitySumUpperBound ⊤ e ⊥ ∧ D.MultiplicitySumUpperBound ⊥ e ⊥ := by
  obtain ⟨ι, j, inj⟩ := PatchedCuspForms.exists_emb p O
  exact PatchedCuspForms.poor_of_rich_of_isBalancedThrough D ι inj cl.deep cl.small cl.η cl.wt r (PatchedCuspForms.isBalancedThrough_of_isIrr D ι inj irr)

end ArtinAllFields.EF.Sh
