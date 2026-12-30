import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.CuspidalityCriterion
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.ClassicalWeight
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.GaloisRepresentation
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
  {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Num F) {S : F.Lev} {e : Eig (N + 1) S O} (ι : PadicAlgCl p ≃+* ℂ) {j : O →ₐ[ℤ_[p]] PadicAlgCl p}

variable (p O) in
theorem exists_emb : ∃ (_ : PadicAlgCl p ≃+* ℂ) (j : O →ₐ[ℤ_[p]] PadicAlgCl p), Function.Injective j := FixedLevelGaloisRepresentation.exists_emb p O

theorem poor_of_rich_of_isBalancedThrough (inj : Function.Injective j) (dp : S.IsDeep) (sm : e.Small) (η : e.η = 0) {k} (wt : e.HasWt k) (r : 𝔫.MultiplicityLowerBound e ⊥) (bal : e.IsBalancedThrough 𝔫 (toC ι j)) :
    𝔫.MultiplicitySumUpperBound ⊤ e ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ e ⊥ := (isLow_of_wt 𝔫 wt rfl).elim fun _ low => (cuspidal_of_rich_classical_balanced ι inj 𝔫 dp sm η rfl low r bal).1

theorem isBalancedThrough_of_isIrr (inj : Function.Injective j) (irr : e.IsIrr) : e.IsBalancedThrough 𝔫 (toC ι j) := FixedLevelGaloisRepresentation.bal 𝔫 ι inj irr

end ArtinAllFields.EF.Sh.PatchedCuspForms
