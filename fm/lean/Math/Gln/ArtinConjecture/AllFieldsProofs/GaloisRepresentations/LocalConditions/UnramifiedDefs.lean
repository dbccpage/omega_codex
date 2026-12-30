import Gln.ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Reductions

set_option autoImplicit false

open NumberField DworkFamily.St
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top.LocallyUnramified

def LocUnr {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} {n : ℕ} (ρ : Rep p n)
    (i : Qb →+* (lf v).Kb) (A : GL (Fin n) (Ql p)) : Prop :=
  ∀ (w : (lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g → ρ g = A ^ (-LocalCorrespondence.LF.deg w)

end ArtinAllFieldsProofs.Top.LocallyUnramified
