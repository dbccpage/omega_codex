import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.SliceHypotheses
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Statement
namespace ArtinSoluble.Main
open R IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

structure SliceFamilyLaws (X : Slice D) : Prop where
  H_smul : ∀ w ∉ D.pR, ∀ g ∈ D.K, X.H (g • w) = X.H w
  H_coeff_zero : ∀ w ∉ D.pR, (X.H w).coeff 0 = 1
  H_natDegree : ∀ w ∉ D.pR, (X.H w).natDegree ≤ p
  H_c : ∀ w ∉ D.pR, (X.H w).reflect p = .C ((X.H w).coeff p) * X.H (D.c • w)
  Hplus_spec : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → (X.Hplus q).coeff 0 = 1 ∧
    (X.Hplus q).natDegree ≤ p / 2 + 1 ∧ (X.Hplus q).map (residue X.Λ) = (1 - .X) ^ (p / 2 + 1)
  Hminus_spec : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → (X.Hminus q).coeff 0 = 1 ∧
    (X.Hminus q).natDegree ≤ p / 2 ∧ (X.Hminus q).map (residue X.Λ) = (1 + .X) ^ (p / 2)
  H_axis : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (X.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev
  δ_axis : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.δ q - 1 ∈ X.𝔓
  δ_pow : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.δ q ^ p ^ X.n = 1

def Truth (X : Slice D) : Prop := ∀ t b S, D.IsModulus S → Associated (mapCoeff _ (Ideal.Quotient.mk X.𝔓) (X.Θ t b S))
    ((D.univ X.V b S).SelmerDeterminant (Iwasawa X.Λbar (Cl D.K.toSubgroup S)) (D.side t) S)

end ArtinSoluble.Main
