import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamTraceSection
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
namespace AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  (lev : IsLev p S) (ch : (p : R) = 0) (a : GA K n × GA K 1) {τ : Chr q K} (hτ : IsRetr p S τ)
include lev ch hτ

theorem isRed (T) : IsRed R q (red R X S a T τ) :=
  have : NeZero q := hτ.pow.elim fun _ h => h ▸ inferInstance
  Tate.isRed X S a T ch τ

theorem tate (pos : n ≠ 0) {κ : X.KroneckerData R} {κ' : X.KroneckerData (Cyc R q)} (up : IsUp κ κ') {i : ℤ} {y : Fix R q (cover X S (univ R τ) a .univ).Ch} (hy : y ∈ DifferentialGrading.X i)
    (ker : ∀ k, toUnits S _ a _ κ' (y k) = 0) (cl : ∀ k, d y (k + 1) = 0) :
    ∃ x ∈ DifferentialGrading.X i, ∃ w ∈ DifferentialGrading.X (i + 1), y = Fix.of (per R q 1 • x) + d w := Tate.main a lev ch hτ pos κ' hy ker cl

end ArtinAllFields.Zeta.AmalgamFibre
