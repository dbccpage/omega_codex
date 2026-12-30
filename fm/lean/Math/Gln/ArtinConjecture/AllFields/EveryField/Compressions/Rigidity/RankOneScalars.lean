import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.MassAverage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzZero
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx Sh
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
variable (lev : IsLev p S) (nil : IsNilpotent (p : R)) {T : Oper 1 R X S} {r : R}
include lev nil

theorem exists_sc (h : ∀ v, (T * Oper.hecke X S v 1 - Oper.hecke X S v 1 * T).Null) : ∃ r, IsSc T r := ScalarExistence.sc ⟨lev, nil, fun _ => .const 1⟩ h

theorem IsSc.flip (h : IsSc T r) : IsSc T.flip r := ScalarExistence.sc_flip ⟨lev, nil, fun _ => .const 1⟩ h

end ArtinAllFields.EF.Rat.CompressionRigidity
