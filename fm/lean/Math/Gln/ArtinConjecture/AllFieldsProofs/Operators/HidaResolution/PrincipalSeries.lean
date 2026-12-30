import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PrincipalSeriesInduction.Isomorphism
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockConjugationInduction
open CategoryTheory ArtinAllFields.EF.Op.BlockPoles ArtinAllFields.EF.Sh ArtinAllFields.Cx

def B0 (N : ℕ) (K : Type) [Field K] : Blk N 0 K := ⟨∅, fun _ => 0, fun _ => by simp⟩

variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] (X : Side p K)
  (δ : Fin N → (Af K)ˣ →* Rˣ)

theorem ps_iso : Nonempty (ps X (wild p K) δ ≅
    (par X (wild p K) δ (B0 N K)).obj ((compactInductionFunctor R (B0 N K).V (⊤ : Subgroup (GA K 0))).obj (Rep.trivial R (⊤ : Subgroup (GA K 0)) R))) :=
  ArtinAllFieldsProofs.PrincipalSeriesCompactInduction.ps_iso_aux X (wild p K) δ _

end ArtinAllFieldsProofs.BlockConjugationInduction
