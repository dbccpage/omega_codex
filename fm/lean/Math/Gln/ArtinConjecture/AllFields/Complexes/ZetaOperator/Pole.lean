import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
import Gln.ArtinConjecture.AllFields.Chains.Duality
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

theorem pole {H : Hyp n R X S} (h : H.Ok 1) (ch : (p : R) = 0) {τ : Chr q K} (hτ : IsRetr p S τ) {c : Ker (n + 1) (n + 1) K R} (hc : X.IsKernel c)
    {la : (Af K)ˣ → R} (cl : IsClassFn S la) (k : KillsJ S la) :
    Htpy R 0 (norm R q (H.red τ ∅) ∘ X.zeta S c la _ ∘ inc (H.high 1 .univ) _) 0 :=
  have : NeZero q := ⟨hτ.pow.elim fun _ e => e ▸ pow_ne_zero _ (NeZero.ne p)⟩
  Pol.pole h ch hτ hc cl k

end ArtinAllFields.Zeta
