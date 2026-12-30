import Gln.ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.Defs
set_option autoImplicit false
open Filter NumberField
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsProofs.Top DworkFamily.St

def GaloisEigensystemBalanced : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ)
  (r : Rep p N) (k : (K →+* Ql p) → Fin N → ℤ), IsRep K r → IsOrdinaryRegularWeight K r k → IrrOpen K r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K P r) →
  ∀ c : RamanujanSelberg.Pl K → ℕ → ℂ,
    (∀ᶠ v in cofinite, ∃ (P : Ideal Zb) (A : Multiset ℂ), P.IsMaximal ∧ (p : Zb) ∉ P ∧
      v.asIdeal = P.under (𝓞 K) ∧ RegularReciprocity.St.MatchAt ι 0 r P v A ∧ ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) →
    Bal N c

end ArtinAllFieldsProofs.P3_11
