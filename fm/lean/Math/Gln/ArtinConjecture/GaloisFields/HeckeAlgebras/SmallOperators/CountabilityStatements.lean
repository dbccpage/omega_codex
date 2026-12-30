import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.Statements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.NonzeroParameterStatements

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.SmallHeckeFormCount
open NumberField Filter ArtinGalois.SmallHeckeOperators ArtinGalois.SmallOperatorLemmas ArtinGalois.SatakeNonzeroParameters

def CountFormsN : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : Set (RamanujanSelberg.Form K), C.Countable ∧ ∀ ρ : RamanujanSelberg.Form K, ∃ ρ' ∈ C, ∃ t : ℝ,
    ρ'.n = ρ.n ∧ ∀ᶠ w in cofinite, ∀ a : Multiset ℂ, RamanujanSelberg.Sat w ρ.φ a → (∃ b, RamanujanSelberg.Sat w ρ'.φ b) ∧
      ∀ b, RamanujanSelberg.Sat w ρ'.φ b → a = b.map (· * (RamanujanSelberg.q w : ℂ) ^ (-(t * Complex.I)))

def SmallHeckeOperatorOfCount : Prop :=
  L2 → FarUnionLaurentTorus → FarUnionHeckeNonzero → CountFormsN →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) (Z : Set (Pt K)) (x : Pt K),
    Large V → @IsCompact (Pt K) (heckeWeakTopology K N V) Z → (∀ z ∈ Z, IsHeckePointAt N V z ∧ Eis z) →
    (∀ z ∈ Z, ∀ h : HeckeAlgebraAt K N V, ‖h.1.ev z‖ ≤ h.1.l1) → IsHeckePointAt N V x → ¬ Eis x →
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) Z x

def SmallHeckeOperatorOfSatakeCount : Prop := HeckeLaurentNormComparisonCostNonzero → SatakeMulNonzero → SmallHeckeOperatorOfCount

end ArtinGalois.SmallHeckeFormCount

end
