import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.Statements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.SatakeMultiplicativeStatements

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.SatakeNonzeroParameters
open NumberField Filter ArtinGalois.SmallHeckeOperators ArtinGalois.SmallOperatorLemmas ArtinGalois.SatakeMultiplicativity
open scoped Classical

def HasNonzeroParametersOn {K : Type} [Field K] [NumberField K] (N : ℕ) (T : Finset (RamanujanSelberg.Pl K)) (x : Pt K) : Prop :=
  ∀ w ∈ T, (x w).card = N ∧ (0 : ℂ) ∉ x w

def FarUnionLaurentTorus : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℂ) (Z : Set (Fin d → ℂ)) (Zs : ℕ → Set (Fin d → ℂ)), (∀ i, x i ≠ 0) →
    IsCompact Z → (∀ z ∈ Z, ∀ i, z i ≠ 0) → Z ⊆ ⋃ j, Zs j → (∀ j, Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev (Zs j) x) →
    Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev Z x

def FarUnionHeckeNonzero : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) (Z : Set (Pt K)) (Zs : ℕ → Set (Pt K)) (x : Pt K),
    IsHeckePointAt N V x → (∀ z ∈ Z, IsHeckePointAt N V z) →
    @IsCompact (Pt K) (heckeWeakTopology K N V) Z → (∀ z ∈ Z, ∀ h : HeckeAlgebraAt K N V, ‖h.1.ev z‖ ≤ h.1.l1) →
    Z ⊆ ⋃ j, Zs j → (∀ j, Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) (Zs j) x) →
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) Z x

def SatakeMulNonzero : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (h1 h2 : SphericalHeckeElement K N), ∃ h : SphericalHeckeElement K N, h.S = h1.S ∪ h2.S ∧
    (∀ x : Pt K, HasNonzeroParametersOn N h.S x → h.ev x = h1.ev x * h2.ev x) ∧ h.sz ≤ h1.sz * h2.sz ∧ h.l1 ≤ h1.l1 * h2.l1

def HeckeLaurentNormComparisonCostNonzero : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (T : Finset (RamanujanSelberg.Pl K)) (d : ℕ) (e : Fin d ≃ (T × Fin N)),
    ∃ C : ℕ, ∀ p : MvLaurentPolynomial₂ d,
      (∀ σ : T → Equiv.Perm (Fin N), ∀ z : T × Fin N → ℂ,
        p.ev (fun k => z ((e k).1, σ (e k).1 (e k).2)) = p.ev (fun k => z (e k))) →
      ∃ h : SphericalHeckeElement K N, h.S = T ∧ h.cost ≤ C * p.cost ∧
        ∀ x : Pt K, HasNonzeroParametersOn N T x → h.ev x = p.ev (fun k => par x (e k).1 (e k).2)

def FarUnionHeckeOfSatake : Prop := SatakeMulNonzero → FarUnionHeckeNonzero

def L3n : Prop :=
  L2 → FarUnionLaurentTorus → FarUnionHeckeNonzero → CountForms →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) (Z : Set (Pt K)) (x : Pt K),
    Large V → @IsCompact (Pt K) (heckeWeakTopology K N V) Z → (∀ z ∈ Z, IsHeckePointAt N V z ∧ Eis z) →
    (∀ z ∈ Z, ∀ h : HeckeAlgebraAt K N V, ‖h.1.ev z‖ ≤ h.1.l1) → IsHeckePointAt N V x → ¬ Eis x →
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) Z x

def SmallHeckeOperatorOfSatake : Prop := HeckeLaurentNormComparisonCostNonzero → SatakeMulNonzero → L3n

end ArtinGalois.SatakeNonzeroParameters

end
