import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.Statements

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.SatakeMultiplicativity
open NumberField Filter ArtinGalois.SmallHeckeOperators ArtinGalois.SmallOperatorLemmas
open scoped Classical

def par {K : Type} [Field K] [NumberField K] (x : Pt K) (w : RamanujanSelberg.Pl K) (i : ℕ) : ℂ := (x w).toList.getD i 1

def SatMul : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (h1 h2 : SphericalHeckeElement K N), ∃ h : SphericalHeckeElement K N, h.S = h1.S ∪ h2.S ∧
    (∀ x : Pt K, (∀ w ∈ h.S, (x w).card = N) → h.ev x = h1.ev x * h2.ev x) ∧ h.sz ≤ h1.sz * h2.sz ∧ h.l1 ≤ h1.l1 * h2.l1

def HeckeLaurentNormComparisonCost : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (T : Finset (RamanujanSelberg.Pl K)) (d : ℕ) (e : Fin d ≃ (T × Fin N)),
    ∃ C : ℕ, ∀ p : MvLaurentPolynomial₂ d,
      (∀ σ : T → Equiv.Perm (Fin N), ∀ z : T × Fin N → ℂ,
        p.ev (fun k => z ((e k).1, σ (e k).1 (e k).2)) = p.ev (fun k => z (e k))) →
      ∃ h : SphericalHeckeElement K N, h.S = T ∧ h.cost ≤ C * p.cost ∧
        ∀ x : Pt K, (∀ w ∈ T, (x w).card = N) → h.ev x = p.ev (fun k => par x (e k).1 (e k).2)

def FarUnionH2 : Prop := SatMul → FarUnionH

def L3b : Prop := HeckeLaurentNormComparisonCost → SatMul → L3

end ArtinGalois.SatakeMultiplicativity

end
