import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.SiegelSets
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SiegelEisenstein.DegeneratePrincipalSeries
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.QuasiSplitUnitaryReduction
open NumberField Matrix IsDedekindDomain ArtinGalois.UGrp
open scoped QuadraticAlgebra

def IsQuasiSplitHermitian {Kp : Type} [Field Kp] [NumberField Kp] {d : Kp} {N : ℕ} (H' : Matrix (Fin N) (Fin N) (Q Kp d)) : Prop :=
  ∃ (n : ℕ) (τ : Fin N → Fin N) (wt : Fin N → ℤ), (∀ i j, H' i j = if j = τ i then 1 else 0) ∧
    Function.Injective wt ∧ (∀ i, wt (τ i) = -wt i) ∧ (∀ i, |wt i| ≤ n) ∧ ∀ z : ℤ, z ≠ 0 → |z| ≤ n → ∃ i, wt i = z

def OddUnitaryIsoQuasiSplitTotallyComplex : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)), Odd N →
  (∀ w : InfinitePlace Kp, w.IsComplex) →
  ∃ (g₀ : GL (Fin N) (Q Kp D.d)) (c : Kp) (H' : Matrix (Fin N) (Fin N) (Q Kp D.d)), c ≠ 0 ∧ IsQuasiSplitHermitian H' ∧
    star (g₀ : Matrix (Fin N) (Fin N) (Q Kp D.d)) * D.H * g₀ = (algebraMap Kp (Q Kp D.d) c) • H'

def IsUnramifiedQuadraticField {Kp : Type} [Field Kp] [NumberField Kp] (d : Kp) : Prop := ∀ v : HeightOneSpectrum (𝓞 Kp), ∃ x y : Kv v,
  (2 * x ∈ v.adicCompletionIntegers Kp ∧ x * x - algebraMap Kp (Kv v) d * y * y ∈ v.adicCompletionIntegers Kp) ∧
  Valued.v (4 * algebraMap Kp (Kv v) d * y * y) = 1

def MaximalCompactIsCompact : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ x : Kp, x * x ≠ d) → IsCompact (AdelicMaximalCompactGL (ι := ι) d : Set (GL ι (AKd d)))

def SiegelIwasawaDecompositionUnitary : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (N : ℕ), (∀ x : Kp, x * x ≠ d) → IsUnramifiedQuadraticField d →
  ∀ g ∈ ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup (starRingAut : AKd d ≃+* AKd d) N, ∃ p k, ArtinGalois.TEis.InP (starRingAut : AKd d ≃+* AKd d) p ∧
    k ∈ AdelicMaximalCompactGL (ι := Fin N ⊕ Fin N) d ∧ k ∈ ArtinGalois.UnitaryWeilRepresentation.DoubledUnitaryGroup (starRingAut : AKd d ≃+* AKd d) N ∧ g = p * k

end ArtinGalois.QuasiSplitUnitaryReduction
