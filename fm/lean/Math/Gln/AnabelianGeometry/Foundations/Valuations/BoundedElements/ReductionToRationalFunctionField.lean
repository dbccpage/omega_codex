import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.NorthcottReduction

open PadicSections.G.ThetaVarieties

abbrev MvRatFuncZMod (p d : ℕ) : Type := FractionRing (MvPolynomial (Fin d) (ZMod p))

def FiniteOverRationalFunctionField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    ∃ (d : ℕ) (φ : MvRatFuncZMod p d →+* K), @FiniteDimensional (MvRatFuncZMod p d) K _ _ φ.toAlgebra.toModule

def NorthcottRationalFunctionField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    [IsAlgClosure (MvRatFuncZMod p d) k] (S : Finset k) (δ : ℕ),
  {t : k | (minpoly (MvRatFuncZMod p d) t).natDegree ≤ δ ∧ ∃ y₀ y₁ : k, y₀ ≠ 0 ∧ t * y₀ = y₁ ∧
    ∀ w : ValuationSubring k, (∃ γ ∈ S, w.valuation y₀ ≤ w.valuation γ) ∧
      ∃ γ ∈ S, w.valuation y₁ ≤ w.valuation γ}.Finite

theorem natDegree_minpoly_le_mul_finrank {K0 K k : Type} [Field K0] [Field K] [Field k] [Algebra K0 K] [Algebra K k]
    [Algebra K0 k] [IsScalarTower K0 K k] [FiniteDimensional K0 K] (t : k) (ht : IsIntegral K t) :
    (minpoly K0 t).natDegree ≤ (minpoly K t).natDegree * Module.finrank K0 K := by
  let L := IntermediateField.adjoin K ({t} : Set k)
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional ht
  haveI : FiniteDimensional K0 L := Module.Finite.trans K L
  haveI : IsScalarTower K0 L k := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  have h1 : Module.finrank K L = (minpoly K t).natDegree := IntermediateField.adjoin.finrank ht
  let x : L := ⟨t, IntermediateField.mem_adjoin_simple_self K t⟩
  have h2 : minpoly K0 x = minpoly K0 t := by
    rw [← minpoly.algebraMap_eq (algebraMap L k).injective x]; rfl
  have h3 : (minpoly K0 x).natDegree ≤ Module.finrank K0 L := minpoly.natDegree_le x
  have h4 := Module.finrank_mul_finrank K0 K L
  rw [h2] at h3
  calc (minpoly K0 t).natDegree ≤ Module.finrank K0 L := h3
    _ = (minpoly K t).natDegree * Module.finrank K0 K := by rw [← h4, h1, mul_comm]

theorem Nc_of_northcottRationalFunctionField (h1 : FiniteOverRationalFunctionField) (h2 : NorthcottRationalFunctionField) : BoundedElementsStatement₂ := by
  intro p _ K k _ _ _ _ _ hfg S δ
  obtain ⟨d, φ, hfin⟩ := h1 p K hfg
  letI : Algebra (MvRatFuncZMod p d) K := φ.toAlgebra
  letI : Algebra (MvRatFuncZMod p d) k := ((algebraMap K k).comp φ).toAlgebra
  haveI : IsScalarTower (MvRatFuncZMod p d) K k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional (MvRatFuncZMod p d) K := hfin
  haveI : Algebra.IsAlgebraic K k := IsAlgClosure.isAlgebraic
  haveI : Algebra.IsAlgebraic (MvRatFuncZMod p d) k := Algebra.IsAlgebraic.trans (MvRatFuncZMod p d) K k
  haveI : IsAlgClosure (MvRatFuncZMod p d) k := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  refine (h2 p d k S (δ * Module.finrank (MvRatFuncZMod p d) K)).subset ?_
  rintro t ⟨hdeg, rest⟩
  refine ⟨?_, rest⟩
  have ht : IsIntegral K t := Algebra.IsIntegral.isIntegral t
  exact (natDegree_minpoly_le_mul_finrank (K0 := MvRatFuncZMod p d) t ht).trans (Nat.mul_le_mul_right _ hdeg)

end PadicSections.G.NorthcottReduction
