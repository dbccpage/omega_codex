import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootFunctional

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanWhittakerIntegrals
variable {n : ℕ}
def antiholomorphicLeftField (a b : Fin n) (f : GL (Fin n) ℂ → ℂ) (g : GL (Fin n) ℂ) : ℂ := (lfl (single a b 1) f g + I * lfl (single a b I) f g) / 2
def IsIteratedDerivativeAtOne (p q : Fin n) (k : ℕ) (ℓ : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f, Sm f → ℓ f = ((antiholomorphicLeftField q p)^[k] f) 1
def adL (n : ℕ) (p q : Fin n) (k : ℕ) (L : List CharacterEntry) : List CharacterEntry := List.ofFn fun i : Fin n => L.getD i 0 + if i = p then (-(k : ℤ), (k : ℂ) / 2) else if i = q then ((k : ℤ), -(k : ℂ) / 2) else 0

def SimpleRootConstantFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ), IsSelfDualMeasure μ → c ≠ 0 → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → ∀ L₀ : List CharacterEntry, ∃ (e : 𝕜ˣ) (ε : ℂ), ε ≠ 0 ∧ ∀ (L : List CharacterEntry) ℓ (a : ℂ), (∀ j, (L.getD j 0).1 = (L₀.getD j 0).1) →
  IsSimpleRootFunctional μ p q ρ (L.getD p 0 - L.getD q 0) ℓ → (∀ f ∈ NormalisedPrincipalSeries L, lam μ c (swL n p q L) (functionalRightTranslate ℓ f) = a * lam μ c L f) → a = ε * ch (-(L.getD p 0 - L.getD q 0).1, 1 - (L.getD p 0 - L.getD q 0).2) e * iR 𝕜 (L.getD p 0 - L.getD q 0)
def St_D : Prop := ∀ (n : ℕ) (p q : Fin n) (k : ℕ), (∃ ℓ, IsIteratedDerivativeAtOne p q k ℓ) ∧ ∀ ℓ, IsIteratedDerivativeAtOne p q k ℓ → (∀ L, Ctk (NormalisedPrincipalSeries L) ℓ) ∧ ∀ f, Sm f → functionalRightTranslate ℓ f = (antiholomorphicLeftField q p)^[k] f
def BolLemma : Prop := ∀ (n : ℕ) (p q : Fin n) (k : ℕ) (L : List CharacterEntry) ℓ, p.val + 1 = q.val → 0 < k → rB ℂ (L.getD q 0) - rB ℂ (L.getD p 0) = k → IsIteratedDerivativeAtOne p q k ℓ → IsBorelEquivariantFunctional (adL n p q k L) (NormalisedPrincipalSeries L) ℓ
def St_ND0 : Prop := ∀ (μ : Measure ℂ) (n : ℕ) (c : ℂ) (p q : Fin n) (ρ : ℝ → ℝ) (k : ℕ) (L : List CharacterEntry) ℓ ℓ₀, IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → 0 < k → rB ℂ (L.getD q 0) - rB ℂ (L.getD p 0) = k → 0 < (rA ℂ (L.getD p 0) - rA ℂ (L.getD q 0)).re →
  IsIteratedDerivativeAtOne p q k ℓ → IsSimpleRootFunctional μ p q ρ ((adL n p q k L).getD p 0 - (adL n p q k L).getD q 0) ℓ₀ → ∀ f ∈ NormalisedPrincipalSeries L, functionalRightTranslate ℓ₀ (functionalRightTranslate ℓ f) = 0
def HolomorphicFamilyDivisionByParameter : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (v : Fin n → ℂ) (H : ℂ → GL (Fin n) 𝕜 → ℂ), HS H → (∀ s, H s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) → H 0 = 0 → ∃ G : ℂ → GL (Fin n) 𝕜 → ℂ, HS G ∧ (∀ s, G s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) ∧ ∀ s, H s = s • G s
def ReciprocalGammaFactorSimpleZeros : Prop := ∀ (i : ℤ) (z : ℂ), iR ℂ (i, z) = 0 → deriv (fun s => iR ℂ (i, z + s)) 0 ≠ 0
def ExponentRepairing : Prop := ∀ (μ : Measure ℂ) (c : ℂ), IsSelfDualMeasure μ → c ≠ 0 → ∀ (A B : List CharacterEntry) (x x' y y' : CharacterEntry), IsLinkedBelow ℂ x x' → rA ℂ y = rA ℂ x' → rB ℂ y = rB ℂ x → rA ℂ y' = rA ℂ x → rB ℂ y' = rB ℂ x' →
  Sub μ (A.length + B.length + 2) c (A ++ y :: y' :: B) (A ++ x :: x' :: B)
def WhittakerPermutationUnlinked : Prop := ∀ (μ : Measure ℂ) (c : ℂ), IsSelfDualMeasure μ → c ≠ 0 → ∀ L L' : List CharacterEntry, L'.Perm L → (∀ x ∈ L, ∀ y ∈ L, ¬ IsLinkedBelow ℂ x y) → Sub μ L.length c L' L
def ExponentSortingStep : Prop := ∀ (μ : Measure ℂ) (c : ℂ), IsSelfDualMeasure μ → c ≠ 0 → ∀ L : List CharacterEntry, (∃ x ∈ L, ∃ y ∈ L, IsLinkedBelow ℂ x y) → ∃ L₃ : List CharacterEntry, L₃.length = L.length ∧ Sub μ L.length c L₃ L ∧
  (L₃ : Multiset CharacterEntry).map (rA ℂ) = (L : Multiset CharacterEntry).map (rA ℂ) ∧ (L₃ : Multiset CharacterEntry).map (rB ℂ) = (L : Multiset CharacterEntry).map (rB ℂ) ∧ (L.map fun x => x.1 ^ 2).sum < (L₃.map fun x => x.1 ^ 2).sum

end GeneralLinearForms.JacquetFunctionals
