import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Classical in
def reduceModPrimePow₃ (PP : ValuationSubring Qb) (p c : ℕ) (a : Qb) : PP ⧸ Ideal.span {((p : PP) ^ c)} :=
  if h : a ∈ PP then Ideal.Quotient.mk _ ⟨a, h⟩ else 0

def EigIs {N : Type} [Field N] {n : ℕ} (ι : Qb →+* AlgebraicClosure N)
    (M : Matrix (Fin n) (Fin n) N) (A : Multiset Qb) : Prop :=
  M.charpoly.map (algebraMap N (AlgebraicClosure N)) = (A.map fun a => Polynomial.X - Polynomial.C (ι a)).prod

open Classical in
def UnitRootPart : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (N : Type) [Field N] [Algebra ℚ_[l] N] [FiniteDimensional ℚ_[l] N] [TopologicalSpace N]
    [IsModuleTopology ℚ_[l] N] (ι : HR.Qb →+* AlgebraicClosure N)
    (PP : ValuationSubring HR.Qb), PP.valuation (p : HR.Qb) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) N),
    (∀ i j, Continuous fun g => (W g : Matrix (Fin n) (Fin n) N) i j) →
    (∀ g i j, IsIntegralOverPadicInt l ((W g : Matrix (Fin n) (Fin n) N) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → W g = 1) →
    (∃ s₀ : ValuationSubring (HE.Cl K), s₀ ≠ ⊤ ∧ HE.below s₀ ∉ S ∧ ∃ g₀, HE.FrobAt g₀ s₀ ∧
      ∃ A : Multiset HR.Qb, EigIs ι (W g₀ : Matrix (Fin n) (Fin n) N) A) →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.FrobAt g s →
      ∃ A : Multiset HR.Qb, EigIs ι (W g : Matrix (Fin n) (Fin n) N) A) ∧
    ∃ (S' : Set (ValuationSubring K)) (m Ne : ℕ), S'.Finite ∧ 1 ≤ Ne ∧ ∀ c : ℕ, 1 ≤ c →
      ∃ (Nc : Subgroup (HE.GK K)) (m' : ℕ)
        (U₁ : HE.GK K →* Matrix.GeneralLinearGroup (Fin (m + m')) (PP ⧸ Ideal.span {((p : PP) ^ c)}))
        (U₂ : HE.GK K →* Matrix.GeneralLinearGroup (Fin m') (PP ⧸ Ideal.span {((p : PP) ^ c)})),
        IsOpen (Nc : Set (HE.GK K)) ∧ Nc.Normal ∧ (∀ g ∈ Nc, U₁ g = 1 ∧ U₂ g = 1) ∧
        (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S' → ∀ g, HE.InertAt g s → g ∈ Nc) ∧
        ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S' → ∀ (d : ℕ), HE.DegIs p s d →
          ∀ g, HE.FrobAt g s → ∀ A : Multiset HR.Qb, EigIs ι (W g⁻¹ : Matrix (Fin n) (Fin n) N) A →
            (U₁ g⁻¹ : Matrix (Fin (m + m')) (Fin (m + m')) _).charpoly =
              ((A.filter fun a => PP.valuation a = 1).map fun a => Polynomial.X - Polynomial.C (reduceModPrimePow₃ PP p c a)).prod *
                (U₂ g⁻¹ : Matrix (Fin m') (Fin m') _).charpoly ∧
            ∀ a ∈ A, PP.valuation a ≠ 1 →
              PP.valuation (a ^ Ne) ≤ PP.valuation ((p : HR.Qb) ^ d) ∨
                PP.valuation ((a ^ Ne)⁻¹) ≤ PP.valuation ((p : HR.Qb) ^ d)

end HR
end G
end PadicSections
