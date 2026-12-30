import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueDifference.Statement
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HR
def FiniteLadicExtensionProperty : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (N : Type) [Field N] [Algebra ℚ_[l] N] [FiniteDimensional ℚ_[l] N] [TopologicalSpace N]
    [IsModuleTopology ℚ_[l] N] (ι : Qb →+* AlgebraicClosure N)
    (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) →
  ∀ (n : ℕ) (W : H →* Matrix.GeneralLinearGroup (Fin n) N),
    (∀ i j, Continuous fun g : H => (W g : Matrix (Fin n) (Fin n) N) i j) →
    (∀ g i j, IsIntegralOverPadicInt l ((W g : Matrix (Fin n) (Fin n) N) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g : H,
      HE.InertAt (g : HE.GK K) s → W g = 1) →
    (∃ s₀ : ValuationSubring (HE.Cl K), s₀ ≠ ⊤ ∧ HE.below s₀ ∉ S ∧ ∃ (g₀ : H) (d₀ : ℕ),
      HE.Fr p (g₀ : HE.GK K) s₀ d₀ ∧ ∃ A : Multiset Qb, EigIs ι (W g₀ : Matrix (Fin n) (Fin n) N) A) →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ (g : H) (d : ℕ),
      HE.Fr p (g : HE.GK K) s d → ∃ A : Multiset Qb, EigIs ι (W g : Matrix (Fin n) (Fin n) N) A) ∧
    ∃ (S' : Set (ValuationSubring K)) (m Ne : ℕ), S'.Finite ∧ 1 ≤ Ne ∧ ∀ c : ℕ, 1 ≤ c →
      ∃ (Nc : Subgroup (HE.GK K)) (m' : ℕ)
        (U₁ : H →* Matrix.GeneralLinearGroup (Fin (m + m')) (PP ⧸ Ideal.span {((p : PP) ^ c)}))
        (U₂ : H →* Matrix.GeneralLinearGroup (Fin m') (PP ⧸ Ideal.span {((p : PP) ^ c)})),
        HE.OpenNormalIn H Nc ∧ (∀ g : H, (g : HE.GK K) ∈ Nc → U₁ g = 1 ∧ U₂ g = 1) ∧
        (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S' → ∀ g : H,
          HE.InertAt (g : HE.GK K) s → (g : HE.GK K) ∈ Nc) ∧
        ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S' → ∀ (g : H) (d : ℕ),
          HE.Fr p (g : HE.GK K) s d →
          ∀ A : Multiset Qb, EigIs ι (W g⁻¹ : Matrix (Fin n) (Fin n) N) A →
            (U₁ g⁻¹).val.charpoly =
              ((A.filter fun a => PP.valuation a = 1).map
                fun a => Polynomial.X - Polynomial.C (reduceModPrimePow₃ PP p c a)).prod * (U₂ g⁻¹).val.charpoly ∧
            ∀ a ∈ A, PP.valuation a ≠ 1 →
              PP.valuation (a ^ Ne) ≤ PP.valuation ((p : Qb) ^ d) ∨
                PP.valuation ((a ^ Ne)⁻¹) ≤ PP.valuation ((p : Qb) ^ d)

def CharpolyFactorPow : Prop := ∀ (R : Type) [CommRing R] (m m' j : ℕ) (U₁ : Matrix (Fin (m + m')) (Fin (m + m')) R) (U₂ : Matrix (Fin m') (Fin m') R) (A : Multiset R), A.card = m →
  U₁.charpoly = (A.map fun a => Polynomial.X - Polynomial.C a).prod * U₂.charpoly → (U₁ ^ j).charpoly = (A.map fun a => Polynomial.X - Polynomial.C (a ^ j)).prod * (U₂ ^ j).charpoly
def CharacterPowerOfUnitRoot : Prop := CharpolyFactorPow → URv → FiniteLadicExtensionProperty
def EigenvalueDifferenceOfCharacterPower : Prop := FiniteLadicExtensionProperty → EigenvalueDifferenceAlmostAllPlaces
def UnitRootVariantOfUnitRootPart : Prop := UnitRootPart → URv
end PadicSections.G.FunctionFieldLanglands
