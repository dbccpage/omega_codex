import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

def ST.comp_dim : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p}
    (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w) X ρ →
    ((C.N ^ 2 + Module.finrank ℚ_[p] 𝒦 * (C.N * (C.N - 1) / 2) + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim X

def ST.componentHasPoint : Prop := ∀ (𝒦 : PField p) {n : ℕ} (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) {E : PField p} (X : Dom E)
  (ρ : 𝒦.fixingSubgroup → Mat n X), IsComp 𝒦 m X ρ → Nonempty X.Pt

def ST.componentBaseChangeDimension : Prop := ∀ (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {n : ℕ} (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) {E : PField p}
  (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat n X), IsComp 𝒦 m X ρ → ∀ E₁ : PField p, E ≤ E₁ → FiniteDimensional ℚ_[p] E₁ →
    ∃ (X₁ : Dom E₁) (ρ₁ : 𝒦.fixingSubgroup → Mat n X₁), IsComp 𝒦 m X₁ ρ₁ ∧ ringKrullDim X₁ ≤ ringKrullDim X

def ST.componentKisinQuotient : Prop := ∀ (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {n : ℕ} (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) {E : PField p},
  FiniteDimensional ℚ_[p] E → ∀ (kr : KisinCrystallineLiftingRing 𝒦 n m E) (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat n X), IsComp 𝒦 m X ρ →
    ∃ 𝔮 ∈ minimalPrimes kr.R, ringKrullDim (kr.R ⧸ 𝔮) ≤ ringKrullDim X

def ST.kisinRingComponentDimLowerBound : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb)
    (j : DworkFamily.St.Qb →+* PadicAlgCl p) (h : LocalLiftingRing.HodgeTateWeightFamily p), FiniteDimensional ℚ_[p] 𝒦 → Presents 𝒦 k P j →
  (∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
    (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)))) →
  C.N ^ 2 + Module.finrank ℚ_[p] 𝒦 * (C.N * (C.N - 1) / 2) ≤ PerfectRingCohomology.dm C.N k P h →
  ∃ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ E ≥ E₀, FiniteDimensional ℚ_[p] E →
    ∀ (kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E), ∀ 𝔮 ∈ minimalPrimes kr.R,
      ((C.N ^ 2 + Module.finrank ℚ_[p] 𝒦 * (C.N * (C.N - 1) / 2) + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (kr.R ⧸ 𝔮)

def ST.hodgeTateNumbersEqWeights : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb)
    (j : DworkFamily.St.Qb →+* PadicAlgCl p) (h : LocalLiftingRing.HodgeTateWeightFamily p), FiniteDimensional ℚ_[p] 𝒦 → Presents 𝒦 k P j →
  (∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
    (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)))) →
  ∀ V : PadicHodge.LRep p C.N, IsCrys 𝒦 (hodge C w) V → IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val) →
  C.N ^ 2 + Module.finrank ℚ_[p] 𝒦 * (C.N * (C.N - 1) / 2) ≤ PerfectRingCohomology.dm C.N k P h

end ArtinAllFieldsProofs.CrystallinePath
