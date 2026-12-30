import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.BMid
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def lam {n : ℕ} (i : ℕ) {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) R :=
  (exteriorPowerMatrix₂ i A).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
def ExteriorTwistWeilDeligne : Prop := ∀ (p b κ i : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p (2 * b + 1)), 0 < κ → 0 < i → i < 2 * b + 1 →
  IsCrystallineRep H U → (∀ γ, HasHodgeTateWeightMultiset H U γ (stepWeights b κ)) → IsCrystallineRep H (TwistedExteriorPower κ i U) ∧
  (∀ γ, ∃ M, HasHodgeTateWeightMultiset H (TwistedExteriorPower κ i U) γ M ∧ (∀ m ∈ M, m ≤ 0) ∧ M.count 0 = 1) ∧ UnrQuot H (TwistedExteriorPower κ i U) ≤ 1 ∧
  ∀ r, PadicHodge.IsWeilDeligneRepOf H U r 0 → ∃ r', PadicHodge.IsWeilDeligneRepOf H (TwistedExteriorPower κ i U) r' 0 ∧ ∀ γ ∈ H, ∀ f, PadicHodge.Deg γ 0 f →
    r' γ = ((p : PadicAlgClosure p) ^ (f * (κ * i * (2 * b + 1 - i) / 2)))⁻¹ • lam i (r γ)
def SlopesUniq : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n),
  (∀ r N r' N', PadicHodge.IsWeilDeligneRepOf H U r N → PadicHodge.IsWeilDeligneRepOf H U r' N' → ∀ γ ∈ H, ∀ a b, PadicHodge.Deg γ a b → (r γ).charpoly = (r' γ).charpoly) ∧
  (∀ r N, PadicHodge.IsWeilDeligneRepOf H U r N → ∃ s, Slopes H U s) ∧ (∀ s s', Slopes H U s → Slopes H U s' → s = s') ∧
  ∀ (U' : LocalGaloisMatrixFunction p n) (X : GL (Fin n) (PadicAlgClosure p)) s, (∀ g ∈ H, U' g = X * U g * X⁻¹) → Slopes H U s → Slopes H U' s
def PotCrystallineHasWeilDeligne : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H H' : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n), IsContinuousRepOnOpenSubgroup H U → H' ≤ H → IsCrystallineRep H' U →
  ∃ r, PadicHodge.IsWeilDeligneRepOf H U r 0
def ExteriorTwistCrystallineAlgebra : Prop := ∀ (p n i c : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (A : Type) [CommRing A] [Algebra E A] [FiniteDimensional E A]
  (H : Subgroup (Γ p)) (U : Γ p → GL (Fin n) A) (e : Γ p → E)
  (W : Γ p → GL (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) A), FiniteDimensional ℚ_[p] E → IsCrystallineOverFiniteAlgebra E A H U →
  (∀ g, (e g : PadicAlgClosure p) = (localCyclotomicCharacter g : PadicAlgClosure p) ^ c) → (∀ g ∈ H, (W g).val = e g • lam i (U g).val) → IsCrystallineOverFiniteAlgebra E A H W
def ArtinianInertiaCoinvariantsFree : Prop := ∀ (p m r : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (A : Type) [CommRing A] [Algebra E A] [FiniteDimensional E A]
  [IsLocalRing A] (π : A →ₐ[E] PadicAlgClosure p) (H : Subgroup (Γ p)) (W : Γ p → GL (Fin m) A), FiniteDimensional ℚ_[p] E → IsCrystallineOverFiniteAlgebra E A H W →
  (∀ γ M, HasHodgeTateWeightMultiset H (fun g => Matrix.GeneralLinearGroup.map (π : A →+* PadicAlgClosure p) (W g)) γ M → ∀ x ∈ M, x ≤ 0) →
  r + UnrQuot H (fun g => Matrix.GeneralLinearGroup.map (π : A →+* PadicAlgClosure p) (W g)) = m →
  ∀ (g : Fin (r + 1) → Γ p) (row col : Fin (r + 1) → Fin m), (∀ t, g t ∈ H ∧ PadicHodge.Deg (g t) 0 0) →
    (Matrix.of fun a t => ((W (g t)).val - 1) (row a) (col t)).det = 0
def UnrOnComp : Prop := ∀ (p b κ i : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (ρ₁ ρ₂ : AutomorphyLiftingStatement.Rep (2 * b + 1) (AutomorphyLiftingStatement.Ol p)), IsPadicPlace p k P →
  0 < κ → 0 < i → i < 2 * b + 1 → Connect k P ρ₁ ρ₂ → ArtinGalois.BEnd.StepAt k P b κ (AutomorphyLiftingStatement.gen ρ₁) → ∀ j, Ind j P →
  UnrQuot (localGaloisSubgroup j k P) (TwistedExteriorPower κ i (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen ρ₁))) = UnrQuot (localGaloisSubgroup j k P) (TwistedExteriorPower κ i (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen ρ₂)))
def CoinvariantsFreeOfSlopesUnique : Prop := LemmaB1_4 → SlopesUniq → PotCrystallineHasWeilDeligne → ArtinianInertiaCoinvariantsFree
def UnramifiedOnComponentOfKisin : Prop := KisinCrystallineLiftingRings → ExteriorTwistWeilDeligne → ExteriorTwistCrystallineAlgebra → ArtinianInertiaCoinvariantsFree → UnrOnComp
def ComponentBreakOfUnramifiedOnComponent : Prop := LemmaB1_4 → SlopesRes → SlopesUniq → PotCrystallineHasWeilDeligne → ExteriorTwistWeilDeligne → UnrOnComp → LemmaB5_2
def BreakUnitOfSlopesUnique : Prop := LemmaB1_4 → SlopesUniq → ExteriorTwistWeilDeligne → BreakUnit
end ArtinGalois.AutomorphyLiftingGlobalData
