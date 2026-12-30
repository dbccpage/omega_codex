import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.Model
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.PairingHeckeAdjoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel ThetaMeasures.Z
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def IsCompactClosedForm {Q : ThetaMeasures.NumberFieldWithRank} [IsTotallyComplex Q.K] {Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K))}
    {S : Set (RamanujanSelberg.Pl Q.K)} {A : RamanujanSelberg.Pl Q.K → Multiset ℂ} (M : WeightModel Q Uw S A) (i : ℕ) (c : WeightModelForms M) : Prop :=
  AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) c ∧ AutomorphicCohomology.HasFormDegree i c ∧ AutomorphicCohomology.dExt M.u.w c = 0 ∧ AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ c
def SphericalHeckeOnHarmonic : Prop := ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ),
  ∀ y ∈ ThetaMeasures.Z.X3L M i, ∀ t, M.u.M.π.asAlgebraHom (M.a'.op t) y = ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t • y
def EigenclassIsHarmonic : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  ∀ x : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i, (∀ p, M.x p • x = 0) → ∃ y ∈ ThetaMeasures.Z.X3L M i, cl (hr y) = x
def ClassMapProperties : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
    (∀ y ∈ ThetaMeasures.Z.X3L M i, ∀ y' ∈ ThetaMeasures.Z.X3L M i, ∀ s : ℂ, cl (hr (s • y + y')) = algebraMap ℂ M.T s • cl (hr y) + cl (hr y')) ∧
    Set.InjOn (fun y => cl (hr y)) (ThetaMeasures.Z.X3L M i) ∧ ∀ y ∈ ThetaMeasures.Z.X3L M i, cl (hr y) ∈ ThetaMeasures.Z.X2L M i
def CptRepL : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i),
  AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → ∀ x ∈ ThetaMeasures.Z.X2L M i, ∃ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c ∧ cl c = x
def CompactHarmonicPairing : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  (∀ c c' c'' (s : ℂ), ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c' → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c'' → cl c'' = algebraMap ℂ M.T s • cl c + cl c' → ∀ y ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c'' (hr y) = s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c' (hr y)) ∧
  (∀ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i, cl c = cl (hr y) → ∀ y' ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y') = AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y')) ∧
  (∀ c c' t, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c' → cl c' = t • cl c → ∀ y ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c' (hr y) = ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y)) ∧
  (∀ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i, ∀ y' ∈ ThetaMeasures.Z.X3L M i, ∀ s : ℂ,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr (s • y + y')) = (starRingEnd ℂ) s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y')) ∧
  ∀ y ∈ ThetaMeasures.Z.X3L M i, AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y) = 0 → y = 0
def X2FinL : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ),
  ∃ (m : ℕ) (v : Fin m → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i), ∀ x ∈ ThetaMeasures.Z.X2L M i, ∃ z : Fin m → ℂ, x = ∑ j, algebraMap ℂ M.T (z j) • v j
def NonEisML : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A),
  ¬ ArtinGalois.RCt.IsIsobaricSystem (M.n + 1) 2 M.S0 (AutomorphicCohomology.heckeEigensystemOfHom (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A))
def CptEigRepL : Prop := ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.NonEisML → CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ)
  (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl →
  ∀ x : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i, (∀ p, M.x p • x = 0) → ∃ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c ∧ cl c = x ∧
    ∀ t, ∃ b, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) b ∧ AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ b ∧
      AutomorphicCohomology.heckeActionForm (M.a'.op t) c - ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t • c = AutomorphicCohomology.dExt M.u.w b
def HarmonicEigenvectorMem : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (y : M.u.M.Y),
  LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y → (∀ p, p.1.card ≠ i → M.u.i y p = 0) →
  (∀ t, M.u.M.π.asAlgebraHom (M.a'.op t) y = ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t • y) → y ∈ ThetaMeasures.Z.X3L M i
def CompactHarmonicPairingNonHeckeClauses : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  (∀ c c' c'' (s : ℂ), ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c' → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c'' → cl c'' = algebraMap ℂ M.T s • cl c + cl c' → ∀ y ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c'' (hr y) = s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c' (hr y)) ∧
  (∀ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i, cl c = cl (hr y) → ∀ y' ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y') = AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y')) ∧
  (∀ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i, ∀ y' ∈ ThetaMeasures.Z.X3L M i, ∀ s : ℂ,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr (s • y + y')) = (starRingEnd ℂ) s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y')) ∧
  ∀ y ∈ ThetaMeasures.Z.X3L M i, AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y) = 0 → y = 0
def HeckeAdjointTransfer : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M),
  AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr → ∀ (T : MonoidAlgebra ℂ (AutomorphicCohomology.GfN Q.K M.n)) c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g (AutomorphicCohomology.heckeActionForm T c) (hr y) = AutomorphicCohomology.formInnerProduct M.u.d.g c (AutomorphicCohomology.heckeActionForm (groupAlgebraAdjoint T) (hr y))
def HeckeAdjointAction : Prop := CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M),
  AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr → ∀ c (t : M.T), ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (AutomorphicCohomology.heckeActionForm (groupAlgebraAdjoint (M.a'.op t)) (hr y)) = ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y)

def EigenclassIsHarmonicReduction : Prop := ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.NonEisML → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptEigRepL → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenvectorMem → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.EigenclassIsHarmonic
def CptRepOfL : Prop := ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.NonEisML → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptRepL
def PairNOfL : Prop := ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactHarmonicPairingNonHeckeClauses → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HeckeAdjointTransfer → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HeckeAdjointAction → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactHarmonicPairing
def HarmonicClassComparisonReduction : Prop := ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.ClassMapProperties → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.EigenclassIsHarmonic → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptRepL → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactHarmonicPairing → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.X2FinL → ThetaMeasures.Z.HarmonicClassComparison

end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
