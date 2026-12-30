import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.SphericalEigenvectorAnyLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def CpF {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) (i : ℕ) (c : Frm' M) : Prop :=
  AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) c ∧ AutomorphicCohomology.HasFormDegree i c ∧ AutomorphicCohomology.dExt M.u.w c = 0 ∧ AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ c
def EigenclassIsHarmonic₂ : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] Frm' M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  ∀ x : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i, (∀ p, M.x p • x = 0) → ∃ y ∈ X3 M i, cl (hr y) = x
def ClassMapClausesForAll : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] Frm' M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
    (∀ y ∈ X3 M i, ∀ y' ∈ X3 M i, ∀ s : ℂ, cl (hr (s • y + y')) = algebraMap ℂ M.T s • cl (hr y) + cl (hr y')) ∧
    Set.InjOn (fun y => cl (hr y)) (X3 M i) ∧ ∀ y ∈ X3 M i, cl (hr y) ∈ X2 M i
def CptRep : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i),
  AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → ∀ x ∈ X2 M i, ∃ c, CpF M i c ∧ cl c = x
def CompactSupportHarmonicPairing : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] Frm' M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  (∀ c c' c'' (s : ℂ), CpF M i c → CpF M i c' → CpF M i c'' → cl c'' = algebraMap ℂ M.T s • cl c + cl c' → ∀ y ∈ X3 M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c'' (hr y) = s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c' (hr y)) ∧
  (∀ c, CpF M i c → ∀ y ∈ X3 M i, cl c = cl (hr y) → ∀ y' ∈ X3 M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y') = AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y')) ∧
  (∀ c c' t, CpF M i c → CpF M i c' → cl c' = t • cl c → ∀ y ∈ X3 M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c' (hr y) = thA D M.S0 (M.n + 1) A t * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y)) ∧
  (∀ c, CpF M i c → ∀ y ∈ X3 M i, ∀ y' ∈ X3 M i, ∀ s : ℂ,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr (s • y + y')) = (starRingEnd ℂ) s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y')) ∧
  ∀ y ∈ X3 M i, AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y) = 0 → y = 0
def CuspidalPartFiniteDimensional : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ),
  ∃ (m : ℕ) (v : Fin m → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i), ∀ x ∈ X2 M i, ∃ z : Fin m → ℂ, x = ∑ j, algebraMap ℂ M.T (z j) • v j
def HarmonicSurjectiveOfParts : Prop := ClassMapClausesForAll → EigenclassIsHarmonic₂ → CptRep → CompactSupportHarmonicPairing → CuspidalPartFiniteDimensional → C2b
end ArtinGalois.HarmonicCochainModel
