import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.EigenclassPairing
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def groupAlgebraAdjoint {G : Type} [Group G] (T : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  T.coeff.sum fun g a => MonoidAlgebra.single g⁻¹ (starRingEnd ℂ a)
def PairingNonHeckeClauses : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] Frm' M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  (∀ c c' c'' (s : ℂ), CpF M i c → CpF M i c' → CpF M i c'' → cl c'' = algebraMap ℂ M.T s • cl c + cl c' → ∀ y ∈ X3 M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c'' (hr y) = s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c' (hr y)) ∧
  (∀ c, CpF M i c → ∀ y ∈ X3 M i, cl c = cl (hr y) → ∀ y' ∈ X3 M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y') = AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y')) ∧
  (∀ c, CpF M i c → ∀ y ∈ X3 M i, ∀ y' ∈ X3 M i, ∀ s : ℂ,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr (s • y + y')) = (starRingEnd ℂ) s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y')) ∧
  ∀ y ∈ X3 M i, AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y) = 0 → y = 0
def HeckeAdjointHarmonic : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (hr : M.u.M.Y →ₗ[ℂ] Frm' M),
  AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr → ∀ (T : MonoidAlgebra ℂ (AutomorphicCohomology.GfN D.K M.n)) c, CpF M i c → ∀ y ∈ X3 M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g (AutomorphicCohomology.heckeActionForm T c) (hr y) = AutomorphicCohomology.formInnerProduct M.u.d.g c (AutomorphicCohomology.heckeActionForm (groupAlgebraAdjoint T) (hr y))
def HeckeAdjointActsByEigenvalue : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (hr : M.u.M.Y →ₗ[ℂ] Frm' M),
  AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr → ∀ c (t : M.T), CpF M i c → ∀ y ∈ X3 M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (AutomorphicCohomology.heckeActionForm (groupAlgebraAdjoint (M.a'.op t)) (hr y)) = thA D M.S0 (M.n + 1) A t * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y)
def PairNOf : Prop := PairingNonHeckeClauses → HeckeAdjointHarmonic → HeckeAdjointActsByEigenvalue → CompactSupportHarmonicPairing
end ArtinGalois.HarmonicCochainModel
