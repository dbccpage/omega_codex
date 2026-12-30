import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.ZeroExponent
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.c3
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem bottomDegree_eq_beta {B : Base} (D : Datum B) (n : ℕ) (hN : D.N = n + 1) : AutomorphicCohomology.cohomologyBottomDegree D.K (n + 1) = D.β := by
  unfold AutomorphicCohomology.cohomologyBottomDegree Datum.β
  rw [hN]
  congr 1
  rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun x _ => IsTotallyComplex.isComplex x), Finset.card_univ]

theorem component_mem_subspace_of_mem_degreePiece {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) {i : ℕ} {y : M.u.M.Y} (hy : y ∈ X3 M i) :
    ∀ p, M.u.i y p ∈ M.Zs := fun p =>
  (Submodule.mem_pi.mp (Submodule.mem_comap.mp hy.1.1)) p (Set.mem_univ _)

theorem mem_deg {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) {i : ℕ} {y : M.u.M.Y} (hy : y ∈ X3 M i) :
    ∀ p, p.1.card ≠ i → M.u.i y p = 0 := fun p hp => by
  have h2 := hy.1.2
  rw [SetLike.mem_coe, Submodule.mem_iInf] at h2
  have h3 := h2 p
  rw [Submodule.mem_iInf] at h3
  have h4 := h3 hp
  rw [LinearMap.mem_ker] at h4
  exact h4

theorem low (h : CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B) {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) (i : ℕ) (hi : i < D.β) : X3 M i = ⊥ := by
  have hW : ArtinGalois.ArchimedeanStandardDatum.WtN := h.1.2.2.2.2.1
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  by_contra hy0
  have w := (hW AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds D.K M.n M.l M.u M.Zs _ y M.cor hy0 (component_mem_subspace_of_mem_degreePiece M hy)).2
  have hne : M.u.i y ≠ 0 := fun e => hy0 (M.u.harm.inj (by rw [e, map_zero]))
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
  have hc : p.1.card = i := by
    by_contra hc
    exact hp (mem_deg M hy p hc)
  have hq := (w p hp).1
  rw [bottomDegree_eq_beta D M.n M.hN] at hq
  omega
end ArtinGaloisProofs.c3
