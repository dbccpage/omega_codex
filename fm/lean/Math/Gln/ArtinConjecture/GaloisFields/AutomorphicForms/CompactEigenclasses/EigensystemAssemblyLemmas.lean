import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.ZeroExponent
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.core2
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem map_mem_generalisedEigenspace {ι T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (x : ι → T) (g : M →ₗ[T] M)
    {m : M} (hm : m ∈ generalisedEigenspaceOfSystem (M := M) x) : g m ∈ generalisedEigenspaceOfSystem (M := M) x := by
  have key : generalisedEigenspaceOfSystem (M := M) x ≤ (generalisedEigenspaceOfSystem (M := M) x).comap g := by
    unfold generalisedEigenspaceOfSystem
    rw [Submodule.comap_iInf]
    refine iInf_mono fun p => iSup_le fun k => ?_
    intro y hy
    rw [Submodule.mem_comap]
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Submodule.mem_torsionBy_iff] at hy ⊢
    rw [← g.map_smul, hy, g.map_zero]
  exact key hm

theorem van (h2a : C2a) (h2b : C2b) (h4 : C4z) (hP : CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B)
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) (hex : M.l.ex = 0) (i : ℕ) (h3 : X3 M i = ⊥) : X1 M i = ⊥ := by
  obtain ⟨infl, hinj, hmap, -, -⟩ := h4 hP D Uw S A M hex i
  obtain ⟨cl, hr, hcl, hhr, hlin, -, -, -⟩ := h2a hP D Uw S A M i
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨y, hy, hyx⟩ := h2b hP D Uw S A M i cl hr hcl hhr _ (hmap x hx)
  rw [h3, Submodule.mem_bot] at hy
  subst hy
  have h := hlin 0 (zero_mem _) 0 (zero_mem _) 1
  rw [smul_zero, add_zero, map_one, one_smul] at h
  have h0 : cl (hr 0) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  exact hinj hx (zero_mem _) (by rw [← hyx, h0, map_zero])

end ArtinGaloisProofs.core2
