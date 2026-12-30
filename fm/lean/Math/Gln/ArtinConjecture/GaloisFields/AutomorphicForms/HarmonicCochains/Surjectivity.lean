import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.EigenclassPairing
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.PositivePairing
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.c2b
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
theorem x2_nil {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) (i : ℕ)
    {x : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i} (hx : x ∈ X2 M i) (p) : ∃ k : ℕ, M.x p ^ k • x = 0 := by
  have h1 := (Submodule.mem_iInf _).1 hx p
  have hdir : Directed (· ≤ ·) fun k : ℕ => Submodule.torsionBy M.T (AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (M.x p ^ k) := by
    intro a b
    refine ⟨a + b, fun z hz => ?_, fun z hz => ?_⟩ <;> rw [Submodule.mem_torsionBy_iff] at hz ⊢
    · rw [pow_add, mul_comm, mul_smul, hz, smul_zero]
    · rw [pow_add, mul_smul, hz, smul_zero]
  obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 h1
  exact ⟨k, (Submodule.mem_torsionBy_iff _ _).1 hk⟩
end ArtinGaloisProofs.c2b
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem harmonicSurjectiveOfParts_holds : ArtinGalois.HarmonicCochainModel.HarmonicSurjectiveOfParts := by
  intro hA hE hR hP hF hIn B D Uw S A M i cl hr hcl hhr
  obtain ⟨hlin, hinj, hmem⟩ := hA hIn D Uw S A M i cl hr hcl hhr
  obtain ⟨P1, P2, P3, P5, P4⟩ := hP hIn D Uw S A M i cl hr hcl hhr
  have rep := hR hIn D Uw S A M i cl hcl
  let rc : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i → Frm' M := fun z => if h : z ∈ X2 M i then Classical.choose (rep z h) else 0
  have hrc : ∀ z ∈ X2 M i, CpF M i (rc z) ∧ cl (rc z) = z := fun z h => by
    simp only [rc, dif_pos h]; exact Classical.choose_spec (rep z h)
  refine ArtinGaloisProofs.c2b.fill (X2 M i) (X3 M i) M.x (thA D M.S0 (M.n + 1) A) (fun y => cl (hr y))
    (fun z y => AutomorphicCohomology.formInnerProduct M.u.d.g (rc z) (hr y)) (hF hIn D Uw S A M i) hlin hinj hmem (fun z hz p => ArtinGaloisProofs.c2b.x2_nil M i hz p)
    (hE hIn D Uw S A M i cl hr hcl hhr) ?_ ?_ ?_ ?_
  · intro z hz z' hz' s y hy
    have hm : algebraMap ℂ M.T s • z + z' ∈ X2 M i := (X2 M i).add_mem ((X2 M i).smul_mem _ hz) hz'
    exact P1 _ _ _ s (hrc z hz).1 (hrc z' hz').1 (hrc _ hm).1 (by rw [(hrc _ hm).2, (hrc z hz).2, (hrc z' hz').2]) y hy
  · intro z hz t y hy
    have hm : t • z ∈ X2 M i := (X2 M i).smul_mem t hz
    exact P3 _ _ t (hrc z hz).1 (hrc _ hm).1 (by rw [(hrc _ hm).2, (hrc z hz).2]) y hy
  · intro z hz y hy y' hy' s
    exact P5 (rc z) (hrc z hz).1 y hy y' hy' s
  · intro y hy h0
    have hm := hmem y hy
    have e := P2 (rc (cl (hr y))) (hrc _ hm).1 y hy (hrc _ hm).2 y hy
    exact P4 y hy (by rw [← e]; exact h0)
end ArtinGalois.HarmonicCochainModel
