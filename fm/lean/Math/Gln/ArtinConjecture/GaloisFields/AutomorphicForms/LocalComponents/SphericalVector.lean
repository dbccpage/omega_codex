import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalExistence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GenericComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.LocalConstancy
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.BiInvariantFunctions
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CongruenceEigenvector
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SphericalVectorExistence₂
open ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem sph_vec (hsl : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {Tw : ArtinGalois.FieldTowers.Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i}
    {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} (hm : IsFormOfMember τ φ) (w : RamanujanSelberg.Pl k) (hw : w ∉ Tw.S)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)) (hl : ArtinGalois.Aut.Loc w φ σ) :
    ∃ a : σ.V, a ≠ 0 ∧ ∀ u : (LocalCorrespondence.lf w).G (2 * n + 1), (∀ i j, ‖u.val i j‖ ≤ 1) →
      (∀ i j, ‖(u⁻¹ : (LocalCorrespondence.lf w).G (2 * n + 1)).val i j‖ ≤ 1) → σ.π u a = a := by
  obtain ⟨hφ, hmem⟩ := hm
  have hsat := hmem.2.2.1 ⟨w, hw⟩
  let f : RamanujanSelberg.Form k := ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩
  have hsp : φ ∈ ArtinGalois.Aut.SatakeSpan f.φ :=
    Submodule.subset_span ⟨hl.1, hφ, Filter.Eventually.of_forall fun _ _ h => h⟩
  have hopen : IsOpen {g | ∀ h, φ (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ h} := by
    have : ((ArtinGaloisProofs.FamilyCount.fixSub w φ : Subgroup _) : Set _) = {g | ∀ h, φ (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset ((ArtinGaloisProofs.SpectralSesquilinearForm.isOpen_localIntegralGL w).mem_nhds (Subgroup.one_mem _)) ?_)
    intro g hg h
    exact hsat.2.1 g hg h
  obtain ⟨a, ha, hact⟩ := hsl k f w σ (RamanujanSelberg.KO w (2 * n + 1)) (fun _ => 1) φ hl hsp hφ.ne hopen
    (fun g hg h => by rw [one_mul]; exact hsat.2.1 g hg h)
  refine ⟨a, ha, fun u hu hu' => ?_⟩
  have hK : u ∈ RamanujanSelberg.KO w (2 * n + 1) :=
    ArtinGaloisProofs.ThetaRegularity.mem_integralGL_of_forall_mem_integers w u (fun a b => (SymplecticTransfer.mem_int_iff _).2 (hu a b))
      (fun a b => (SymplecticTransfer.mem_int_iff _).2 (hu' a b))
  rw [hact u hK, one_smul]

end ArtinGaloisProofs.SphericalVectorExistence₂
