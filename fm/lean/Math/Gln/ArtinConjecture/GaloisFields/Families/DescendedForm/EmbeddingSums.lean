import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingsInducingPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.SplitStepOrdinaryDescent
open ArtinGalois.Fam ArtinGaloisProofs.PlaceEmbeddingCount
open DworkFamily.St (Fld Ql)
open LocalCorrespondence (lf)

variable {p : ℕ} [Fact p.Prime]

theorem cres_comp_eq_rs_cres {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2) {w : RamanujanSelberg.Pl K1} {w2 : RamanujanSelberg.Pl K2}
    (e : LocalCorrespondence.Ext (lf w) (lf w2)) (he : EOv h e) (σ : CompletionContinuousEmbedding K2 w2 p) :
    restrictCompletionEmbedding (⟨σ.1.comp e.f, σ.2.comp e.cont⟩ : CompletionContinuousEmbedding K1 w p) = rs h (restrictCompletionEmbedding σ) := by
  have he' : ∀ c : K1, e.f (algebraMap K1 (lf w).K c) =
      algebraMap K2 (lf w2).K (IntermediateField.inclusion h c) := he
  ext c
  show σ.1 (e.f (algebraMap K1 (lf w).K c)) = σ.1 (algebraMap K2 (lf w2).K (IntermediateField.inclusion h c))
  rw [he' c]

theorem emb_equiv {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2) {w : RamanujanSelberg.Pl K1} {w2 : RamanujanSelberg.Pl K2}
    (e : LocalCorrespondence.Ext (lf w) (lf w2)) (he : EOv h e) (hd : e.deg = 1) :
    ∃ E : {ι : K2 →+* Ql p // Ind ι w2} ≃ {ι : K1 →+* Ql p // Ind ι w}, ∀ ι, (E ι).1 = rs h ι.1 := by
  have hmap : ∀ ι : {ι : K2 →+* Ql p // Ind ι w2}, Ind (rs h ι.1) w := fun ι => by
    obtain ⟨σ, hσ⟩ := exists_cres_eq_of_induces_place ι.2
    rw [← hσ, ← cres_comp_eq_rs_cres h e he σ]
    exact cres_induces_place _
  refine ⟨Equiv.ofBijective (fun ι => ⟨rs h ι.1, hmap ι⟩) ⟨fun ι1 ι2 h12 => ?_, fun ι => ?_⟩, fun _ => rfl⟩
  · obtain ⟨σ1, hσ1⟩ := exists_cres_eq_of_induces_place ι1.2
    obtain ⟨σ2, hσ2⟩ := exists_cres_eq_of_induces_place ι2.2
    have h0 : rs h ι1.1 = rs h ι2.1 := congrArg Subtype.val h12
    rw [← hσ1, ← hσ2, ← cres_comp_eq_rs_cres h e he, ← cres_comp_eq_rs_cres h e he] at h0
    have h3 := cres_injective (p := p) w h0
    have h4 : σ1 = σ2 := by
      apply Subtype.ext
      ext y
      obtain ⟨x, rfl⟩ := ArtinGaloisProofs.DescentAtP.ext_surj e hd y
      exact congrArg (fun s : CompletionContinuousEmbedding K1 w p => s.1 x) h3
    apply Subtype.ext
    rw [← hσ1, ← hσ2, h4]
  · obtain ⟨σ, hσ⟩ := exists_cres_eq_of_induces_place ι.2
    let σ2 : CompletionContinuousEmbedding K2 w2 p := ⟨σ.1.comp (ArtinGaloisProofs.DescentAtP.extInv e hd).f, σ.2.comp (ArtinGaloisProofs.DescentAtP.extInv e hd).cont⟩
    refine ⟨⟨restrictCompletionEmbedding σ2, cres_induces_place σ2⟩, Subtype.ext ?_⟩
    show rs h (restrictCompletionEmbedding σ2) = ι.1
    rw [← cres_comp_eq_rs_cres h e he, ← hσ]
    congr 1
    apply Subtype.ext
    ext x
    show σ.1 ((ArtinGaloisProofs.DescentAtP.extInv e hd).f (e.f x)) = σ.1 x
    rw [ArtinGaloisProofs.DescentAtP.extInv_f]

theorem fs_eq {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2) {w : RamanujanSelberg.Pl K1} {w2 : RamanujanSelberg.Pl K2}
    (e : LocalCorrespondence.Ext (lf w) (lf w2)) (he : EOv h e) (hd : e.deg = 1) (f : (K1 →+* Ql p) → ℤ) :
    ∑ᶠ ι : {ι : K2 →+* Ql p // Ind ι w2}, f (rs h ι.1) = ∑ᶠ ι : {ι : K1 →+* Ql p // Ind ι w}, f ι.1 := by
  obtain ⟨E, hE⟩ := emb_equiv (p := p) h e he hd
  rw [← finsum_comp_equiv E]
  simp only [hE]

end ArtinGaloisProofs.SplitStepOrdinaryDescent
