import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.LargeScalars
import Gln.ArtinConjecture.GaloisFields.Assembly.LargeScalars.PadicEmbeddings
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.GroundField
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LargeCoefficientField
open DworkFamily.St (Fld Qb AbsGaloisRat Gal Ql Rep IsRep)

lemma norm_le_one {p : ℕ} [Fact p.Prime] {z : Ql p} (h : ‖z - 1‖ < 1) : ‖z‖ ≤ 1 := by
  have h1 : ‖z‖ ≤ max ‖z - 1‖ ‖(1 : Ql p)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (z - 1) (1 : Ql p)
  rw [norm_one] at h1
  exact h1.trans (max_le h.le le_rfl)

lemma mem_Oof {B : ArtinGalois.Fam.Base} {E : IntermediateField ℚ_[B.p] (Ql B.p)} {x : Ql B.p} (h1 : x ∈ E) (h2 : ‖x‖ ≤ 1) :
    x ∈ ArtinGalois.Fam.Oof B E :=
  Subring.mem_inf.2 ⟨h1, (Valuation.mem_valuationSubring_iff _ _).2 (NNReal.coe_le_coe.1 h2)⟩

end ArtinGaloisProofs.LargeCoefficientField

theorem ArtinGalois.LargeScalars.largeEx_holds : ArtinGalois.LargeScalars.LargeEx := by
  unfold ArtinGalois.LargeScalars.LargeEx
  intro _ B d1 d2 d3 d4 d5 d6 d7 d8 d9 _
  obtain ⟨Eψ, fψ, hψ⟩ := ArtinGaloisProofs.LargeCoefficientField.psi_fin (p := B.p) d7.frakKCompositumM d8.ψ d8.hψ.1
  have := ArtinGaloisProofs.LargeCoefficientField.fd_K d9
  obtain ⟨EK, fK, hK⟩ := ArtinGaloisProofs.LargeCoefficientField.emb_fin (p := B.p) d9.K
  refine ⟨Eψ ⊔ EK, inferInstance, ?_⟩
  intro Δ h1 h2 h3 h4 h5 h6 h7 h8 h9 c hc
  rcases Δ with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, bs, tc⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst h1
  obtain rfl := eq_of_heq h2
  obtain rfl := eq_of_heq h3
  obtain rfl := eq_of_heq h4
  obtain rfl := eq_of_heq h5
  obtain rfl := eq_of_heq h6
  obtain rfl := eq_of_heq h7
  obtain rfl := eq_of_heq h8
  obtain rfl := eq_of_heq h9
  refine ⟨?_, ?_⟩
  · intro D A hD hA g hg
    obtain ⟨hAψ, -, -, hAM, -⟩ := hA
    obtain ⟨-, -, hkk, -⟩ := hD
    have hle : e7.frakKCompositumM ≤ D.kF ⊔ A.M := by
      unfold ArtinGalois.Data.I7.frakKCompositumM
      rw [hAM]
      exact sup_le ((hkk ▸ D.hkk).trans le_sup_left) (le_sup_right.trans le_sup_right)
    have hgM : g ∈ DworkFamily.St.Gal e7.frakKCompositumM := ArtinGaloisProofs.F0_join.gal_anti hle hg
    rw [hAψ]
    exact ArtinGaloisProofs.LargeCoefficientField.mem_Oof (hc (le_sup_left (a := Eψ) (hψ g hgM)))
      (ArtinGaloisProofs.LargeCoefficientField.norm_le_one (e8.hψ.2.1 g hgM))
  · intro τ x hx
    exact hc (le_sup_right (b := EK) (hK τ x hx))
