import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.Weight
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.ConjugateForm ArtinGaloisProofs.ConjugateForm
open DworkFamily.St (Ql Qb AbsGaloisRat Gal)

theorem ArtinGalois.Fam.ConjugateForm.n_join_holds : ArtinGalois.Fam.ConjugateForm.N_join := by
  unfold ArtinGalois.Fam.ConjugateForm.N_join
  intro hO hB hL hS
  unfold F12_zero.ConjugateIsFormOfSameLevel
  intro _ hI hA hSig B D D' c A A' f Y φ0' hseed χ hχ
  obtain ⟨χ', f', hpr, hm, hlev⟩ := charEx Y c hA (hSig B D D' c A A' f Y φ0' hseed).2.1 χ hχ
  refine ⟨χ', f', hpr, ?_⟩
  filter_upwards [hO hI hA hSig B D D' c A A' f Y φ0' hseed, hB hI hA hSig B D D' c A A' f Y φ0' hseed,
    hL hI hA hSig B D D' c A A' f Y φ0' hseed, hS hI hA hSig B D D' c A A' f Y φ0' hseed, hlev]
    with n hO' hB' hL' hS' hlv
  intro φ hF hSph hTor
  have hpres : ∀ x ∈ D'.K, Y.γ⁻¹ x ∈ D'.K := Y.cK.2.2.2.1 _ (inv_mem Y.hγ.1)
  have hpres' : ∀ x ∈ D'.K, Y.γ⁻¹⁻¹ x ∈ D'.K := by rw [inv_inv]; exact Y.cK.2.2.2.1 _ Y.hγ.1
  obtain ⟨φ', hCu, hCj⟩ := (hI.tw D'.K D'.N φ ⟨hF.1, hSph⟩).2.1 Y.γ⁻¹ hpres
  have hsit : IsConjugateToralFormPair Y n χ χ' φ φ' :=
    ⟨hχ, m0_of D' c hA χ hχ, hF, hSph, hTor, hCu, hCj, conjEquiv _ hpres hpres', hpr, hm, f'⟩
  obtain ⟨hU, hSat⟩ := hS' χ χ' φ φ' hsit
  exact ⟨φ', ⟨hCu.1, hlv, wtPart Y hI n χ χ' φ φ' hsit, hU, (hL' χ χ' φ φ' hsit).2, hO' χ χ' φ φ' hsit,
    fun i w hn hw => hB' χ χ' φ φ' hsit hlv i w hn hw⟩, hSat⟩
