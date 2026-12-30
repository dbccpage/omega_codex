import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.BlocksAtLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section

open ArtinGalois.Fam ArtinGalois.Fam.ConjugateForm ArtinGaloisProofs.ConjugateFormBlocks in
theorem ArtinGalois.Fam.ConjugateForm.pBlk_holds : ArtinGalois.Fam.ConjugateForm.ConjugateFormBlocks₂ := by
  unfold ArtinGalois.Fam.ConjugateForm.ConjugateFormBlocks₂
  intro _ hI _ _ B D D' c A A' f Y φ0' _
  choose π hπ using perm_ex Y
  filter_upwards [Y.L.hR, Filter.eventually_all.2 hπ] with n hn hπn
  obtain ⟨hov, hall, hspl, hunif, hlg⟩ := hn
  intro χ χ' φ φ' hS _ i w hn0 hw
  exact blk_at Y hI hn0 hov hall hspl hunif hlg hS π hπn
    (fun i' m => dl_eq_of_eventually_moved Y hS.2.2.2.2.2.2.2.2.1 (hπ i') n m) i w hw
