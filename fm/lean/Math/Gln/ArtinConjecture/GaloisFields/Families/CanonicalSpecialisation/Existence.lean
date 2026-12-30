import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AdmissibleLoci
set_option autoImplicit false
namespace ArtinGaloisProofs.CanonicalMonotoneWeight
open ArtinGalois.Fam

theorem monotone_wt {B : Base} (D : Datum B) :
    Monotone fun i : Fin D.N => (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val) := by
  intro i j h
  have h' : ((i.val : ℕ) : ℤ) ≤ (j.val : ℤ) := by exact_mod_cast h
  have hk : (2 : ℤ) ≤ (B.κ : ℤ) := by exact_mod_cast B.hκ
  show (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val) ≤ (B.b : ℤ) - j.val - B.κ * ((B.b : ℤ) - j.val)
  nlinarith

end ArtinGaloisProofs.CanonicalMonotoneWeight

theorem ArtinGalois.Fam.canonExN_holds : ArtinGalois.Fam.CanonExN := by
  unfold ArtinGalois.Fam.CanonExN
  intro h51 h1 B D c hD
  obtain ⟨hS, hN⟩ := hD
  obtain ⟨W0⟩ : Nonempty (ArtinGalois.Fam.BasicWeightData D) := h1 B.p D.N _ (ArtinGaloisProofs.CanonicalMonotoneWeight.monotone_wt D)
  obtain ⟨C, hC⟩ := h51 B D c W0 hN hS
  exact ⟨C.loci, W0, C, hC, rfl⟩
