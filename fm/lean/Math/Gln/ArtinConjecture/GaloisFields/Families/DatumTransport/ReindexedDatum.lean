import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.LevelCondition
set_option autoImplicit false
open Filter NumberField
open ArtinGalois.Fam (Base Datum)
noncomputable section
namespace ArtinGaloisProofs.rks_bad

variable {B : Base}

theorem datumOf_reidx (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D : Datum B) (h : ℕ → ℕ) (hle : ∀ n, n ≤ h n)
    (hinj : Function.Injective h) (hD : ArtinGalois.Fam.DatumOf Δ.d11 D) (hfix : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, h n = n) :
    ArtinGalois.Fam.DatumOf Δ.d11 (reidx D h hle hinj) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, g, hg, hev⟩ := hD
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, g, hg, ?_⟩
  filter_upwards [hev, hfix] with n hn hfn
  have e : ∀ i, (reidx D h hle hinj).q i n = D.q i n := fun i => by
    show D.q i (h n) = D.q i n
    rw [hfn]
  simp only [e]
  exact hn

theorem hasOmegaNegOneDecomposition_reidx (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D : Datum B) (h : ℕ → ℕ) (hle : ∀ n, n ≤ h n)
    (hinj : Function.Injective h) (s : Set ℕ) (hs : ∀ n, h n ∈ s) (hO : ArtinGaloisProofs.rk_sk.HasOmegaNegOneDecomposition Δ D s) :
    ArtinGaloisProofs.rk_sk.HasOmegaNegOneDecomposition Δ (reidx D h hle hinj) Set.univ := by
  intro a n _ P hP
  exact hO a (h n) (hs n) P hP

end ArtinGaloisProofs.rks_bad

namespace ArtinGaloisProofs.rk_sk

theorem primeReplacementOffUltrafilter_holds : ArtinGaloisProofs.rk_sk.PrimeReplacementOffUltrafilter := by
  unfold ArtinGaloisProofs.rk_sk.PrimeReplacementOffUltrafilter
  intro B Δ D₀ A₀ _ _ D hD hN hHR hO
  obtain ⟨s, hsU, hs⟩ := hO
  obtain ⟨h, hinj, hle, hmem, hfix⟩ := ArtinGaloisProofs.rks_bad.exists_reidx s hsU
  obtain ⟨hF, ρ, hR⟩ := hHR
  refine ⟨ArtinGaloisProofs.rks_bad.reidx D h hle hinj, rfl, ArtinGaloisProofs.rks_bad.datumOf_reidx Δ D h hle hinj hD hfix, hN,
    ⟨hF, ρ, ArtinGaloisProofs.rks_bad.hr_reindex D₀ D h hle hinj hF ρ hR hfix⟩,
    ArtinGaloisProofs.rks_bad.hasOmegaNegOneDecomposition_reidx Δ D h hle hinj s hmem hs⟩

end ArtinGaloisProofs.rk_sk
