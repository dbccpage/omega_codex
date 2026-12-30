import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.FamilyIsomorphism
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open ArtinGalois.Aut ArtinGalois.Par Matrix
open LocalCorrespondence (lf WD)

theorem exists_dual_eigenvalue_bound (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hMS : ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {K : Type} [Field K] [NumberField K] (Bv : RamanujanSelberg.Form K) (hBv : Sph Bv.φ) :
    ∃ θB : ℝ, θB < 1 / 2 ∧ ∀ ψ ψ' : Fam K, OfForm r Bv ψ → Dual ψ ψ' → ∀ (v : RamanujanSelberg.Pl K) (Φ : (lf v).W),
      LocalCorrespondence.LF.deg Φ = -1 → ArtinGaloisProofs.a12_ht.Gd Φ θB (ψ'.fin v) := by
  obtain ⟨φ₀, θ₀, hθ₀, -⟩ := (hM.comp a ε r hL K (single Bv) fun _ => hBv).1
  have h₀ : OfForm r Bv (θ₀ ⟨0, Nat.one_pos⟩) := hθ₀ ⟨0, Nat.one_pos⟩
  obtain ⟨θB, hθB, hE⟩ := hMS a ε r hL K Bv _ hBv h₀
  refine ⟨θB, hθB, fun ψ ψ' hψ hD v Φ hΦ => ?_⟩
  obtain ⟨h, hI⟩ := fam_iso hM hL h₀ hψ
  obtain ⟨k, d, V, t, hV, hs⟩ := hE.1 v
  have hs' := isSum_cast h hs (hI v)
  have g : ArtinGaloisProofs.a12_ht.Gd Φ θB (ψ.fin v) :=
    ArtinGaloisProofs.a12_ht.weightBound_sum₂ hs' hΦ (fun i => ArtinGaloisProofs.a12_ht.weightBound_zero_of_ess (hV i).1 hΦ) fun i => (hV i).2
  obtain ⟨h2, hd, -⟩ := hD
  exact ArtinGaloisProofs.a12_ht.weightBound_dual (hd v) (eigenvalueBound_cast h2 g)

end ArtinGaloisProofs.entLocA
