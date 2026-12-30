import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.LocalComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.EllipticComponents
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.PureDataAtPlaces
open ArtinGalois.FieldTowers

theorem sc_cc (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) {k : DworkFamily.St.Fld} [NumberField k]
    [IsCMField k] {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {n : ℕ} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} {hφ : RamanujanSelberg.IsCuspForm φ}
    (hm : Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.S)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)} (hl : ArtinGalois.Aut.Loc w φ σ) :
    σ.SC ∧ ∃ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1 := by
  refine ⟨?_, ?_⟩
  · have hw' := hw
    simp only [ArtinGalois.FieldTowers.Tower.S, Finset.mem_union] at hw'
    rcases hw' with hd | hf
    · exact ArtinGaloisProofs.EllipticImpliesSupercuspidal.main σ e (ArtinGaloisProofs.ThetaSpectralExpansion.ell_of hST hSL hm hd hl)
    · obtain ⟨σ', hl', hsc'⟩ := (hm.2.2.2.2 w hf).2
      exact iso_sc (loc_iso hT ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ w hl' hl) hsc'
  · refine ⟨_, ArtinGaloisProofs.FamilyCount.isCentralCharacter_local_component ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ w σ hl, fun a => ?_⟩
    exact ArtinGaloisProofs.ThetaSpectralExpansion.norm_centralCharacter_eq_one hφ _

end ArtinGaloisProofs.PureDataAtPlaces
