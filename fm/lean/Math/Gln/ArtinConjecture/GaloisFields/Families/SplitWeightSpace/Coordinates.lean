import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.ActionOnGenerators
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.PowerSeriesCoordinates
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Bases
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightGaloisAction
open ArtinGalois.Fam
open ArtinGalois.Fam.WeightGaloisAction (PDense NormInvariantUnderConjugation PTorsor SplitWeightSpaceProduct SplitDiamondGroupPower)

section
variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)
  (TW : WeightGroup D' ≃ₜ* (ZMod f → WeightGroup D)) (TD : Dg D' ≃ₜ* (ZMod f → Dg D))
  (T : WeightGroup D' × Dg D' ≃ₜ* (ZMod f → WeightGroup D × Dg D)) (hTapp : ∀ y g, T y g = (TW y.1 g, TD y.2 g))

include hTapp in
theorem sigma_T (hW1 : ∀ x, TW (Y.σ (x, 1)).1 = fun g => TW x (g - 1))
    (hD1 : ∀ d, Y.σ (1, d) = (1, TD.symm fun g => TD d (g - 1))) (hsig2 : ∀ x : WeightGroup D', (Y.σ (x, 1)).2 = 1) :
    ∀ y, T (Y.σ y) = fun g => T y (g - 1) := by
  intro y
  have hsplit : y = (y.1, 1) * (1, y.2) := by simp
  have e1 : Y.σ y = ((Y.σ (y.1, 1)).1, TD.symm fun g => TD y.2 (g - 1)) := by
    rw [hsplit, map_mul, hD1]
    ext
    · simp
    · simp [hsig2]
  funext g
  rw [e1, hTapp, hTapp, hW1]
  simp

include hTapp in
theorem nu_T [NeZero f] (hW2 : ∀ x, (Y.L.ν (x, 1)).1 = ∏ g, TW x g) (hD2 : ∀ d, (Y.L.ν (1, d)).2 = ∏ g, TD d g) :
    ∀ y, Y.L.ν y = ∏ g, T y g := by
  intro y
  have n1 : (Y.L.ν (1, y.2)).1 = 1 := congrArg Prod.fst (Y.L.νD (Multiplicative.toAdd y.2))
  have n2 : (Y.L.ν (y.1, 1)).2 = 1 := ArtinGaloisProofs.F8R_T.nu_snd Y.L y.1
  exact (hom_pair Y.L.ν y n2 n1).trans
    (prod_pair _ _ (T y) (TW y.1) (TD y.2) (hTapp y) (hW2 y.1) (hD2 y.2))
end

theorem fne {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) : f ≠ 0 := by
  intro h0
  have h1 := Y.cF.2.2.1
  rw [h0, zero_mul] at h1
  exact (Module.finrank_pos (R := ℚ) (M := D'.F)).ne' h1

theorem coordinates_of_split (hPartsDef4 : PDense) (hT : PTorsor) (hW : SplitWeightSpaceProduct) (hDD : SplitDiamondGroupPower) : ArtinGalois.Fam.F12_zero.PCoord := by
  unfold ArtinGalois.Fam.F12_zero.PCoord
  intro _ hApi hSig B D D' c A A' f Y φ0 φ0' _ hs' hspl
  have hf : f ≠ 0 := fne Y
  have : NeZero f := ⟨hf⟩
  obtain ⟨TW, hW1, hW2⟩ := hW B D D' A A' f Y hPartsDef4 hT hspl
  obtain ⟨TD, hD1, hD2⟩ := hDD B D D' A A' f Y hT
  obtain ⟨m0, ⟨ψ⟩⟩ := (hApi B D c).1
  obtain ⟨-, hsig2, -⟩ := hSig B D D' c A A' f Y φ0' hs'
  obtain ⟨Φ0, -⟩ : ∃ _ : WeightGroup D × Dg D ≃ₜ* Multiplicative (Fin (m0 + D.r) → ℤ_[B.p]), True := ⟨appendContinuousMulEquiv ψ, trivial⟩
  obtain ⟨T, hTapp⟩ : ∃ T : WeightGroup D' × Dg D' ≃ₜ* (ZMod f → WeightGroup D × Dg D), ∀ y g, T y g = (TW y.1 g, TD y.2 g) :=
    ⟨prE TW TD, prE_apply TW TD⟩
  obtain ⟨Φ', hbas⟩ : ∃ Φ' : WeightGroup D' × Dg D' ≃ₜ* Multiplicative (Fin (m0 + D.r) × ZMod f → ℤ_[B.p]),
      ∀ i g, Φ'.symm (Multiplicative.ofAdd (Pi.single (i, g) 1)) =
        T.symm (Pi.mulSingle g (Φ0.symm (Multiplicative.ofAdd (Pi.single i 1)))) :=
    ⟨T.trans (curryPadicContinuousMulEquiv Φ0), fun i g => by rw [ContinuousMulEquiv.symm_trans_apply, curryPadicContinuousMulEquiv_symm_single]⟩
  have hTσ := sigma_T Y TW TD T hTapp hW1 hD1 hsig2
  have hTν := nu_T Y TW TD T hTapp hW2 hD2
  obtain ⟨e', e, h1, h2⟩ := coords_join (D := D) (D' := D') c (m0 + D.r) f Y.σ Y.cont Y.L.ν Y.L.cont Φ0 Φ'
    (fun i g => (congrArg Y.σ (hbas i g)).trans ((shift_basis Y.σ T hTσ _ g).trans (hbas i (g + 1)).symm))
    (fun i g => (congrArg Y.L.ν (hbas i g)).trans (sum_basis Y.L.ν T hTν _ g))
  exact ⟨⟨hf⟩, m0 + D.r, e', e, h1, h2⟩
end ArtinGaloisProofs.WeightGaloisAction
