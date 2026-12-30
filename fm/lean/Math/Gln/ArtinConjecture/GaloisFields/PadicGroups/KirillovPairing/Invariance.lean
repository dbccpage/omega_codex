import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.Additivity
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormInvariance
open ArtinGalois.AutomorphicHeckeAnalysis.KirillovProductConvergence

theorem hermitian_kirD_swap_eq_conj {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (X Y : x.G (m + 1) → ℂ) :
    ArtinGalois.EllipticWhittakerLocal.kirD D Y X = conj (ArtinGalois.EllipticWhittakerLocal.kirD D X Y) := by
  unfold ArtinGalois.EllipticWhittakerLocal.kirD
  rw [← iwasawaIntegral_conj]
  congr 1; funext h
  simp [mul_comm]

theorem loc_main {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (σ : LocalCorrespondence.Irr x (m + 1)) (hg : σ.Generic)
    (hu : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.Unit σ) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.KirillovFormInvariant) (hKC : KirillovProductConverges) :
    (∀ X ∈ σ.Wh D.ψ, ∀ Y ∈ σ.Wh D.ψ, ∀ a : x.G (m + 1),
      ArtinGalois.EllipticWhittakerLocal.kirD D (fun b => X (b * a)) (fun b => Y (b * a)) = ArtinGalois.EllipticWhittakerLocal.kirD D X Y) ∧
    (∀ X ∈ σ.Wh D.ψ, ∀ Y ∈ σ.Wh D.ψ, ArtinGalois.EllipticWhittakerLocal.kirD D Y X = conj (ArtinGalois.EllipticWhittakerLocal.kirD D X Y)) ∧
    (∀ X ∈ σ.Wh D.ψ, ∀ Y ∈ σ.Wh D.ψ, (∀ Z ∈ σ.Wh D.ψ, ArtinGalois.EllipticWhittakerLocal.kirD D X Z = ArtinGalois.EllipticWhittakerLocal.kirD D Y Z) → X = Y) ∧
    ∀ X ∈ σ.Wh D.ψ, X ≠ 0 → ArtinGalois.EllipticWhittakerLocal.kirD D X X ≠ 0 := by
  refine ⟨fun X hX Y hY a => hKI x D m σ hg hu X hX Y hY a, fun X _ Y _ => hermitian_kirD_swap_eq_conj D X Y, ?_,
    fun X hX hne => (hKC x D m σ hg hu).2.2 X hX hne⟩
  intro X hX Y hY hZ
  have hd : X - Y ∈ σ.Wh D.ψ := sub_mem_whittakerModel σ D.ψ D.cont D.ne X Y hX hY
  by_contra hne
  apply (hKC x D m σ hg hu).2.2 (X - Y) hd (sub_ne_zero.mpr hne)
  rw [kirillovPairing_sub_left D σ hg hu hKC X Y (X - Y) hX hY hd, hZ (X - Y) hd, sub_self]

theorem kirillovInvarianceOfConvergence_holds : KirillovInvarianceOfConvergence := by
  intro hLoc hKI hKC
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.KirillovFormInvariant
  intro _ _ _ _ _ _ _ _
  unfold ArtinGalois.SliceCentralCharacter.ForallGlobalChoices
  intro k _ _ k' L K _ _ hS T gc _
  beta_reduce
  intro g n O _
  refine ⟨0, ?_⟩
  intro κ _ Tw _ S _ v _ h i τ π _ φ σ _ hL
  obtain ⟨hg, hu⟩ := hLoc _ _ _ _ _ hL
  exact loc_main _ σ hg hu hKI hKC

end ArtinGaloisProofs.KirillovFormInvariance
