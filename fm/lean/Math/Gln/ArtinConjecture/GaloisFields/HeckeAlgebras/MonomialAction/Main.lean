import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.Faithful
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial ArtinGaloisProofs.MonomialActionDictionary

theorem ArtinGalois.Fam.affineWeylFaithfulAction_holds : ArtinGalois.Fam.AffineWeylFaithfulAction := by
  unfold ArtinGalois.Fam.AffineWeylFaithfulAction
  intro P _ b R _
  haveI : Fintype P := Fintype.ofFinite P
  obtain ⟨T, hT⟩ := tr_exists (P := P) (b := b)
  have hbi : ∀ {φ : MWt P b → R}, biInvariantFiniteNonneg φ → BiInv φ := fun h => (biInvariant_iff _).1 h.1
  refine ⟨T, (isTr_iff T hT).1, (isTr_iff T hT).2, adm_of biInvariant_leviWeylIndicator 0 leviWeylIndicator_support,
    adm_of biInvariant_finiteWeylIndicator 0 finiteWeylIndicator_support, fun w k => adm_of (biInvariant_minusculeDoubleCosetIndicator w k) 1 (gen_sup w k),
    adm_of (fun _ _ _ _ _ _ => rfl) 0 (fun _ _ h => absurd rfl h), ?_, ?_, ?_, ?_,
    fun y hy => affineWeylPolynomialAction_leviWeylIndicator hT hy, fun g y hy => affineWeylPolynomialAction_generatorFunction hT g hy, fun y _ => affineWeylPolynomialAction_finiteWeylIndicator T y, ?_⟩
  · intro φ ψ hφ hψ
    obtain ⟨D1, h1⟩ := sup_of_adm hφ
    obtain ⟨D2, h2⟩ := sup_of_adm hψ
    exact ⟨adm_of (biInvariant_add (hbi hφ) (hbi hψ)) (max D1 D2)
        (sup_add (sup_mono h1 (le_max_left D1 D2)) (sup_mono h2 (le_max_right D1 D2))),
      adm_of (biInvariant_affineWeylConvolution hT (hbi hφ) (hbi hψ) h1) (D1 + D2) (conv_sup T h1 h2)⟩
  · intro z φ hφ
    obtain ⟨D, h⟩ := sup_of_adm hφ
    exact adm_of (biInvariant_zsmul z (hbi hφ)) D (sup_smul z h)
  · intro φ ψ hφ hψ y hy
    obtain ⟨D1, h1⟩ := sup_of_adm hφ
    obtain ⟨D2, h2⟩ := sup_of_adm hψ
    exact ⟨act_inv hT (hbi hφ) h1 hy, act_add T h1 h2 y, act_conv hT (hbi hψ) h1 h2 hy⟩
  · intro z φ hφ y _
    obtain ⟨D, h⟩ := sup_of_adm hφ
    exact act_smul T z h y
  · intro φ hφ h
    obtain ⟨D, hD⟩ := sup_of_adm hφ
    exact faithful hT (hbi hφ) (sup_mono hD (le_max_left D 0)) (le_max_right D 0) h
