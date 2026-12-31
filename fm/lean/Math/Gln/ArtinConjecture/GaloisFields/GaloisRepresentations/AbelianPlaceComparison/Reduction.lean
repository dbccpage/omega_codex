import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianPlaceComparison.SinglePlace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_l2c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem ae_refl {F : Type} [Field F] [NumberField F] (a : Dat F) : EqAtAlmostAllPlaces a a :=
  Filter.Eventually.of_forall fun _ _ _ => rfl

theorem main (hM : Main) (hO : Ops) (hFG : FunGam) (hFS : FunSum) (h22 : ParameterEqOfGammaFactorEq)
    (hSC : ArtinGalois.AbelianExtensionCharacters.StepChars) (hCj : ArtinGalois.AbelianExtensionCharacters.Conj) (hWa : ArtinGalois.EL.WDa) (hWb : ArtinGalois.EL.WDb) (hWc : ArtinGalois.EL.WDc)
    (hR1 : ArtinGalois.EL.R1) (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks) : L2c := by
  intro a ε r hL F K _ _ _ _ _ hG hp A A' φ θ X w hA hA' hAE hφ hRes hX hAb
  obtain ⟨u, α, hu1, -, huAE, hαc, -, hExI⟩ := hSC F K (abel_of_prime hG hp)
  obtain ⟨c₁, ψ₀, hc₁, hI₁, hψ₀⟩ := hExI.2 a ε r hL
  set B₀ : RamanujanSelberg.RealIsobaricSum F := ⟨_, α, fun _ => 0⟩ with hB₀
  have hB₀s : IsSum B₀ := ⟨fun _ => rfl, fun j => (hαc j).1.2.1⟩
  obtain ⟨Ψ, hΨ⟩ := (hO.1 a ε r hL F K).2.1 X
  obtain ⟨η, hη⟩ := ((hO.1 a ε r hL F F).1 φ ψ₀).1
  obtain ⟨θ', hθ'⟩ := ((hO.1 a ε r hL K K).1 θ c₁).1
  have hIθ : Ind θ' η := (hO.2.2.1 F K).1 φ η θ c₁ θ' ψ₀ hRes hθ' hI₁ hη
  have hθθ : ∀ w', (θ'.fin w').tr = (θ.fin w').tr := by
    intro w'
    rw [hRk.2.2.2.1 (lf w') _ _ _ (θ.fin w') (c₁.fin w') (θ'.fin w') (hθ'.1 w')]
    funext g
    simp [Pi.mul_apply, triv_char hM hR1 hL u c₁ hu1 huAE hc₁ w' g]
  have hCA := (hM.comp a ε r hL F A hA.2).2 φ hφ
  have hCA' := (hM.comp a ε r hL K A' hA'.2).2 X hX
  have hCB := (hM.comp a ε r hL F B₀ hB₀s.2).2 ψ₀ hψ₀
  have hKFK := hO.2.1 a ε r hL F K
  have hKFF := hO.2.1 a ε r hL F F
  have hDθ : HasDat θ (res K (isobaricSumDatum A)) := (hKFK.2.1 φ θ hRes).2.2.2 _ hCA.2.1
  have hn : X.n = θ.n := ArtinGaloisProofs.e_e51.n_eq_of_dat hM X θ _ _ hCA'.2.1 hDθ hAE
  have hDΨ : HasDat Ψ (ind F (isobaricSumDatum A')) := (hKFK.1 X Ψ hΨ).2.2.2 _ hCA'.2.1
  have hDη : HasDat η (isobaricSumDatum A * isobaricSumDatum B₀) := (hKFF.2.2.1 φ ψ₀ η hη).2.2 _ _ hCA.2.1 hCB.2.1
  have hDc : HasDat c₁ (cuspFormDatum u) := hasDat_form hM hO hL u (hExI.1.1) c₁ hc₁
  have hDψ : HasDat ψ₀ (ind F (cuspFormDatum u)) := (hKFK.1 c₁ ψ₀ hI₁).2.2.2 _ hDc
  have hAEd : EqAtAlmostAllPlaces (ind F (isobaricSumDatum A')) (isobaricSumDatum A * isobaricSumDatum B₀) := by
    refine ae_trans (ind_ae hAE) ?_
    rw [ind_res]
    refine ae_mul (ae_refl _) (ae_symm ?_)
    exact ae_trans (ae_of_hasDat hM hCB.2.1 hDψ) (ind_ae huAE)
  have hSmallSpreadSmallDefect : ArtinGalois.Par.Near Ψ η :=
    (hKFF.2.2.2.2.2 Ψ η _ _ hDΨ hDη).2 ⟨ArtinGaloisProofs.e_e51.n_eq_of_dat hM Ψ η _ _ hDΨ hDη hAEd, hAEd⟩
  have hDetΨ : HasAutomorphicDeterminant r Ψ := (hKFK.1 X Ψ hΨ).2.1 hCA'.2.2.1
  have hDetη : HasAutomorphicDeterminant r η := (hKFF.2.2.1 φ ψ₀ η hη).1 hCA.2.2.1 hCB.2.2.1
  have hFunΨ : Functional ε r Ψ := (hFS a ε r hL F K A' A' X X X hA' hA' hX hX).2.2 Ψ hΨ
  have hFunη : Functional ε r η := ((hFS a ε r hL F F A B₀ φ ψ₀ η hA hB₀s hφ hψ₀).2.1 hη).1
  have hPolyΨ : Poly Ψ := (hKFF.2.2.2.2.1 Ψ Ψ).2.2 ((hKFK.1 X Ψ hΨ).1 (hM.small a ε r hL K A' X hA' hX))
  have hGam := hFG a ε r hL F Ψ η hSmallSpreadSmallDefect hFunΨ hFunη hPolyΨ
  have hE := h22 a ε r hL F Ψ η hSmallSpreadSmallDefect hDetΨ hDetη hGam
  exact place hM hWa hWb hWc hCj hL hG A' (isobaricSumDatum A) X θ θ' φ Ψ η hA' hAE hX hRes hΨ hIθ hθθ hn
    (w.under (𝓞 F)) hAb (hE.1 (w.under (𝓞 F))).2.1 w rfl

end ArtinGaloisProofs.e_l2c
