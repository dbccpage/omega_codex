import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.SumsOfFamilies
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (WD lf)

theorem under_comp {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra F K] [Algebra F M] (B : Algebra K M)
    (h : (algebraMap K M).comp (algebraMap F K) = algebraMap F M) (u : RamanujanSelberg.Pl M) :
    (u.under (𝓞 K)).under (𝓞 F) = u.under (𝓞 F) := by
  ext1
  simp only [HeightOneSpectrum.under, Ideal.under]
  rw [Ideal.comap_comap]
  congr 1
  ext x
  have := congrArg (fun g => g (x : F)) h
  exact this

theorem piece_a (hM : Main) (hO : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (hfin : Module.finrank K M = 1) {f : RamanujanSelberg.Form K} {φ : Fam K} (hf : OfForm r f φ) :
    ∃ (g : RamanujanSelberg.Form M) (θ : Fam M), Res φ θ ∧ OfForm r g θ := by
  obtain ⟨g, -, hx⟩ := hM.one K M hfin f (ofForm_sph hf)
  obtain ⟨φ₀, θ, h1, h2, h3⟩ := hx a ε r hL
  exact ⟨g, θ, res_of_family_iso (family_iso_of_ofForm hM hO hL h1 hf) h2, ((hO.1 a ε r hL M M).2.2.2.2.2 g θ).1 h3⟩

theorem piece_b (hM : Main) (hO : Ops) (hFS : FunSum) (hS : LocalCorrespondence.LocalDataNonempty) (hWc : WDc) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]
    {ψ : Fam K} {θ₂ θ₁ : Fam M} {g₂ g₁ : RamanujanSelberg.Form M} (hres : Res ψ θ₂) (h2 : OfForm r g₂ θ₂) (h1 : OfForm r g₁ θ₁)
    (bψ : Dat K) (hbψ : HasDat ψ bψ) (v : RamanujanSelberg.Pl F)
    (hb : ∀ u : RamanujanSelberg.Pl M, u.under (𝓞 F) = v → Bdd (θ₂.fin u) ∧ Bdd (θ₁.fin u)) :
    ∃ (θK P : Fam K) (Z : Fam F) (bK : Dat K), Ind θ₁ θK ∧ HasDat θK bK ∧ IsTensorFamily₃ ψ θK P ∧ Ind P Z ∧
      Functional ε r Z ∧ HasAutomorphicDeterminant r Z ∧ Poly Z ∧ HasDat Z (ind F (bψ * bK)) ∧
      ∀ t : ℝ, 0 < t → mult (Z.fin v) (normQuasiCharacter (t : ℂ)) = 0 := by
  have eM := hO.1 a ε r hL M M
  have eK := hO.1 a ε r hL K M
  have eKK := hO.1 a ε r hL K K
  have eF := hO.1 a ε r hL F K
  have kM := hO.2.1 a ε r hL M M
  have kKM := hO.2.1 a ε r hL K M
  have kKK := hO.2.1 a ε r hL K K
  have kFK := hO.2.1 a ε r hL F K
  have kFM := hO.2.1 a ε r hL F M
  have s2 : OfSum r (single g₂) θ₂ := (eM.2.2.2.2.2 g₂ θ₂).2 h2
  have s1 : OfSum r (single g₁) θ₁ := (eM.2.2.2.2.2 g₁ θ₁).2 h1
  have i2 : IsSum (single g₂) := ⟨fun _ => rfl, fun _ => ofForm_sph h2⟩
  have i1 : IsSum (single g₁) := ⟨fun _ => rfl, fun _ => ofForm_sph h1⟩
  have c2 := (hM.comp a ε r hL M (single g₂) i2.2).2 θ₂ s2
  have c1 := (hM.comp a ε r hL M (single g₁) i1.2).2 θ₁ s1
  have p2 : Poly θ₂ := (kM.2.2.2.2.1 θ₂ θ₂).2.2 (hM.small a ε r hL M _ θ₂ i2 s2)
  have p1 : Poly θ₁ := (kM.2.2.2.2.1 θ₁ θ₁).2.2 (hM.small a ε r hL M _ θ₁ i1 s1)
  obtain ⟨θK, hθK⟩ := eK.2.1 θ₁
  obtain ⟨H, hH⟩ := (eM.1 θ₂ θ₁).1
  obtain ⟨P, hP⟩ := (eKK.1 ψ θK).1
  obtain ⟨Z, hZ⟩ := eF.2.1 P
  have hHP : Ind H P := (hO.2.2.1 K M).1 ψ P θ₂ θ₁ H θK hres hH hθK hP
  have hHZ : Ind H Z := ((hO.2.2.1 F K).2.2.2.2 M Z P H).2 hHP hZ
  have tH := kM.2.2.1 θ₂ θ₁ H hH
  have iZ := kFM.1 H Z hHZ
  have dK := (kKM.1 θ₁ θK hθK).2.2.2 _ c1.2.1
  have dP := (kKK.2.2.1 ψ θK P hP).2.2 bψ _ hbψ dK
  refine ⟨θK, P, Z, _, hθK, dK, hP, hZ,
    ((hFS a ε r hL F M (single g₂) (single g₁) θ₂ θ₁ H i2 i1 s2 s1).2.1 hH).2 Z hHZ,
    iZ.2.1 (tH.1 c2.2.2.1 c1.2.2.1), iZ.2.2.1 (tH.2.1 p2 p1), (kFK.1 P Z hZ).2.2.2 _ dP, fun t ht => ?_⟩
  exact mult_ind_zero hS hWc H Z hHZ v (fun u hu => bounded_tensor_family hH u (hb u hu).1 (hb u hu).2) t ht
end ArtinGaloisProofs.e_l1c
