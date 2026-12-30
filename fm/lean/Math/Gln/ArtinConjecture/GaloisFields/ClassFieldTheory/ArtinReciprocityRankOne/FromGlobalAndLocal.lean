import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.GlobalLocalStatements
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.F8k_fwd
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
open LocalCorrespondence (lf)
open ArtinGalois.Fam.F8B_hk2 ArtinGaloisProofs.F8B_hk2

theorem centralChar_toG {K : Type} [Field K] [NumberField K] (c : (RamanujanSelberg.Ad K)ˣ →* Circle) : Cen (toG c) c := by
  intro z g
  rw [characterForm_mul, toG_dia_one_eq]

theorem complexChar_zero_zero (z : ℂˣ) : AutomorphicRepresentationsGL.chC 0 0 z = 1 := by
  simp [AutomorphicRepresentationsGL.chC]

theorem embeddingParameter_zero_of_trivial {K : Fld} [NumberField K] (hP1 : HeckeCharComplexParameter) {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c)
    (hc : ∀ (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ), c (uC w hw z) = 1) (e : K →+* ℂ) :
    ArtinGalois.Fam.HasEmbeddingParameter e (toG c) {(0, 0)} := by
  intro w hw
  have h : ArtinGalois.Aut.HasComplexLocalParameter w hw (toG c) {(0, 0)} :=
    hP1 K c w hw 0 0 hk (fun z => by rw [hc, complexChar_zero_zero]; rfl)
  refine ⟨fun _ => h, fun _ => ?_⟩
  simpa using h

theorem hkLoc {K : Fld} [NumberField K] (hLA : LocalGlobalArtinCompatibility₂) (hLLC : LocalCorrespondence.LLC) (hT : HeckeCharTrivialOfAlmostAll) {c : (RamanujanSelberg.Ad K)ˣ →* Circle}
    (hk : IsUnitaryHeckeCharacter₆ c) (η : Gal K →* ℂˣ)
    (hval : ∀ (v : RamanujanSelberg.Pl K) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 K) = v.asIdeal) (w : WeilDeligneTheory.WW K P)
      (g : Gal K), (g : AbsGaloisRat) = w → (c (uF v (WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ w)) : ℂ) = η g) :
    ArtinGalois.Fam.F8B_hk3.CharacterMatchesFormLocally (toG c) η := by
  intro a ε r hL v σ i hl hi
  have hcs : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan (toG c), Cen ψ c := rig1 hT (isCuspForm_characterForm hk) (spherical_characterForm hk) hk (centralChar_toG c)
  obtain ⟨hcc, -⟩ := loc_cc hcs hl
  refine ⟨weilDeligne_rank_one_monodromy_eq_zero _, fun w g hg himg => ?_⟩
  obtain ⟨P, hP, ho, hPw⟩ := hLA K v a hLLC hL.1 i hi
  obtain ⟨hgW, he⟩ := hPw w g hg himg
  have hdet := hL.2.2.cc _ 1 σ _ hcc w
  rw [Matrix.det_fin_one] at hdet
  rw [hdet, localCharacter_val₃]
  have e2 : a (lf v) w = WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ ⟨g, hgW⟩ := Units.ext he
  rw [e2]
  exact hval v P hP ho ⟨g, hgW⟩ ⟨g, hg⟩ rfl

theorem fwd (hG : HeckeCharOfGaloisChar) (hLA : LocalGlobalArtinCompatibility₂) (hT : HeckeCharTrivialOfAlmostAll) (hP1 : HeckeCharComplexParameter) : ArtinGalois.Fam.F8B_hk3.ArtinReciprocityForward := by
  unfold ArtinGalois.Fam.F8B_hk3.ArtinReciprocityForward
  intro hLLC K _ _ η hη
  obtain ⟨c, hk, hc, hval⟩ := hG K η hη
  exact ⟨toG c, isCuspForm_characterForm hk, spherical_characterForm hk, fun e => embeddingParameter_zero_of_trivial hP1 hk hc e, hkLoc hLA hLLC hT hk η hval⟩
end ArtinGaloisProofs.F8k_fwd
