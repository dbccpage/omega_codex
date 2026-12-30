import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.MinimalComplexVanishing
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits ArtinGalois.Fam
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.minimalModelDegreeBound_holds : ArtinGalois.Fam.MinimalModelDegreeBound := by
  unfold ArtinGalois.Fam.MinimalModelDegreeBound
  intro hOps hGal hFin _ B D c W0 hN _ πU hπ
  refine ⟨ArtinGaloisProofs.LocalModelRankBound.bd D, fun n 𝔞 hopen hne P t ht hSpec i hi => ?_⟩
  have := ArtinGaloisProofs.LocalModelRankBound.isLocal 𝔞 hopen hne
  refine ArtinGaloisProofs.LocalModelRankBound.rk_zero P _ (fun i hi => ?_) i hi
  obtain ⟨w0, hw0, htf⟩ := hN
  obtain ⟨hNW6, hLevelHasTorsionFreeFactor, hNW7, hT, hU, hH, hR, hG, -⟩ := hOps
  have hid : OpenId 𝔞 := (hFin B D c n 𝔞 hopen).1
  obtain ⟨c1, hc1⟩ := hNW7 B D c W0 n 𝔞 hid
  obtain ⟨c2, hc2⟩ := hG B D c W0 n 𝔞 hid
  obtain ⟨c0, hc0⟩ := hSpec
  obtain ⟨cc, h0, h1, h2, h3⟩ : ∃ cc, c0 ≤ cc ∧ c1 ≤ cc ∧ c2 ≤ cc ∧ 1 ≤ cc :=
    ⟨c0 + c1 + c2 + 1, by omega, by omega, by omega, by omega⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, h3, hc1 cc h1⟩
  obtain ⟨-, hO, hC⟩ := hNW6 B D n cc h3
  have hTF : HasTorsionFreeLocalFactor (LevelSubgroup D n cc) := hLevelHasTorsionFreeFactor B D n cc w0 hw0 htf
  choose ψT hψT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) => (hT B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hψI using fun (w : PlaceOutsideLevel D n) => (hT B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hψH using fun h : RamifiedHeckeFunction D c W0 => hH B D c W0 n 𝔞 cc hop h
  choose ψU hψU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => hU B D c W0 n 𝔞 cc hop w.1 w.2 (πU w) (hπ w)
  choose ψP hψP using fun (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ) =>
    (show ∃ ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc), i ≤ B.b + 1 →
        IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ from
      if h : i ≤ B.b + 1 then ((hR B D c W0 n 𝔞 cc hop w.1 w.2).1 i h).imp fun _ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩)
  choose ψM hψM using fun (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ) =>
    (show ∃ ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc), i ≤ B.b →
        IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ from
      if h : i ≤ B.b then ((hR B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i h).imp fun _ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩)
  choose ψG hψG using fun (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹) =>
    (show ∃ φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶
        FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc), ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ from
      if hγ : GalK D γ then (hc2 cc h2 hop γ hγ hγ' (hGal B D n cc γ hγ h3)).imp fun _ hφ _ => hφ
      else ⟨0, fun h' => absurd h' hγ⟩)
  obtain ⟨f, hf, -⟩ := hc0 cc h0 ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM (fun γ hγ hγ' => hψG γ hγ' hγ)
  have hz := ArtinGaloisProofs.LocalModelRankBound.cc_zero D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) hTF hO hC i hi
  have := ModuleCat.subsingleton_of_isZero hz
  have := (hf i).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _
