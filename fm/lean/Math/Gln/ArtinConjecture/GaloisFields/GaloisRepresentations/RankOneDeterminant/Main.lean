import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.ComplexPlace
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open NumberField.InfinitePlace.Completion
open Matrix (GeneralLinearGroup)

theorem fam_n_one {K : Type} [Field K] [NumberField K] (ω' : Fam K) (x : ℝ)
    (eR : ∀ w : InfinitePlace K, w.IsReal → Bool) (tR : ∀ w : InfinitePlace K, w.IsReal → ℝ)
    (kC : ∀ w : InfinitePlace K, w.IsComplex → ℤ) (tC : ∀ w : InfinitePlace K, w.IsComplex → ℝ)
    (hωR : ∀ w h, ω'.re w h = {((Sum.inl (eR w h, tR w h) : SymmetricPowerDeduction.RI), x)})
    (hωC : ∀ w h, ω'.co w h = {(kC w h, (tC w h : ℂ) * I + x)}) : ω'.n = 1 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases h : w.IsReal
  · rw [← ω'.dimR w h, hωR, dim_inl]
  · have h' := InfinitePlace.not_isReal_iff_isComplex.1 h
    rw [← ω'.dimC w h', hωC]; simp

theorem main (hLoc : ArtinGalois.DeligneLocalConstants.Loc) (hM : Main) (hO : OpsEx) (hRes : ArtinGalois.InducedDeterminant.HeckeCharacterRestriction₂) (hOne : ArtinGalois.InducedDeterminant.DetOne)
    (hGrp : ArtinGalois.InducedDeterminant.DetGrp) (hSum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) (hk : HeckeCharacterRankOneForm) : ArtinGalois.InducedDeterminant.DetRk1 := by
  intro a ε r hL F K _ _ _ _ _ S' ω' hS' hω'
  obtain ⟨hPsi, hMono, -⟩ := hLoc
  have hLLC := hM.llc
  have hS := hLLC.2.1
  obtain ⟨θ, hθ⟩ := (hO a ε r hL F K).2.1 ω'
  obtain ⟨φ1', φ1, hn1, hT1, h1R, h1C, h1, hd1⟩ := hOne a ε r hL F K 1
  obtain ⟨φ0', φ0, hn0, -, h0R, h0C, h0, hd0⟩ := hOne a ε r hL F K 0
  obtain ⟨i0, c', hn', hc', hdet', hre', hco'⟩ := ofSum_one S' hS' ω' hω'
  obtain ⟨χ', hχ'Hk, hχ'⟩ := exists_character_comp_det_of_rank_one_form hk (S'.f i0) hn'
  have fc' := form_char hM.compOne hL (S'.f i0) hn' χ' hχ' c' hc'
  choose eR tR hcR hχR using fc'.2.1
  choose kC tC hcC hχC' using fc'.2.2
  have hχC : ∀ w h (z : ℂˣ), (χ' (complexPlaceIdele w (ringEquivComplexOfIsComplex h) z) : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter (kC w h) (tC w h * I) z :=
    fun w h z => hχC' w h _ (E_cont w h) (ringEquivComplex_algebraMap_eq_embedding w h) z
  have hωR : ∀ w h, ω'.re w h = {((Sum.inl (eR w h, tR w h) : SymmetricPowerDeduction.RI), S'.x i0)} := fun w h => by
    rw [hre', hcR]; simp
  have hωC : ∀ w h, ω'.co w h = {(kC w h, (tC w h : ℂ) * I + S'.x i0)} := fun w h => by
    rw [hco', hcC]; simp
  have hωn : ω'.n = 1 := fam_n_one ω' _ eR tR kC tC hωR hωC
  obtain ⟨ι, -, -, hιfin, hιinf, hχ2⟩ := hRes F K χ' hχ'Hk
  have hι : AdeleInclusionCompatible ι := ⟨hιfin, hιinf⟩
  have hk2 := (hk F).1 _ hχ2
  let f2 : RamanujanSelberg.Form F := ⟨1, one_pos, fun g => ((χ'.comp (Units.map ι.toMonoidHom)) (GeneralLinearGroup.det g) : ℂ), hk2.1⟩
  let S2 : RamanujanSelberg.RealIsobaricSum F := ⟨1, fun _ => f2, fun _ => (θ.n : ℝ) * S'.x i0⟩
  have hsph : ∀ i, Sph (S2.f i).φ := fun _ => hk2.2
  obtain ⟨φ2, hφ2⟩ := (hM.comp a ε r hL F S2 hsph).1
  have hd2 : HasAutomorphicDeterminant r φ2 := ((hM.comp a ε r hL F S2 hsph).2 φ2 hφ2).2.2.1
  obtain ⟨j0, c2, hn2, hc2, hdet2, hre2, hco2⟩ := ofSum_one S2 (by simp [RamanujanSelberg.RealIsobaricSum.rank, S2, f2]) φ2 hφ2
  have hχf2 : ∀ g, (S2.f j0).φ g = (S2.f j0).φ 1 *
      ((χ'.comp (Units.map ι.toMonoidHom)) (GeneralLinearGroup.det g) : ℂ) := fun g => by
    simp [S2, f2]
  have fc2 := form_char hM.compOne hL (S2.f j0) hn2 _ hχf2 c2 hc2
  have hX : S2.x j0 = (θ.n : ℝ) * S'.x i0 := rfl
  refine ⟨θ, hθ, hGrp a ε r hL F θ φ1 φ2 φ0 hd1 hd2 hd0 (fun v g => ?_) (fun w hw => ?_) (fun w hw => ?_)⟩
  · have h0n : φ0.n = 0 := by
      let _ : Fintype {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} := (AutomorphicRepComparison.SatakeInductionRestriction.fib_finite v).fintype
      choose e he using fun i : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} => ArtinGaloisProofs.WeilDeligneProjectionFormula.ext_at hS i.1 v i.2
      rw [(h0.1 v _ (Equiv.refl _) e he).1, hn0]; simp
    have hd0' : ((φ0.fin v).ρ g).det = 1 := by
      have : IsEmpty (Fin φ0.n) := by rw [h0n]; infer_instance
      exact Matrix.det_isEmpty
    rw [hd0', mul_one]
    refine fin_place hLLC hL hPsi hMono hSum ω' φ1' θ φ1 φ2 hθ h1 hωn hn1 (fun u g => (hT1 u).2 g) (S'.x i0) χ' hι
      (fun u g => by rw [hdet', fc'.1]) (fun v g => ?_) v g
    rw [hdet2, fc2.1, hX]; rfl
  · obtain ⟨e2, t2, hc2R, hχ2R⟩ := fc2.2.1 w hw
    refine real_place hS hι ω' φ1' φ0' θ φ1 φ0 φ2 hθ h1 h0 h1R h1C h0R h0C (S'.x i0) eR tR kC tC hωR hωC hχR hχC
      w hw e2 t2 hχ2R ?_
    rw [hre2, hc2R, hX]; simp
  · obtain ⟨k2, t2, hc2C, hχ2C⟩ := fc2.2.2 w hw
    refine complex_place hS hι ω' φ1' φ0' θ φ1 φ0 φ2 hθ h1 h0 h1C h0C (S'.x i0) kC tC hωC hχC w hw k2 t2
      (fun z => hχ2C _ (E_cont w hw) (ringEquivComplex_algebraMap_eq_embedding w hw) z) ?_
    rw [hco2, hc2C, hX]; simp

end ArtinGaloisProofs.DeterminantRankOneFamily

theorem ArtinGalois.InducedDeterminant.nDetRk1_holds : ArtinGalois.InducedDeterminant.NDetRk1 := by
  unfold ArtinGalois.InducedDeterminant.NDetRk1
  intro hLoc hM _ hO _ hRes hOne hGrp _ hSum
  exact ArtinGaloisProofs.DeterminantRankOneFamily.main hLoc hM hO hRes hOne hGrp hSum ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds
