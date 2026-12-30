import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.SupportTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.Existence
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.Main
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.topField
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.SupportRestrictionCharacters ArtinGalois.DeepPlaceCyclicExtension DworkFamily.St ArtinGalois.TopFieldSteps

theorem isSumOfCharacters_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {U U' : LocalCorrespondence.WD x n} (hi : LocalCorrespondence.WD.Iso U' U) (h : IsSumOfCharacters U) : IsSumOfCharacters U' := by
  obtain ⟨χ, Xu, hXu⟩ := h
  obtain ⟨Y, -, hY⟩ := hi
  refine ⟨χ, Y⁻¹ * Xu, fun w => ?_⟩
  have e : U'.ρ w * (Y⁻¹ : GL (Fin n) ℂ).val = (Y⁻¹ : GL (Fin n) ℂ).val * U.ρ w := by
    calc U'.ρ w * (Y⁻¹ : GL (Fin n) ℂ).val
        = (Y⁻¹ : GL (Fin n) ℂ).val * (Y.val * U'.ρ w) * (Y⁻¹ : GL (Fin n) ℂ).val := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (Y⁻¹ : GL (Fin n) ℂ).val * U.ρ w := by
          rw [← hY, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  rw [Units.val_mul, ← mul_assoc, e, mul_assoc, hXu, ← mul_assoc]

theorem sph_of_member {k : Fld} [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (h : Tw.Member e t f) : Sph f.φ := by
  refine Filter.eventually_cofinite.2 ((Tw.S.finite_toSet).subset fun v hv => ?_)
  by_contra hn
  exact hv ⟨_, h.2.2.1 ⟨v, hn⟩⟩

theorem assemble (hLoc : UniformLocalGaloisExtension) (hFld : Fields) (hK1 : SuppK1) (hDat : WeakBaseChangeSatakeData) (hPar : IsobaricSumLocalParameter) :
    ArtinGalois.TopFieldLocalInputs.TopFieldT := by
  intro htemperedMember hLLC
  unfold ArtinGalois.TopFieldSupport.TopField
  intro hIns hX16 hS2c hFin k k' L K _ _ _ _ hS T Tw hBase hd
  have hSan : LocalCorrespondence.LocalDataNonempty := hLLC.2.1
  have hSubgroupTreeOfCharts : ArtinGalois.AutomorphicAnalyticInputs.Tree := hIns.1
  have hA12 : ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma := hIns.2.2.2.2.2.2
  have hStepEx := ArtinGalois.BoundedStepLemmas.stepEx_holds
  let Z : Finset (RamanujanSelberg.Pl k) := Tw.S ∪ T.Sig
  have hZ : ∀ w : Z, w.1 ∈ Tw.S ∨ w.1 ∈ T.Sig := fun w => Finset.mem_union.1 w.2
  choose y jw hN e1 he1 using fun w : Z => hLoc hIns hFin htemperedMember hLLC k k' L K hS T Tw hBase hd w.1 (hZ w)
  obtain ⟨k1, k1', K'', L'', h1, h2, h3, h4, -, hK, -, i1, i2, i3, i4, i5, hB1, hs1, hs2, hTow, hfd, hgal, hlay, hunr,
    hext⟩ := hFld k k' L K hS hBase Z y jw hN
  have pkg : letI := ArtinGalois.alg ((h1.trans h2).trans h3); letI := ArtinGalois.alg h3; letI := ArtinGalois.alg (h1.trans h2);
      ∀ u : RamanujanSelberg.Pl K'', u.under (𝓞 k) ∈ Z →
      ∃ jj : LocalCorrespondence.Ext (LocalCorrespondence.lf (u.under (𝓞 k))) (LocalCorrespondence.lf (u.under (𝓞 k1'))), jj.Over ∧
      ∀ e ≥ Finset.univ.sup e1, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t → ∀ f : RamanujanSelberg.Form k, Tw.Member e t f →
      ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
      ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf (u.under (𝓞 k))) f.n, Loc (u.under (𝓞 k)) f.φ σ →
      ∃ (A2 : RamanujanSelberg.RealIsobaricSum k1') (V2 : LocalCorrespondence.WD (LocalCorrespondence.lf (u.under (𝓞 k1'))) f.n), IsSum A2 ∧
        ArtinGalois.EntirenessBoundedConductor.IsBC (h1.trans h2) t A2 ∧ IsobaricHasFiniteParameter r (u.under (𝓞 k1')) A2 V2 ∧ IsSumOfCharacters V2 ∧
        IsResS jj (r _ f.n σ) V2 ∧ ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (r _ f.n σ) := by
    intro u hu
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hs2 with heq | hs2'
    · subst heq
      letI a04' : Algebra k K'' := ArtinGalois.alg (h1.trans h3)
      letI a12 : Algebra k k1' := ArtinGalois.alg h1
      letI a34 : Algebra k1' K'' := ArtinGalois.alg h3
      let wZ : Z := ⟨u.under (𝓞 k), hu⟩
      have hv : (u.under (𝓞 k1')).under (𝓞 k) = u.under (𝓞 k) := under_fld h1 h3 u
      obtain ⟨j1, i, hj1, hc⟩ := hext wZ (u.under (𝓞 k1')) hv
      refine ⟨j1, hj1, ?_⟩
      intro e he t hMem f hSphericalPointProperty a ε r hL σ hσ
      have he' : e1 wZ ≤ e := (Finset.le_sup (f := e1) (Finset.mem_univ wZ)).trans he
      obtain ⟨hBd, V0, hR0, hC0⟩ := he1 wZ e he' t f hSphericalPointProperty a ε r hL σ hσ
      obtain ⟨A1, hA1, hBC1, hsupp⟩ := hK1 hIns hX16 hStepEx htemperedMember hLLC k k' L K hS Tw hBase k1' h1 hB1 hs1 e t hMem f
        hSphericalPointProperty
      obtain ⟨V1, hR1, hPV1⟩ := hsupp a ε r hL (u.under (𝓞 k)) (u.under (𝓞 k1')) hv j1 hj1 σ hσ
      exact ⟨A1, V1, hA1, hBC1, hPV1,
        isSumOfCharacters_of_isResS hSan (isResS_mid hSan hc (isResS_of_isRes hR0) hR1) hC0, hR1, hBd⟩
    · letI a04' : Algebra k K'' := ArtinGalois.alg ((h1.trans h2).trans h3)
      letI a12 : Algebra k k1 := ArtinGalois.alg h1
      letI a23 : Algebra k1 k1' := ArtinGalois.alg h2
      letI a34 : Algebra k1' K'' := ArtinGalois.alg h3
      letI a13 : Algebra k k1' := ArtinGalois.alg (h1.trans h2)
      let wZ : Z := ⟨u.under (𝓞 k), hu⟩
      let v2 : RamanujanSelberg.Pl k1' := u.under (𝓞 k1')
      let v1 : RamanujanSelberg.Pl k1 := v2.under (𝓞 k1)
      have hv1 : v1.under (𝓞 k) = u.under (𝓞 k) := (under_fld h1 h2 v2).trans (under_fld (h1.trans h2) h3 u)
      obtain ⟨j1, i, hj1, hc⟩ := hext wZ v1 hv1
      obtain ⟨j2, hj2, hsup⟩ := upSup htemperedMember hDat hStepEx hS2c hSan hs2' i3 h2 v1 v2 rfl
      refine ⟨comp j1 j2, over_comp (F := k) (K := k1) (M := k1') (fun _ => rfl) j1 j2 hj1 hj2, ?_⟩
      intro e he t hMem f hSphericalPointProperty a ε r hL σ hσ
      have he' : e1 wZ ≤ e := (Finset.le_sup (f := e1) (Finset.mem_univ wZ)).trans he
      obtain ⟨hBd, V0, hR0, hC0⟩ := he1 wZ e he' t f hSphericalPointProperty a ε r hL σ hσ
      obtain ⟨A1, hA1, hBC1, hsupp⟩ := hK1 hIns hX16 hStepEx htemperedMember hLLC k k' L K hS Tw hBase k1 h1 hB1 hs1 e t hMem f
        hSphericalPointProperty
      obtain ⟨V1, hR1, hPV1⟩ := hsupp a ε r hL (u.under (𝓞 k)) v1 hv1 j1 hj1 σ hσ
      have hC1 : IsSumOfCharacters V1 := isSumOfCharacters_of_isResS hSan (isResS_mid hSan hc (isResS_of_isRes hR0) hR1) hC0
      obtain ⟨A2, hA2, hBC2⟩ := upEx htemperedMember hDat hStepEx Tw hMem.1 hs2' i3 h1 h2 A1 hA1 hBC1
      obtain ⟨V2, hR2, hPV2⟩ := hsup k Tw e t hMem.1 h1 A1 A2 hA1 hA2 hBC1 hBC2 a ε r hL f.n V1 hPV1 hC1
      exact ⟨A2, V2, hA2, hBC2, hPV2, isSumOfCharacters_of_isResS hSan hR2 hC1,
        isResS_trans (fac_comp hSan j1 j2) hR1 hR2, hBd⟩
  refine ⟨K'', hK, i4, hTow, ?_⟩
  letI a04 : Algebra k K'' := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hK)
  letI a0K : Algebra K K'' := ArtinGalois.alg hK
  letI a34 : Algebra k1' K'' := ArtinGalois.alg h3
  letI a13 : Algebra k k1' := ArtinGalois.alg (h1.trans h2)
  refine ⟨Finset.univ.sup e1, fun u hu => ?_⟩
  have huZ : u.under (𝓞 k) ∈ Z := Finset.mem_union.2 hu
  obtain ⟨jj, hjj, hpk⟩ := pkg u huZ
  obtain ⟨j3, hj3⟩ := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (F := k1') (K := K'') u
  refine ⟨comp jj j3, over_comp (F := k) (K := k1') (M := K'') (fun _ => rfl) jj j3 hjj hj3, ?_⟩
  intro e he t hMem f hSphericalPointProperty SK hSph hBC A'' hA'' hAE a ε r hL X hX
  obtain ⟨hP1, hP2, hP3⟩ := hPar hLLC hSubgroupTreeOfCharts a ε r hL
  obtain ⟨σ, hσ⟩ := hP3 k f (u.under (𝓞 k)) (sph_of_member Tw hSphericalPointProperty)
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨A2, V2, hA2, hBC2, hPV2, hC2, hR12, hBd⟩ := hpk e he t hMem f hSphericalPointProperty a ε r hL σ hσ
  have hN2 : V2.N = 0 := ArtinGalois.BoundedStepLemmas.boundedParameters_holds _ _ _ (bounded_of_isRestriction hSan hR12 hBd)
  obtain ⟨χ, hχ⟩ := hP2 _ _ V2 hC2 hN2
  have ht : t ∈ Tw.Floor e := hMem.1
  have hSKs : IsSum SK := (hDat htemperedMember k Tw e t ht K K (hS.le1.trans hS.le2) le_rfl).2.2.2 SK hSph hBC
  have hBCA : ArtinGalois.EntirenessBoundedConductor.IsBC ((hS.le1.trans hS.le2).trans hK) t A'' :=
    (hDat htemperedMember k Tw e t ht K K'' (hS.le1.trans hS.le2) hK).1 SK A'' hSKs hA'' hBC hAE
  have hAEtop : EqAtAlmostAllPlaces (isobaricSumDatum A'') (res K'' (isobaricSumDatum A2)) :=
    (hDat htemperedMember k Tw e t ht k1' K'' (h1.trans h2) h3).2.1 A2 A'' hA2 hA'' hBC2 hBCA
  have hLay : ∀ (M : Fld) [NumberField M] (hM : k1' ≤ M), ArtinGalois.FieldTowers.ALayer k1' L'' M →
      ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A2))) := by
    intro M _ hM hML
    obtain ⟨M0, i0, hM0L, hM0s⟩ := hlay M hM hML
    have hkM0 : k ≤ M0 := hS.le1.trans hM0L.1
    obtain ⟨B, hB, hBB⟩ := (hDat htemperedMember k Tw e t ht M0 M0 hkM0 le_rfl).2.2.1 (hMem.2.2 M0 hkM0 hM0L)
    obtain ⟨SM, hSM, hBCM⟩ : ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ ArtinGalois.EntirenessBoundedConductor.IsBC ((h1.trans h2).trans hM) t SM := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hM0s with heq | hs'
      · subst heq
        exact ⟨B, hB, hBB⟩
      · exact upEx htemperedMember hDat hStepEx Tw ht hs' inferInstance hkM0 (steps1_le hs') B hB hBB
    exact ⟨SM, hSM, (hDat htemperedMember k Tw e t ht k1' M (h1.trans h2) hM).2.1 A2 SM hA2 hSM hBC2 hBCM⟩
  letI a24 : Algebra k1' L'' := ArtinGalois.alg (h3.trans h4)
  letI a14 : Algebra k L'' := ArtinGalois.alg ((h1.trans h2).trans (h3.trans h4))
  have hU : ∀ P : RamanujanSelberg.Pl L'', P.asIdeal.under (𝓞 k1') = (u.under (𝓞 k1')).asIdeal →
      P.asIdeal.ramificationIdx (𝓞 k1') = 1 := by
    intro P hP
    apply hunr P
    have e0 : P.under (𝓞 k1') = u.under (𝓞 k1') := HeightOneSpectrum.ext hP
    have e1' := under_fld (h1.trans h2) (h3.trans h4) P
    rw [← e1', e0, under_fld (h1.trans h2) h3 u]
    exact huZ
  obtain ⟨V', hR3, hPV3⟩ := hA12 k1' L'' K'' h3 h4 hfd hgal A2 hA2 A'' hA'' hAEtop hLay a ε r hL (u.under (𝓞 k1'))
    f.n V2 hU hPV2 ⟨χ, hχ⟩ u j3 rfl hj3
  have hR : IsResS (comp jj j3) (r _ f.n σ) V' := isResS_trans (fac_comp hSan jj j3) hR12 (isResS_of_isRes hR3)
  have hC3 : IsSumOfCharacters V' := isSumOfCharacters_of_isResS hSan (isResS_of_isRes hR3) hC2
  obtain ⟨hn, hiso⟩ := hP1 K'' A'' X u f.n V' hX hPV3
  exact ⟨hn, isResS_cast hn (X.fin u) V' _ hiso hR, isSumOfCharacters_cast hn (X.fin u) (isSumOfCharacters_of_iso hiso hC3)⟩

end ArtinGaloisProofs.topField
