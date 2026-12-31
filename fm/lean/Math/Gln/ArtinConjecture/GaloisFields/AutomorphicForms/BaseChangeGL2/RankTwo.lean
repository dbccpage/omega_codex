import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeGL2.Untwisting
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.BaseChangeRankTwo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.BaseChangeGaloisConductor

theorem rank_two (hM : Main) (hB : Base) (hOps : Ops) (hFS : FunSum) (hConv : ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseTheoremRankGeTwo) (hRamanujanRealPlaceRational : RamanujanRealPlaceRational)
    (hL1c : L1c) (hCI2 : CondInd2) (hSw0 : LocalTwistFactorExchange) (hE23 : WeakInductionBaseChangeTransfer) (hWDb : ArtinGalois.EL.WDb) (hWDc : ArtinGalois.EL.WDc)
    (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hInd : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd f S)
    (π : RamanujanSelberg.Form ℚ) (hπ : Sph π.φ) (h2 : π.n = 2) : ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC π S := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φπ, hφπ⟩ := exists_ofForm hM hOps hL hπ
  obtain ⟨o, ⟨ho1, hos, -⟩, -⟩ := (hB.tw ℚ).2.2
  obtain ⟨φo, hφo⟩ := exists_ofForm hM hOps hL hos
  have hfin : {v | ¬ (φπ.fin v).Unr}.Finite := Filter.eventually_cofinite.1 φπ.unr
  have hfino : {v | ¬ (φo.fin v).Unr}.Finite := Filter.eventually_cofinite.1 φo.unr
  obtain ⟨v0⟩ := nonempty_finite_place_rat
  let S0 : Finset (RamanujanSelberg.Pl ℚ) := insert v0 (hfin.toFinset ∪ hfino.toFinset)
  have hv0 : v0 ∈ S0 := Finset.mem_insert_self _ _
  have hS0ne : S0.Nonempty := ⟨v0, hv0⟩
  have hunr : ∀ v ∉ S0, (φπ.fin v).Unr := fun v hv => by
    by_contra h; exact hv (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hfin.mem_toFinset.2 h)))
  have hunro : ∀ v ∉ S0, (φo.fin v).Unr := fun v hv => by
    by_contra h; exact hv (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfino.mem_toFinset.2 h)))
  have hSKfin := finite_over_set (K := K) (↑S0) S0.finite_toSet
  let SK := hSKfin.toFinset
  have hmemSK : ∀ w, w ∈ SK ↔ w.under (𝓞 ℚ) ∈ S0 := fun w => by simp [SK]
  have hSKne : SK.Nonempty := by
    obtain ⟨w, hw⟩ := exists_over (K := K) v0
    exact ⟨w, (hmemSK w).2 (hw ▸ hv0)⟩
  obtain ⟨V, hVirr, hConvK⟩ := hConv a ε r hL K 2 SK le_rfl hSKne
  let D : ∀ v : RamanujanSelberg.Pl ℚ, LocalCorrespondence.Ms (lf v) := fun v => Classical.choice (hM.llc.2.1.1 (lf v)).1
  choose cf hcf using fun v => hCI2 a ε r hL ℚ K 2 V v (D v)
  obtain ⟨τ', η, φ', hη1, hηs, hae, hφ', hSw⟩ :=
    hSw0 a ε r hL ℚ π φπ S0 D (2 * Module.finrank ℚ K) (S0.sup cf) hφπ hS0ne hunr
  obtain ⟨τo, ηo, φo', hηo1, hηos, haeo, hφo', hSwo⟩ :=
    hSw0 a ε r hL ℚ o φo S0 D (2 * Module.finrank ℚ K) (S0.sup cf) hφo hS0ne hunro
  have hτ's := sph_of_ofForm hφ'
  have hτos := sph_of_ofForm hφo'
  have hτn : τ'.n = 2 := (rank_twist hM hOps hL π η τ' hπ hηs hη1 hτ's hae v0).trans h2
  have hτon : τo.n = 1 := (rank_twist hM hOps hL o ηo τo hos hηos hηo1 hτos haeo v0).trans ho1
  obtain ⟨φs, hAdd⟩ := ((hOps.1 a ε r hL ℚ ℚ).1 φ' φo').2.2.1
  obtain ⟨φK, hRes⟩ := ((hOps.1 a ε r hL ℚ K).1 φs φs).2.2.2.2
  obtain ⟨φK1, hRes1⟩ := ((hOps.1 a ε r hL ℚ K).1 φ' φ').2.2.2.2
  obtain ⟨φK2, hRes2⟩ := ((hOps.1 a ε r hL ℚ K).1 φo' φo').2.2.2.2
  have hsn : φs.n = 3 := by
    have e := (hAdd.1 v0).1
    rw [Fintype.sum_bool] at e
    obtain ⟨e1, -⟩ := hφ'
    obtain ⟨e2, -⟩ := hφo'
    simp only [cond_true, cond_false] at e
    rw [e, ← e1, ← e2, hτn, hτon]
  have hφKn : φK.n = 2 + 1 := by obtain ⟨e, -⟩ := hRes; rw [← e, hsn]
  have hKeep := hOps.2.1 a ε r hL ℚ K
  have hKeepQ := hOps.2.1 a ε r hL ℚ ℚ
  have hKK := hOps.2.1 a ε r hL K K
  have hsm' := small_of_ofForm hM hOps hL hφ'
  have hsmo := small_of_ofForm hM hOps hL hφo'
  have hsmK := (hKeep.2.1 φs φK hRes).1 (small_add hAdd hsm' hsmo)
  have hP1 : Poly φK1 := (hKK.2.2.2.2.1 φK1 φK1).2.2 ((hKeep.2.1 φ' φK1 hRes1).1 hsm')
  have hP2 : Poly φK2 := (hKK.2.2.2.2.1 φK2 φK2).2.2 ((hKeep.2.1 φo' φK2 hRes2).1 hsmo)
  have hdet' : HasAutomorphicDeterminant r φ' :=
    ((hM.comp a ε r hL ℚ (single τ') (fun _ => hτ's)).2 φ' ((ofSum_single_iff hOps hL τ' φ').2 hφ')).2.2.1
  have hdeto : HasAutomorphicDeterminant r φo' :=
    ((hM.comp a ε r hL ℚ (single τo) (fun _ => hτos)).2 φo' ((ofSum_single_iff hOps hL τo φo').2 hφo')).2.2.1
  have hdetK := (hKeep.2.1 φs φK hRes).2.1 ((hKeepQ.2.2.2.1 φ' φo' φs hAdd).1 hdet' hdeto)
  have hdats : HasDat φs (cuspFormDatum τ' + cuspFormDatum τo) := (hKeepQ.2.2.2.1 φ' φo' φs hAdd).2 _ _
    (hasDat_of_ofForm hM hOps hL hφ') (hasDat_of_ofForm hM hOps hL hφo')
  have hdat : HasDat φK (res K (cuspFormDatum τ' + cuspFormDatum τo)) := (hKeep.2.1 φs φK hRes).2.2.2 _ hdats
  have hcond : ∀ v ∈ S0, ∀ (ψ : Fam K) (θ : Fam ℚ), (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = v → UTw (V w) (ψ.fin w)) →
      Ind ψ θ → CondLe ε (D v) (θ.fin v) (S0.sup cf) := fun v hv ψ θ h hI =>
    condLe_mono (hcf v ψ θ h hI) (Finset.le_sup hv)
  have hVirr' : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) ∈ S0 → (V w).Irr := fun w hw => hVirr w ((hmemSK w).2 hw)
  have htw1 := twist_compatible_of_places_above hM hOps hL hB.dict hFS hRamanujanRealPlaceRational hL1c hWDb hWDc hRk hInd τ' φ' hφ' S0 v0 hv0 D
    (2 * Module.finrank ℚ K) (S0.sup cf) hSw 2 le_rfl V hVirr' hcond φK1 hRes1
  have htw2 := twist_compatible_of_places_above hM hOps hL hB.dict hFS hRamanujanRealPlaceRational hL1c hWDb hWDc hRk hInd τo φo' hφo' S0 v0 hv0 D
    (2 * Module.finrank ℚ K) (S0.sup cf) hSwo 2 le_rfl V hVirr' hcond φK2 hRes2
  have hAddK : Add φK1 φK2 φK := ((hOps.2.2.1 ℚ K).2.1 φ' φo' φs φK1 φK2 φK hRes1 hRes2 hRes).2 hAdd
  obtain ⟨T, hTs, hTae⟩ := hConvK φK (res K (cuspFormDatum τ' + cuspFormDatum τo)) hφKn hsmK hdetK hdat
    (fun σ ψ ζ hσn hσ hU hT => by
      have hU' : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) ∈ S0 → UTw (V w) (ψ.fin w) := fun w hw => hU w ((hmemSK w).2 hw)
      obtain ⟨ζ1, hT1⟩ := ((hOps.1 a ε r hL K K).1 φK1 ψ).1
      obtain ⟨ζ2, hT2⟩ := ((hOps.1 a ε r hL K K).1 φK2 ψ).1
      obtain ⟨hN1, hi1⟩ := htw1 σ ψ ζ1 hσn hσ hU' hT1
      obtain ⟨hN2, hi2⟩ := htw2 σ ψ ζ2 hσn hσ hU' hT2
      have hA : Add ζ1 ζ2 ζ := (hOps.2.2.1 K K).2.2.2.1 φK1 φK2 φK ψ ζ1 ζ2 ζ hAddK hT1 hT2 hT
      have hPψ : Poly ψ := (hKK.2.2.2.2.1 ψ ψ).2.2 (small_of_ofForm hM hOps hL hσ)
      have hPζ1 : Poly ζ1 := (hKK.2.2.1 φK1 ψ ζ1 hT1).2.1 hP1 hPψ
      have hPζ2 : Poly ζ2 := (hKK.2.2.1 φK2 ψ ζ2 hT2).2.1 hP2 hPψ
      refine ⟨((hOps.2.2.2.2 a ε r hL K K).2.1 ζ1 ζ2 ζ).2.1 hA hPζ1 hPζ2 hN1 hN2, fun w hw => ?_⟩
      have hw' := (hmemSK w).1 hw
      exact inv_add (hA.1 w) (fun b => by cases b; exacts [hi2 w hw', hi1 w hw']))
  have hTsum : IsSum T := ⟨unitary_two hB.adj hM.orth hM.lrs hB.ip T hTs τ' τo hτ's hτos hTae, hTs⟩
  obtain ⟨ξ, hξ⟩ := hM.norm ℚ K τo hτon hτos
  have hξsum : IsSum (single ξ) := (hB.dict ℚ K).2.2.2 τo (single ξ) hξ.1
  have hξae : EqAtAlmostAllPlaces (isobaricSumDatum (single ξ)) (res K (cuspFormDatum τo)) := ((hB.dict ℚ K).2.1 τo (single ξ) hτos hξsum).1 hξ.1
  rw [datS_single] at hξae
  have hξs : Sph ξ.φ := hξsum.2 (⟨0, Nat.one_pos⟩ : Fin 1)
  obtain ⟨X, hX⟩ := hInd ξ hξs
  have hXsum : IsSum X := (hB.dict ℚ K).2.2.1 ξ X hX
  have hXae : EqAtAlmostAllPlaces (isobaricSumDatum X) (ind ℚ (cuspFormDatum ξ)) := ((hB.dict ℚ K).1 ξ X hξs hXsum).1 hX
  obtain ⟨i, hi⟩ := exists_near hM.orth hM.lrs hB.ip T hTsum τ' τo hτ's hτos ξ hξs hξae X hXsum hXae hTae
  obtain ⟨T', hT'sum, hT'eq⟩ := remove T hTsum i
  have hT'ae : EqAtAlmostAllPlaces (res K (cuspFormDatum τ')) (isobaricSumDatum T') := by
    filter_upwards [hTae, hi, hξae] with w h1 h2 h3 m hm
    have e1 : res K (cuspFormDatum τ') w m + res K (cuspFormDatum τo) w m = isobaricSumDatum T w m := h1 m hm
    have e4 := hT'eq w m
    have e2 := h2 m hm
    have e3 := h3 m hm
    linear_combination e1 + e4 + e2 + e3
  exact untwist hM hB hOps hE23 hL π η τ' hπ hηs hη1 hae T' hT'sum.2 hT'ae

end ArtinGaloisProofs.BaseChangeRankTwo
