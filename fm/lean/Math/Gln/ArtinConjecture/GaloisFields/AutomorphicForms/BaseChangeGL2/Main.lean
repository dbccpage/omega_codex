import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeGL2.RankTwo
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.BaseChangeRankTwo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.BaseChangeGaloisConductor

theorem baseChange_galois_of_hypotheses (hM : Main) (hB : Base) (hOps : Ops) (hFS : FunSum) (hConv : ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseTheoremRankGeTwo) (hRamanujanRealPlaceRational : RamanujanRealPlaceRational)
    (hL1c : L1c) (hCI2 : CondInd2) (hSw0 : LocalTwistFactorExchange) (hE23 : WeakInductionBaseChangeTransfer) (hWDb : ArtinGalois.EL.WDb) (hWDc : ArtinGalois.EL.WDc)
    (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks) : InducibleGaloisBaseChange := by
  intro K _ hGal hInd π hπ
  have := isGalois_of_galQ K hGal
  by_cases h1 : π.n = 1
  · obtain ⟨g, hg⟩ := hM.norm ℚ K π h1 hπ
    exact ⟨single g, hg.1⟩
  by_cases h2 : π.n = 2
  · exact rank_two hM hB hOps hFS hConv hRamanujanRealPlaceRational hL1c hCI2 hSw0 hE23 hWDb hWDc hRk K hInd π hπ h2
  have h3 : 3 ≤ π.n := by have := π.pos; omega
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φπ, hφπ⟩ := exists_ofForm hM hOps hL hπ
  have hfin : {v | ¬ (φπ.fin v).Unr}.Finite := Filter.eventually_cofinite.1 φπ.unr
  obtain ⟨v0⟩ := nonempty_finite_place_rat
  let S0 : Finset (RamanujanSelberg.Pl ℚ) := insert v0 hfin.toFinset
  have hv0 : v0 ∈ S0 := Finset.mem_insert_self _ _
  have hS0ne : S0.Nonempty := ⟨v0, hv0⟩
  have hunr : ∀ v ∉ S0, (φπ.fin v).Unr := fun v hv => by
    by_contra h; exact hv (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 h))
  have hSKfin := finite_over_set (K := K) (↑S0) S0.finite_toSet
  let SK := hSKfin.toFinset
  have hmemSK : ∀ w, w ∈ SK ↔ w.under (𝓞 ℚ) ∈ S0 := fun w => by simp [SK]
  have hSKne : SK.Nonempty := by
    obtain ⟨w, hw⟩ := exists_over (K := K) v0
    exact ⟨w, (hmemSK w).2 (hw ▸ hv0)⟩
  have hn1 : 2 ≤ π.n - 1 := by omega
  obtain ⟨V, hVirr, hConvK⟩ := hConv a ε r hL K (π.n - 1) SK hn1 hSKne
  let D : ∀ v : RamanujanSelberg.Pl ℚ, LocalCorrespondence.Ms (lf v) := fun v => Classical.choice (hM.llc.2.1.1 (lf v)).1
  choose cf hcf using fun v => hCI2 a ε r hL ℚ K (π.n - 1) V v (D v)
  obtain ⟨τ', η, φ', hη1, hηs, hae, hφ', hSw⟩ :=
    hSw0 a ε r hL ℚ π φπ S0 D ((π.n - 1) * Module.finrank ℚ K) (S0.sup cf) hφπ hS0ne hunr
  have hτ's := sph_of_ofForm hφ'
  have hτn : τ'.n = π.n := rank_twist hM hOps hL π η τ' hπ hηs hη1 hτ's hae v0
  obtain ⟨φK, hRes⟩ := ((hOps.1 a ε r hL ℚ K).1 φ' φ').2.2.2.2
  have hφKn : φK.n = π.n - 1 + 1 := by
    obtain ⟨h, -⟩ := hRes; obtain ⟨h', -⟩ := hφ'
    rw [← h, ← h', hτn]; omega
  have hsmφ' := small_of_ofForm hM hOps hL hφ'
  have hKeep := hOps.2.1 a ε r hL ℚ K
  have hsmK := (hKeep.2.1 φ' φK hRes).1 hsmφ'
  have hdet' : HasAutomorphicDeterminant r φ' :=
    ((hM.comp a ε r hL ℚ (single τ') (fun _ => hτ's)).2 φ' ((ofSum_single_iff hOps hL τ' φ').2 hφ')).2.2.1
  have hdetK := (hKeep.2.1 φ' φK hRes).2.1 hdet'
  have hdat : HasDat φK (res K (cuspFormDatum τ')) := (hKeep.2.1 φ' φK hRes).2.2.2 _ (hasDat_of_ofForm hM hOps hL hφ')
  have hcond : ∀ v ∈ S0, ∀ (ψ : Fam K) (θ : Fam ℚ), (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = v → UTw (V w) (ψ.fin w)) →
      Ind ψ θ → CondLe ε (D v) (θ.fin v) (S0.sup cf) := fun v hv ψ θ h hI =>
    condLe_mono (hcf v ψ θ h hI) (Finset.le_sup hv)
  have htw := twist_compatible_of_places_above hM hOps hL hB.dict hFS hRamanujanRealPlaceRational hL1c hWDb hWDc hRk hInd τ' φ' hφ' S0 v0 hv0 D
    ((π.n - 1) * Module.finrank ℚ K) (S0.sup cf) hSw (π.n - 1) le_rfl V
    (fun w hw => hVirr w ((hmemSK w).2 hw)) hcond φK hRes
  obtain ⟨T, hTs, hTae⟩ := hConvK φK (res K (cuspFormDatum τ')) hφKn hsmK hdetK hdat (fun σ ψ η hσn hσ hU hT => by
    obtain ⟨h1, h2⟩ := htw σ ψ η hσn hσ (fun w hw => hU w ((hmemSK w).2 hw)) hT
    exact ⟨h1, fun w hw => h2 w ((hmemSK w).1 hw)⟩)
  exact untwist hM hB hOps hE23 hL π η τ' hπ hηs hη1 hae T hTs hTae

end ArtinGaloisProofs.BaseChangeRankTwo

theorem ArtinGalois.ConverseTheoremRankAtLeastTwo.galoisBaseChangeOfConverseGeTwo_holds : ArtinGalois.ConverseTheoremRankAtLeastTwo.GaloisBaseChangeOfConverseGeTwo := by
  unfold ArtinGalois.ConverseTheoremRankAtLeastTwo.GaloisBaseChangeOfConverseGeTwo
  intro hWDb hWDc _ hM hB hOps hFS hConv hRamanujanRealPlaceRational hL1c hCI2 hSw0 hE23
  exact ArtinGaloisProofs.BaseChangeRankTwo.baseChange_galois_of_hypotheses hM hB hOps hFS hConv hRamanujanRealPlaceRational hL1c hCI2 hSw0 hE23 hWDb hWDc
    (ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc)
