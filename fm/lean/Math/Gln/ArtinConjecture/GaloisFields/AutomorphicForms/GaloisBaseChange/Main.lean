import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.NiceTwists
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeGaloisConductor
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

section ae
variable {F : Type} [Field F] [NumberField F]
theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := h.mono fun _ h m hm => (h m hm).symm
theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h.and h').mono fun _ h m hm => (h.1 m hm).trans (h.2 m hm)
theorem ae_mul {a b c d : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces (a * c) (b * d) :=
  (h.and h').mono fun _ h m hm => by simp only [Pi.mul_apply]; rw [h.1 m hm, h.2 m hm]
theorem ae_refl (a : Dat F) : EqAtAlmostAllPlaces a a := Filter.Eventually.of_forall fun _ _ _ => rfl
end ae

theorem condLe_mono {ε : LocalCorrespondence.EpsilonFactorFunction} {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {n : ℕ} {V : WD x n} {c c' : ℕ}
    (h : CondLe ε D V c) (hc : c ≤ c') : CondLe ε D V c' := by
  intro Φ hΦ
  obtain ⟨b, f, hf, h⟩ := h Φ hΦ
  exact ⟨b, f, hf.trans (by exact_mod_cast hc), h⟩

theorem baseChange_galois (hM : Main) (hB : Base) (hOps : Ops) (hFS : FunSum) (hConv : ConverseTheoremLocalTwists) (hRamanujanRealPlaceRational : RamanujanRealPlaceRational)
    (hL1c : L1c) (hCI2 : CondInd2) (hSw0 : LocalTwistFactorExchange) (hE23 : WeakInductionBaseChangeTransfer) (hWDb : ArtinGalois.EL.WDb) (hWDc : ArtinGalois.EL.WDc)
    (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks) : InducibleGaloisBaseChange := by
  intro K _ hGal hInd π hπ
  haveI := isGalois_of_galQ K hGal
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  by_cases h1 : π.n = 1
  · obtain ⟨g, hg⟩ := hM.norm ℚ K π h1 hπ
    exact ⟨single g, hg.1⟩
  have h2 : 2 ≤ π.n := by have := π.pos; omega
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
  have hn1 : 1 ≤ π.n - 1 := by omega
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
  obtain ⟨g, hgs, hgn, hgae⟩ := (hB.tw ℚ).2.1 η hηs
  have hgn1 : g.n = 1 := hgn.trans hη1
  have hprod : EqAtAlmostAllPlaces (cuspFormDatum η * cuspFormDatum g) 1 := dat_mul_star hM hOps hL η g hηs hη1 hgs hgae
  obtain ⟨ξ, hξ⟩ := hM.norm ℚ K g hgn1 hgs
  have hξbc := hξ.1
  have hξsum : IsSum (single ξ) := (hB.dict ℚ K).2.2.2 g (single ξ) hξbc
  have hξae : EqAtAlmostAllPlaces (isobaricSumDatum (single ξ)) (res K (cuspFormDatum g)) := ((hB.dict ℚ K).2.1 g (single ξ) hgs hξsum).1 hξbc
  rw [datS_single] at hξae
  have hξs : Sph ξ.φ := hξsum.2 (⟨0, Nat.one_pos⟩ : Fin 1)
  have hξn : ξ.n = 1 := by
    have := hξbc.2.2.1
    change (∑ _i : Fin 1, ξ.n) = g.n at this
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at this
    exact this.trans hgn1
  choose gi hgis hgin hgiae using fun i => (hB.tw K).1 (T.f i) ξ (hTs i) hξs hξn
  let S : RamanujanSelberg.RealIsobaricSum K := ⟨T.r, gi, T.x⟩
  have hS1 : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum T * cuspFormDatum ξ) := by
    filter_upwards [Filter.eventually_all.2 hgiae] with v hv m hm
    simp only [isobaricSumDatum, S, Pi.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i m hm]; simp only [Pi.mul_apply, mul_assoc]
  have hS2 : EqAtAlmostAllPlaces (isobaricSumDatum T * cuspFormDatum ξ) (res K (cuspFormDatum π * cuspFormDatum η) * res K (cuspFormDatum g)) :=
    ae_mul (ae_trans (ae_symm hTae) (ae_res hae)) hξae
  have hS3 : res K (cuspFormDatum π * cuspFormDatum η) * res K (cuspFormDatum g) = res K (cuspFormDatum π * (cuspFormDatum η * cuspFormDatum g)) := by
    funext w m; simp only [res, Pi.mul_apply, mul_assoc]
  have hS4 : EqAtAlmostAllPlaces (res K (cuspFormDatum π * (cuspFormDatum η * cuspFormDatum g))) (res K (cuspFormDatum π)) := by
    have := ae_res (K := K) (ae_mul (ae_refl (cuspFormDatum π)) hprod)
    rwa [mul_one] at this
  have hSae : EqAtAlmostAllPlaces (isobaricSumDatum S) (res K (cuspFormDatum π)) := ae_trans hS1 (ae_trans hS2 (hS3 ▸ hS4))
  have hSu : S.Unitary := (hE23 ℚ K).2 π S hπ hgis (ae_symm hSae)
  exact ⟨S, ((hB.dict ℚ K).2.1 π S hπ ⟨hSu, hgis⟩).2 hSae⟩
end ArtinGaloisProofs.BaseChangeGaloisConductor
