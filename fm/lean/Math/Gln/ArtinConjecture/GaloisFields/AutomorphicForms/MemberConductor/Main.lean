import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.UnitaryBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGaloisProofs.memCondJ

theorem ArtinGalois.ConductorsOfSums.memberConductorOfSumBound_holds : ArtinGalois.ConductorsOfSums.MemberConductorOfSumBound := by
  unfold ArtinGalois.ConductorsOfSums.MemberConductorOfSumBound ArtinGalois.TemperedBaseChangeBounds.MemberConductorOfTemperedSteps ArtinGalois.RamifiedPlaceBounds.MemCondW
  intro hCS htemperedMember _ hCd hEx hTop hIns k k' L K _ _ _ _ hS T Tw hBF hd M
  have hSubgroupTreeOfCharts := hIns.1
  have hMain := hIns.2.1
  obtain ⟨a₀, ε₀, r₀, hL₀⟩ := hSubgroupTreeOfCharts.llc.2.2.1
  obtain ⟨K'', hK, hNF, hTow, C₀, hTS⟩ := hTop hIns k k' L K hS T Tw hBF hd
  letI iKK : Algebra K K'' := ArtinGalois.alg hK
  by_cases hne : (⊥ : IntermediateField K K'') = ⊤
  ·
    have hKK : K = K'' := by
      refine le_antisymm hK fun y hy => ?_
      have h1 : (⟨y, hy⟩ : K'') ∈ (⊥ : IntermediateField K K'') := by rw [hne]; trivial
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 h1
      have : y = x.1 := (congrArg Subtype.val hx).symm
      rw [this]; exact x.2
    subst hKK
    obtain ⟨e₁, he₁⟩ := hTS M
    refine ⟨e₁, fun e he t ht SK hsph hBC a ε r hL u hu i U hU => ?_⟩
    obtain ⟨hUn, -⟩ := sk_facts htemperedMember hS Tw e t ht.1 SK hBC
    have hSK : IsSum SK := ⟨hUn, hsph⟩
    have hAE : EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum SK)) := by
      rw [res_self (i := ArtinGalois.alg hK) (fun _ => rfl)]
      exact Filter.Eventually.of_forall fun _ _ _ => rfl
    obtain ⟨X, hX⟩ := (hMain.comp a₀ ε₀ r₀ hL₀ K SK hsph).1
    obtain ⟨θ, hθ, hθs, -, -⟩ := id hX
    have hb := (he₁ e he t ht SK hsph hBC SK hSK hAE a₀ ε₀ r₀ hL₀ X hX u
      (Or.inl (Finset.mem_union_left _ hu))).2.2 hu
      (fun p => (θ p).n) (fun p => (θ p).fin u) _ (hθs u) i (form_pos (hθ i))
    rw [ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_isL hSubgroupTreeOfCharts.llc hL hL₀ U,
      aW_eq_of_parF hSubgroupTreeOfCharts.compF hL₀ (hsph i) (hθ i) (isLocalParameter_transfer hSubgroupTreeOfCharts.llc hL hL₀ hU)]
    exact hb
  · letI ikK : Algebra k K := ArtinGalois.alg (hS.le1.trans hS.le2)
    letI ikK'' : Algebra k K'' := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hK)
    haveI : IsScalarTower k K K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsTotallyComplex K := NumberField.isTotallyComplex_of_algebra (F := k) K
    have hD : HasBaseChangeWithConductorBound ε₀ r₀ K K'' := chainD hL₀ hMain.comp hEx hCd hTow hne
    choose Cf hCf using fun (w : RamanujanSelberg.Pl K'') (n : ℕ) => hD.2 w n
    have hfin := fin_above (K := k) (K'' := K'') Tw.Sd
    let Cmax := ∑ u'' ∈ hfin.toFinset, ∑ n ∈ Finset.range (Tw.N + 1), Cf u'' n
    let Emax := ∑ u'' ∈ hfin.toFinset, u''.asIdeal.ramificationIdx (𝓞 K)
    obtain ⟨e₁, he₁⟩ := hTS ((Emax + 1) * M + Cmax)
    refine ⟨e₁, fun e he t ht SK hsph hBC a ε r hL u hu i U hU => ?_⟩
    obtain ⟨hUn, hrk⟩ := sk_facts htemperedMember hS Tw e t ht.1 SK hBC
    have hSK : IsSum SK := ⟨hUn, hsph⟩
    obtain ⟨u'', hu''⟩ := exists_above (K := K) (K'' := K'') u
    subst hu''
    have hmem : u''.under (𝓞 k) ∈ Tw.Sd := by rw [← under_under (M := K)]; exact hu
    have hP : u'' ∈ hfin.toFinset := by rw [Set.Finite.mem_toFinset]; exact hmem
    have hn : (SK.f i).n ≤ Tw.N := by
      rw [← hrk]
      exact Finset.single_le_sum (f := fun j => (SK.f j).n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hu' : u''.under (𝓞 k) ∈ Tw.S := Finset.mem_union_left _ hmem
    have key := member hL₀ hMain.comp hSubgroupTreeOfCharts.compF hCS hD.1 SK hSK u'' i (Cf u'' (SK.f i).n) ((Emax + 1) * M + Cmax)
      (hCf u'' (SK.f i).n)
      (fun A'' hA'' hAE X hX => @fun ι _ d U' s hs j hj =>
        (he₁ e he t ht SK hsph hBC A'' hA'' hAE a₀ ε₀ r₀ hL₀ X hX u'' (Or.inl hu')).2.2 hmem d U' s hs j hj)
      U (isLocalParameter_transfer hSubgroupTreeOfCharts.llc hL hL₀ hU)
    rw [ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_isL hSubgroupTreeOfCharts.llc hL hL₀ U]
    have hC' : Cf u'' (SK.f i).n ≤ Cmax := by
      have h1 : Cf u'' (SK.f i).n ≤ ∑ n ∈ Finset.range (Tw.N + 1), Cf u'' n :=
        Finset.single_le_sum (f := fun n => Cf u'' n) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      exact h1.trans (Finset.single_le_sum (f := fun v => ∑ n ∈ Finset.range (Tw.N + 1), Cf v n)
        (fun _ _ => Nat.zero_le _) hP)
    have hE' : u''.asIdeal.ramificationIdx (𝓞 K) ≤ Emax :=
      Finset.single_le_sum (f := fun v : RamanujanSelberg.Pl K'' => v.asIdeal.ramificationIdx (𝓞 K)) (fun _ _ => Nat.zero_le _) hP
    have hpos := ram_pos (K := K) u''
    by_contra hlt
    rw [not_le] at hlt
    have h2 : u''.asIdeal.ramificationIdx (𝓞 K) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε₀ U < (Emax + 1) * M :=
      calc u''.asIdeal.ramificationIdx (𝓞 K) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε₀ U < u''.asIdeal.ramificationIdx (𝓞 K) * M :=
            Nat.mul_lt_mul_of_pos_left hlt hpos
        _ ≤ (Emax + 1) * M := Nat.mul_le_mul_right _ (by omega)
    omega
