import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.IwahoriSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.AutomorphicTheorems

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace DworkFamily.T
noncomputable section
open TameTaylorWilesSystems TameTaylorWilesSystems.A2 DworkFamily.IwahoriCongruence

theorem automorphicCongruenceSplitPlaces_of_hypotheses (hU : TameTaylorWilesSystems.T.DefiniteUnitaryDatumExists) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (hA : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceBetweenLevelCharacters) (hS : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.SphOut)
    (hI : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.LocalIsotypicVectorOfOccurrence) (hPs : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) : DworkFamily.T.AutomorphicCongruenceSplitPlaces := by
  intro n u
  refine ⟨n + 1, ?_⟩
  intro l _ K _ ι π D U hr hap hCl hord hL hD hUd hne hdj hsc hUi hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨T, hTD, hTc, hTm, 𝒢, hG⟩ := exists_G hU hFl ι hr hD hne hsc
  have hu := pos_u hr hap
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP hl => (hL P hP hl).1
  obtain ⟨𝒟⟩ := hG (wtU K n u) (wtOk_wtU_of_pos_of_odd hu hr.odd) (.inr hspl)
  obtain ⟨x₀, hx₀⟩ := 𝒟.desc π (hasPrescribedLocalTypes_self T hr hap)
  have hdjW : Disjoint D (U ∪ PlacesOverPrime₆ l) :=
    Set.disjoint_union_right.2 ⟨hdj, Set.disjoint_left.2 fun P hP h => hD.ne P hP h.2⟩
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives hfd hFl (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hD) (splitPlaces_union hUd hspl) hdjW hTD hTc
  have hdiv : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → l ∣ Ideal.absNorm w.asIdeal - 1 := fun w hw hl => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    have hPU : P ∈ U := (hq.mem w hw P o).resolve_right fun h => hl ((mem_asIdeal_iff_mem_of_liesOver o).2 h.2)
    have h1 : TameTaylorWilesSystems.residueFieldCard₃ K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2
    have h2 : TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
    rw [h2] at h1
    exact (Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))).1 h1.symm
  have hchi : ∀ w : TameTaylorWilesSystems.Pl K, ∃ χ : Fin n → Fv w → Ql l,
      (w ∈ Q → (∀ j, IsTameChar w (χ j)) ∧ ∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      (w ∈ Q → (l : 𝓞 K) ∉ w.asIdeal → ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y) ∧
      ((l : 𝓞 K) ∈ w.asIdeal → ∀ j y, χ j y = 1) := fun w => by
    by_cases hw : w ∈ Q ∧ (l : 𝓞 K) ∉ w.asIdeal
    · obtain ⟨χ, h⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w n 1 (by rw [pow_one]; omega)
        (by rw [pow_one]; exact hdiv w hw.1 hw.2)
      exact ⟨χ, fun _ => ⟨h.1, h.2.1⟩, fun _ _ => h.2.2, fun h' => absurd h' hw.2⟩
    · exact ⟨fun _ _ => 1, fun _ => ⟨fun _ => ⟨rfl, by simp, by simp⟩, by simp⟩,
        fun h1 h2 => absurd ⟨h1, h2⟩ hw, fun _ _ _ => rfl⟩
  choose χ hχ using hchi
  let J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w n) := fun w => IwahoriSubgroup₃ w n
  let η' : ∀ w : TameTaylorWilesSystems.Pl K, Gv w n → Ql l := fun w => chB w (fun i : Fin n => i.val) (χ w)
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J (fun _ _ => (1 : Ql l)) := adm_one hq.gd hq.apart
    (fun _ _ => UnitaryFormTowers.parahoric_le_integral _) (fun _ _ => ⟨1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩)
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η' := admissible_iwahori_tameChar hq.gd hq.apart χ fun w hw => ((hχ w).1 hw).1
  obtain ⟨P₀, hP₀, ho⟩ := hord
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
    small_lev' 𝒢 (lt_relIndex (hD.max P₀ hP₀) (hD.ne P₀ hP₀) ho) Q J hq.gd fun _ _ => par_open _
  have hv0 := first_vec 𝒢 𝒟 hx₀ hq J hA1 (fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨hP, y, h0, hy⟩ : PolarisedDeformation.HasIwahoriFixedVector π P :=
      (hq.mem w hw P o).elim (fun h => (hUi P h).1) fun h => (hL P h.1 h.2).2
    have e := S1.place_eq_of_over o hP
    subst e
    exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩)
    (fun P hP h1 h2 => hout P hP h1 (fun h => h2 (.inl h)) fun h => h2 (.inr ⟨hP, h⟩))
  have hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖η' w g - 1‖ < 1 := fun w hw g hg =>
    ReductionIsomorphism.norm_blockChar_sub_one_lt_one ((hχ w).1 hw).1 ((hχ w).1 hw).2 hg
  obtain ⟨x', hv', hcg⟩ := hA l n K T ι π 𝒢 _ 𝒟 Q J (fun _ _ => 1) η' hr.odd hfd hTm hA1 hA2 hsm
    (fun w hw g hg => ⟨by simp, norm_le_of_close (hcl w hw g hg), by
      rw [norm_sub_rev]; exact hcl w hw g hg⟩) x₀ hv0
  have hm := 𝒟.mem x'
  rw [hx₀] at hcg
  refine ⟨𝒟.π x', hm.conjSelfDual₂, (ap_iff hu hr.odd).2 hm.wt, hcg, fun P hP => hm.ut P (hD.max P hP) (hTc P hP),
    ?_, ?_, fun P hP h1 h2 h3 => out_sph hS 𝒢 𝒟 hq hA2 hv' hP h1 ?_⟩
  · intro P hP
    obtain ⟨w, hw, P', o, g, hg, rfl⟩ := hq.cov P (.inl hP)
    have hl' : (l : 𝓞 K) ∉ w.asIdeal := fun h =>
      hUd.ne _ hP ((PolarisedDeformation.hi.nat_smul_mem g l).2 ((mem_asIdeal_iff_mem_of_liesOver o).1 h))
    obtain ⟨z, h0, hz⟩ := hI l n K T ι π 𝒢 _ 𝒟 Q J η' x' w hA2 hv' hw (par_compact _)
    obtain ⟨X, hX⟩ : ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries (𝒟.π x') P' X := by
      refine hPs n K (𝒟.π x') w P' (fun i y => ι (χ w i y)) hn0 hm.conjSelfDual₂.1 o
        (fun i => S1.tame_map ι (((hχ w).1 hw).1 i)) (fun i j hij => ?_) (iso_ne h0 fun g hg => ?_)
      · obtain ⟨y, h1, h2⟩ := (hχ w).2.1 hw hl' i j hij
        exact ⟨y, h1, fun e => h2 (ι.injective e)⟩
      · rw [hz g hg, S1.map_blockCharacter₂]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hLo n K (𝒟.π x') P' hn0 hfd hm.conjSelfDual₂.1
    obtain ⟨-, -, -, -, -, h6, -⟩ := h11 g hg hm.conjSelfDual₂
    exact h6 X hX
  · intro P hP hl
    obtain ⟨w, hw, P', o, g, hg, rfl⟩ := hq.cov P (.inr ⟨hP, hl⟩)
    have hl' : (l : 𝓞 K) ∈ w.asIdeal := (mem_asIdeal_iff_mem_of_liesOver o).2 ((PolarisedDeformation.hi.nat_smul_mem g l).1 hl)
    obtain ⟨z, h0, hz⟩ := hI l n K T ι π 𝒢 _ 𝒟 Q J η' x' w hA2 hv' hw (par_compact _)
    have hz1 : ∀ k ∈ AutomorphicRepresentationsGL.Iw w n, ((𝒟.π x').loc w).π k z = z := fun k hk => by
      have e1 : η' w k = 1 := Finset.prod_eq_one fun j _ => (hχ w).2.2 hl' j _
      rw [hz k (automorphic_iwahori_le_iwahori hk), e1]
      simp
    have hiw : PolarisedDeformation.HasIwahoriFixedVector (𝒟.π x') P' := by
      have hP' := o.1
      have e := S1.place_eq_of_over o hP'
      subst e
      exact ⟨hP', z, h0, hz1⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hLo n K (𝒟.π x') P' hn0 hfd hm.conjSelfDual₂.1
    obtain ⟨-, -, -, h4, -⟩ := h11 g hg hm.conjSelfDual₂
    exact h4 hiw
  · rintro (h | h)
    · exact h2 h
    · exact h3 h.2

theorem cg1' (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hJ : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (lo : PolarisedDeformation.K.Lo) (G : BaseChangeAndInduction.Glob)
    (fl : PolarisedDeformation.K.Fl) (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) : DworkFamily.T.AutomorphicCongruenceSplitPlaces :=
  automorphicCongruenceSplitPlaces_of_hypotheses (TameTaylorWilesSystems.T.unitaryDatumExists_of_local_transfer hU hD hJ lo) fl lo TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congA TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.sphOut TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.isoQ (TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw S G)

end
end DworkFamily.T
