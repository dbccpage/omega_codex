import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector

theorem jacobiWeightsMetabelianRigidity_of_torsionFree (hU : AutomorphyLifting.UnitaryFormsExistOddRank) (hB : AutomorphyLifting.T.CongB0) (hO : AutomorphyLifting.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hAt : PolarisedDeformation.K.At) (hP : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (hP' : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (hT : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree)
    (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.JacobiSumWeightsMetabelianRigidity := by
  intro l n u _ K _ ι π r U hr hBf hu hatt hirr hUd hUi hl hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨𝒢, h1, hρ, hE⟩ := hU l n K ι hr.odd hr.one hBf
  obtain ⟨a, ha⟩ := hr.ra
  obtain ⟨𝒟⟩ := hE a (wtOk_of_conjSelfDual hr.conjSelfDual₂ ha)
  obtain ⟨𝒟'⟩ := hE (wtU K n u) (wtOk_wtU_of_pos_of_odd hu hr.odd)
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, ha, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP h => (hBf.ell P hP h).1
  have hW := Ws_Wl_of_split hUd hspl
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty hW (by simp) (by simp) (by simp)
  have hov : ∀ {w : Pl K} {P}, Ov w P → ((l : 𝓞 K) ∈ w.asIdeal ↔ (l : Zb) ∈ P) := fun {w P} o => by
    rw [← o.2]
    exact nat_mem_under K P l
  obtain ⟨P₀, hP₀, hl₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w₀, hw₀, P₁, o₁, hs₁⟩ := hq.cov P₀ (.inr ⟨hP₀, hl₀⟩)
  have hl₁ : (l : 𝓞 K) ∈ w₀.asIdeal := (hov o₁).2 ((UnitaryFormTowers.same_nat hs₁ l).2 hl₀)
  obtain ⟨m₁, h₁⟩ := 𝒟.deep
  obtain ⟨m₂, h₂⟩ := 𝒟'.deep
  obtain ⟨m₃, h₃⟩ := hT K w₀ n
  choose m₄ y₄ hy₀ hy₄ using fun w : Pl K => fix_vec hG π w hn0
  obtain ⟨m, hmdef⟩ : ∃ m, m = m₁ + m₂ + m₃ + Q.sup m₄ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  have hlw : ∀ w ∈ Q.filter (fun w : Pl K => (l : 𝓞 K) ∈ w.asIdeal), (l : 𝓞 K) ∈ w.asIdeal :=
    fun w hw => (Finset.mem_filter.1 hw).2
  have hnw : ∀ w ∈ Q.filter (fun w : Pl K => (l : 𝓞 K) ∈ w.asIdeal), n ≤ Ideal.absNorm w.asIdeal := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    rw [← S1.residueCard_eq_absNorm₁₀ o]
    exact hl P o.1 ((hov o).1 (hlw w hw))
  obtain ⟨ψ, β, hψ'⟩ := w1_all (l := l) (n := n) _ hm hlw hnw
  have hψ : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → _ := fun w hw h => hψ' w (Finset.mem_filter.2 ⟨hw, h⟩)
  have hU' : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ P, Ov w P → P ∈ U := fun w hw h P o =>
    (hq.mem w hw P o).resolve_right fun h' => h ((hov o).2 h'.2)
  have hchi : ∀ w : Pl K, ∃ χ : Fin n → Fv w → Ql l, w ∈ Q → (l : 𝓞 K) ∉ w.asIdeal → (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := fun w => by
    by_cases hw : w ∈ Q ∧ (l : 𝓞 K) ∉ w.asIdeal
    · obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hPU := hU' w hw.1 hw.2 P o
      have h2 := (pow_dvd_residueCard_sub_one hn0 inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2).1
      have h3 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
      rw [h3] at h2
      obtain ⟨χ, h⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w n n
        ((Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le) h2
      exact ⟨χ, fun _ _ => h⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hw⟩
  choose χ hχ using hchi
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun _ _ => (1 : Ql l)) := admissible_iwahoriOrPrincipalCongruence_one hq.gd hq.apart
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (ee ι ψ β χ) := admissible_iwahoriOrPrincipalCongruence hq.gd hq.apart hm
    (fun w hw h => (hψ w hw h).1) fun w hw h => (hχ w hw h).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m)) := small_level_of_torsionFree 𝒢 Q _ hq.gd (fun w _ => isOpen_iwahoriOrPrincipalCongruence w) hw₀
    fun g hg k hk e => h₃ g (principalCongruenceSubgroupGL_le m₃ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) (JJ_eq_principalCongruenceSubgroup_of_mem hl₁ ▸ hg))) k hk e
  have hv0 := first_vec 𝒢 𝒟 hg₀ hx₀ hq (IwahoriOrPrincipalCongruence l n m) hA1 (fun w hw => by
    by_cases h : (l : 𝓞 K) ∈ w.asIdeal
    · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]
      have hle : m₄ w ≤ m := by
        have : m₄ w ≤ Q.sup m₄ := Finset.le_sup hw
        omega
      exact ⟨y₄ w, hy₀ w, fun g hg => hy₄ w g (SymplecticTransfer.principalCongruenceSubgroupGL_anti hle hg)⟩
    · rw [JJ_eq_iwahori_of_not_mem h]
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      obtain ⟨⟨hP, y, h0, hy⟩, -⟩ := hUi P (hU' w hw h P o)
      have e := S1.place_eq_of_over o hP
      subst e
      exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩)
    (fun P hP h => hout P hP (fun h' => h (.inl h')) fun h' => h (.inr ⟨hP, h'⟩))
  have hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m), (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1 := by
    intro u hu''
    obtain ⟨huU, hQu⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 hu''
    have key : ∀ m', m' ≤ m → ∀ w : Pl K, (l : 𝓞 K) ∈ w.asIdeal →
        ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' n m' := fun m' hm' w hw => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hlP := (hov o).1 hw
      obtain ⟨w', hw', P', o', hs⟩ := hq.cov P (.inr ⟨o.1, hlP⟩)
      have hl' : (l : 𝓞 K) ∈ w'.asIdeal := (hov o').2 ((UnitaryFormTowers.same_nat hs l).2 hlP)
      exact ⟨w', fun ha => ha P P' o o' (UnitaryFormTowers.same_symm hs),
        principalCongruenceSubgroupGL_le m' (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' (JJ_eq_principalCongruenceSubgroup_of_mem hl' ▸ hQu w' hw'))⟩
    exact ⟨h₁ u huU (key m₁ (by omega)), h₂ u huU (key m₂ (by omega))⟩
  have hcl : ∀ w ∈ Q, ∀ g ∈ IwahoriOrPrincipalCongruence l n m w, ‖(1 : Ql l) - 1‖ < 1 ∧ ‖ee ι ψ β χ w g - 1‖ < 1 := fun w hw g hg => by
    refine ⟨by simp, ?_⟩
    by_cases h : (l : 𝓞 K) ∈ w.asIdeal
    · rw [levelCharacter_of_mem h]; exact eta_close (hψ w hw h).2 g
    · rw [levelCharacter_of_not_mem h, norm_sub_rev]
      rw [JJ_eq_iwahori_of_not_mem h] at hg
      have := ReductionIsomorphism.norm_blockChar_sub_one_lt_one (hχ w hw h).1 (hχ w hw h).2.1 hg
      rwa [norm_sub_rev] at this
  obtain ⟨x', hg', hv', hiso⟩ := step hB hAt 𝒢 𝒟 𝒟' hn0 hfd h1 hρ hr.conjSelfDual₂.1 hatt hirr hg₀ hx₀ Q (IwahoriOrPrincipalCongruence l n m) _ _
    hA1 hA2 hsm hcl hdeep hv0
  have hm' := 𝒟'.mem x' hg'
  refine ⟨𝒟'.π x', 𝒟'.r x', hm'.conjSelfDual₂, (ap_iff hu hr.odd).2 hm'.wt, 𝒟'.att x' hg', hiso, fun P hPm => ⟨fun h => ?_,
    fun h1 h2 => out_sph hO 𝒢 𝒟' hg' hq hA2 hv' hPm fun h' => h'.elim h1 fun h'' => h2 h''.2⟩⟩
  refine forall_exists_principalSeries_of_over hLo hfd hn0 hm'.conjSelfDual₂ hq (fun w hw P o => ?_) P (h.elim .inl fun h' => .inr ⟨hPm, h'⟩)
  obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟' Q _ _ x' w hg' hA2 hv').2 hw (isCompact_JJ w)
  by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · refine hP' n K (𝒟'.π x') w P (pw w m) (ψ w) (β w) hn0 hm'.conjSelfDual₂.1 o (hψ w hw h).1 ⟨z, h0, fun g hg => ?_⟩
    rw [hz g (JJ_eq_principalCongruenceSubgroup_of_mem h ▸ (near_iff w hm g).1 hg), levelCharacter_of_mem h]
    simp [ellAdicTransportedChar]
  · refine hP n K (𝒟'.π x') w P (fun i y => ι (χ w i y)) hn0 hm'.conjSelfDual₂.1 o
      (fun i => S1.tame_map ι ((hχ w hw h).1 i)) (fun i j hij => ?_) (iso_ne h0 fun g hg => ?_)
    · obtain ⟨y, h1, h2⟩ := (hχ w hw h).2.2 i j hij
      exact ⟨y, h1, fun e => h2 (ι.injective e)⟩
    · rw [hz g (JJ_eq_iwahori_of_not_mem h ▸ hg), levelCharacter_of_not_mem h, S1.map_blockCharacter₂]

theorem cong10_of (hU : AutomorphyLifting.UnitaryFormsExistOddRank) (hB : AutomorphyLifting.T.CongB0) (hO : AutomorphyLifting.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hAt : PolarisedDeformation.K.At) (hP : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (_hP' : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (_hT : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree)
    (_hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.CongruenceWeightZero := by
  intro n
  refine ⟨n + 1, ?_⟩
  intro l _ K _ ι π r U hr hwt hBf hL hatt hirr hUd hUi hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨𝒢, h1, hρ, hE⟩ := hU l n K ι hr.odd hr.one hBf
  obtain ⟨𝒟⟩ := hE 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, hwt, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hUd) (by simp) (by simp) (by simp)
  have hdiv : ∀ w ∈ Q, l ∣ Ideal.absNorm w.asIdeal - 1 := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    have hPU := hq.mem w hw P o
    have h1 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2
    have h2 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
    rw [h2] at h1
    exact (Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))).1 h1.symm
  have hchi : ∀ w : Pl K, ∃ χ : Fin n → Fv w → Ql l, w ∈ Q → (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := fun w => by
    by_cases hw : w ∈ Q
    · obtain ⟨χ, h⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w n 1 (by have := hL.1; rw [pow_one]; omega)
        (by rw [pow_one]; exact hdiv w hw)
      exact ⟨χ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose χ hχ using hchi
  let J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => IwahoriSubgroup₃ w n
  let η' : ∀ w : Pl K, Gv w n → Ql l := fun w => chB w (fun i : Fin n => i.val) (χ w)
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) := adm_one hq.gd hq.apart
    (fun _ _ => UnitaryFormTowers.parahoric_le_integral _) (fun _ _ => ⟨1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩)
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η' := admissible_iwahori_tameChar hq.gd hq.apart χ fun w hw => (hχ w hw).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
    small_lev 𝒢 (by have := hL.1; omega) hL.2 Q J hq.gd fun _ _ => par_open _
  have hv0 := first_vec 𝒢 𝒟 hg₀ hx₀ hq J hA1 (fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨⟨hP, y, h0, hy⟩, -⟩ := hUi P (hq.mem w hw P o)
    have e := S1.place_eq_of_over o hP
    subst e
    exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩) hout
  have hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖(1 : Ql l) - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1 := fun w hw g hg => by
    refine ⟨by simp, ?_⟩
    exact ReductionIsomorphism.norm_blockChar_sub_one_lt_one (hχ w hw).1 (hχ w hw).2.1 hg
  have hξ : ∀ u : 𝒢.Γ, ∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1 := fun u i j => by
    simp [(𝒟.zero rfl).2]
  obtain ⟨x', hg', hv', hiso⟩ := step hB hAt 𝒢 𝒟 𝒟 hn0 hfd h1 hρ hr.conjSelfDual₂.1 hatt hirr hg₀ hx₀ Q J _ _
    hA1 hA2 hsm hcl (fun u _ => ⟨hξ u, hξ u⟩) hv0
  have hm := 𝒟.mem x' hg'
  refine ⟨𝒟.π x', 𝒟.r x', ⟨hm.conjSelfDual₂, hm.wt⟩, 𝒟.att x' hg', hiso, ?_,
    fun P hPm h => out_sph hO 𝒢 𝒟 hg' hq hA2 hv' hPm h⟩
  refine forall_exists_principalSeries_of_over hLo hfd hn0 hm.conjSelfDual₂ hq fun w hw P o => ?_
  obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟 Q J η' x' w hg' hA2 hv').2 hw (par_compact _)
  refine hP n K (𝒟.π x') w P (fun i y => ι (χ w i y)) hn0 hm.conjSelfDual₂.1 o
    (fun i => S1.tame_map ι ((hχ w hw).1 i)) (fun i j hij => ?_) (iso_ne h0 fun g hg => ?_)
  · obtain ⟨y, h1, h2⟩ := (hχ w hw).2.2 i j hij
    exact ⟨y, h1, fun e => h2 (ι.injective e)⟩
  · rw [hz g hg, S1.map_blockCharacter₂]
end
end AutomorphyLifting
