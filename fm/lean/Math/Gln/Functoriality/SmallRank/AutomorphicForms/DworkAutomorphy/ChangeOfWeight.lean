import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.AutomorphicTheorems
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace DworkFamily.T
noncomputable section
open TameTaylorWilesSystems TameTaylorWilesSystems.A2

theorem changeOfWeightIwahori_of_hypotheses (hU : TameTaylorWilesSystems.T.DefiniteUnitaryDatumExists) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (hB : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceBetweenCoefficientSystems) (hS : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.SphOut)
    (hI : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.LocalIsotypicVectorOfOccurrence) (hPs : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (hT : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree) : DworkFamily.T.W2' := by
  intro l n u u' _ K _ ι π D hr hap hu' hD hne hsc hl hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨T, hTD, hTc, hTm, 𝒢, hG⟩ := exists_G hU hFl ι hr hD hne hsc
  have hu := pos_u hr hap
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP h => (hl P hP h).1
  obtain ⟨𝒟⟩ := hG (wtU K n u) (wtOk_wtU_of_pos_of_odd hu hr.odd) (.inr hspl)
  obtain ⟨𝒟'⟩ := hG (wtU K n u') (wtOk_wtU_of_pos_of_odd hu' hr.odd) (.inr hspl)
  obtain ⟨x₀, hx₀⟩ := 𝒟.desc π (hasPrescribedLocalTypes_self T hr hap)
  let W : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∈ P}
  have hW : IsStableSplitPrimeSet K W := ⟨fun P h => h.1, fun P h => hspl P h.1 h.2,
    ⟨{l}, fun P h hO => hO l (by simp) Fact.out h.2⟩,
    fun P h g hg => ⟨WeilDeligneTheory.max_smul g h.1, (UnitaryFormTowers.same_nat ⟨g, hg, rfl⟩ l).1 h.2⟩⟩
  have hdj : Disjoint D W := Set.disjoint_left.2 fun P h h' => hD.ne P h h'.2
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives hfd hFl (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hD) hW hdj hTD hTc
  obtain ⟨P₀, hP₀, hl₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w₀, hw₀, -⟩ := hq.cov P₀ ⟨hP₀, hl₀⟩
  obtain ⟨m₁, h₁⟩ := 𝒟.deep
  obtain ⟨m₂, h₂⟩ := 𝒟'.deep
  obtain ⟨m₃, h₃⟩ := hT K w₀ n
  obtain ⟨m, hmdef⟩ : ∃ m, m = m₁ + m₂ + m₃ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  let J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w n) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m
  have hlw : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    rw [← o.2]
    exact (nat_mem_under K P l).2 (hq.mem w hw P o).2
  have hnw : ∀ w ∈ Q, n ≤ Ideal.absNorm w.asIdeal := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    rw [← S1.residueCard_eq_absNorm₁₀ o]
    have h := hq.mem w hw P o
    exact (hl P h.1 h.2).2.1
  obtain ⟨ψ, β, hψ⟩ := w1_all (l := l) (n := n) Q hm hlw hnw
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J (fun _ _ => (1 : Ql l)) := adm_one hq.gd hq.apart
    (fun _ _ => UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx m) (fun _ _ => ⟨m, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL m⟩)
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J (ellAdicTransportedChar ι ψ β) := adm_w1 hq.gd hq.apart hm fun w hw => (hψ w hw).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) := small_level_of_torsionFree 𝒢 Q J hq.gd (fun _ _ => SymplecticTransfer.principalCongruenceSubgroupGL_open m) hw₀
    fun g hg k hk e => h₃ g (principalCongruenceSubgroupGL_le m₃ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) hg)) k hk e
  have hv0 := first_vec 𝒢 𝒟 hx₀ hq J hA1 (fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    have hPW := hq.mem w hw P o
    obtain ⟨-, -, hP, y, h0, hy⟩ := hl P o.1 hPW.2
    have e := S1.place_eq_of_over o hP
    subst e
    exact ⟨y, h0, fun g hg => hy g (SimpleTraceFormula.Iw.c_le (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) hg))⟩)
    (fun P hP h1 h2 => hout P hP h1 fun h => h2 ⟨hP, h⟩)
  have hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1 := by
    intro u hu''
    obtain ⟨huU, hQu⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 hu''
    have key : ∀ m', m' ≤ m → ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
        ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' n m' := fun m' hm' w hw => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hPW : P ∈ W := ⟨o.1, (nat_mem_under K P l).1 (o.2 ▸ hw)⟩
      obtain ⟨w', hw', P', o', hs⟩ := hq.cov P hPW
      exact ⟨w', fun ha => ha P P' o o' (UnitaryFormTowers.same_symm hs),
        principalCongruenceSubgroupGL_le m' (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' (hQu w' hw'))⟩
    exact ⟨h₁ u huU (key m₁ (by omega)), h₂ u huU (key m₂ (by omega))⟩
  obtain ⟨x', hv', hcg⟩ := hB l n K T ι π 𝒢 _ _ 𝒟 𝒟' Q J (fun _ _ => 1) (ellAdicTransportedChar ι ψ β) hr.odd hfd hTm
    hA1 hA2 hsm (fun w hw g _ => ⟨by simp, norm_le_of_close (eta_close (hψ w hw).2 g), by simp,
      eta_close (hψ w hw).2 g⟩) hdeep x₀ hv0
  have hm' := 𝒟'.mem x'
  rw [hx₀] at hcg
  refine ⟨𝒟'.π x', hm'.conjSelfDual₂, (ap_iff hu' hr.odd).2 hm'.wt, hcg, fun P hP => hm'.ut P (hD.max P hP) (hTc P hP),
    fun P hP hPD => ⟨fun hlP => out_sph hS 𝒢 𝒟' hq hA2 hv' hP hPD (fun h => hlP h.2), fun hlP =>
      forall_exists_principalSeries_of_over hLo hfd hn0 hm'.conjSelfDual₂ hq (fun w hw P o => ?_) P ⟨hP, hlP⟩⟩⟩
  obtain ⟨z, h0, hz⟩ := hI l n K T ι π 𝒢 _ 𝒟' Q J _ x' w hA2 hv' hw (SymplecticTransfer.principalCongruenceSubgroupGL_compact m)
  refine hPs n K (𝒟'.π x') w P (pw w m) (ψ w) (β w) hn0 hm'.conjSelfDual₂.1 o (hψ w hw).1 ⟨z, h0, fun g hg => ?_⟩
  rw [hz g ((near_iff w hm g).1 hg)]
  simp [ellAdicTransportedChar]

theorem w2' (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hJ : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (lo : PolarisedDeformation.K.Lo) (G : BaseChangeAndInduction.Glob) (fl : PolarisedDeformation.K.Fl)
    (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) : DworkFamily.T.W2' :=
  changeOfWeightIwahori_of_hypotheses (TameTaylorWilesSystems.T.unitaryDatumExists_of_local_transfer hU hD hJ lo) fl lo TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congB TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.sphOut TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.isoQ (TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob S G) TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds
end
end DworkFamily.T
