import Gln.Functoriality.AdmissibleClasses.ExactLayer.TensorProducts
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open NumberField Filter
open scoped Classical Pointwise
open AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers SolubleTowers.N SolubleTowers.InductionMatching SolubleTowers.MixedArtinSystems
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
omit [AdmissibleFieldClass] [ExactLiftClassFrame] in
theorem vaL (H : _root_.AdmissibleField.Prerequisites₂) {K L : Fld} [NumberField K] [NumberField L] (go : GalOver K L)
    (ai : ∀ (E : Fld) [NumberField E], K ≤ E → E ≤ L → AIx K E) {n : ℕ} (ρ : Gal K →* Mat n ℂ)
    (t : ∀ g : Gal K, (g : G) ∈ Gal L → ρ g = 1) : IsVirtuallyAutomorphic K (WeilDeligneTheory.ch ρ) := by
  have hA := H.mA
  have hB := H.mB
  have va := H.vg
  have hR := H.art
  have mi := H.monI
  have eg := _root_.SolubleTowers.eig
  have le := go.1
  have fd : FiniteDimensional ℚ L := inferInstance
  have nN : (RelativeGaloisSubgroup K L).Normal := ⟨fun h hh g => go.2 g g.2 h hh⟩
  obtain ⟨I, _, m, E, fdE, leE, χ, ψ, q0, q1, q2, q3, -⟩ := CMBaseChange.exists_brauer_decomposition_trivial_count ρ go t
  have fq : ∀ i, Finite (Gal K ⧸ RelativeGaloisSubgroup K (E i)) := fun i => by
    have := fdE i
    have := finiteIndex_gal_of_finiteDimensional (E i)
    have : (RelativeGaloisSubgroup K (E i)).FiniteIndex := inferInstance
    exact Subgroup.finite_quotient_of_finiteIndex
  refine (va K).2.1 I m
    (fun i => induceCharacter (Gal K) (Gal (E i)) (restrictConjCharacter (Gal (E i)) 1 (subgroupExtendByZero₃ fun g => (χ i g : ℂ)))) (WeilDeligneTheory.ch ρ) (fun i => ?_) (fun g hg => ?_)
  · have nE : NumberField (E i) := { to_finiteDimensional := fdE i }
    have flχ : _root_.SolubleTowers.HasFiniteLevel₅ (χ i) := ⟨L, fd, q1 i⟩
    obtain ⟨η, art, -⟩ := (hR (E i)).1 (χ i) flχ
    obtain ⟨-, mt, -⟩ := (hA (E i) 0 0 0 0 (mt0 _)).2.2.2.2.2.2.2.2.1 (χ i) η flχ art
    obtain ⟨A, x⟩ := ai (E i) (leE i) (q0 i) _ mt.1
    have uA := x.1
    have wA := (H.xw K (E i) (leE i) A _).1 mt.1 x
    have mI := ((hB K (E i) (leE i) A _ _).2 (SolubleArtinAutomorphy.charFn_chr (χ i) flχ) mt uA).1 wA
    have := fq i
    have lN : RelativeGaloisSubgroup K L ≤ RelativeGaloisSubgroup K (E i) := fun g hg => Gal_anti (q0 i) hg
    have tψ : ∀ x (h : x ∈ RelativeGaloisSubgroup K L), ψ i ⟨x, lN h⟩ = 1 := fun x h => by
      rw [q2 i x (lN h)]
      exact q1 i ⟨x, lN h⟩ h
    obtain ⟨c, ck, cc⟩ := BrauerQuotientLemmas.exists_cocycle_character_eq_indChar (RelativeGaloisSubgroup K (E i)) eg (ψ i) (RelativeGaloisSubgroup K L) lN tψ
    have cm : Chf K (subgroupExtendByZero₃ c.ch) := (mi K K L L (Gal K ⧸ RelativeGaloisSubgroup K (E i)) c ((1 : Gal K) : Gal K ⧸ RelativeGaloisSubgroup K (E i)) le_rfl le go inferInstance ck
      fun a ha x => (ck a ha x).1).1
    obtain ⟨m', ρ', fl', hρ⟩ := cm
    refine (va K).2.2.1 A _ ⟨m', ρ', fl', fun g => ?_⟩ mI
    rw [← hρ, ind_res_eq_indChar (χ i) (ψ i) (q2 i) g, SolubleArtinAutomorphy.e0, cc]
  · have := fq
    have e1 := q3 ⟨g, hg⟩
    show WeilDeligneTheory.ch ρ g = _
    rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, hg⟩).trace from SolubleArtinAutomorphy.e0 _ ⟨g, hg⟩, ← e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := fq i
    rw [show induceCharacter (Gal K) (Gal (E i)) (restrictConjCharacter (Gal (E i)) 1 (subgroupExtendByZero₃ fun g => (χ i g : ℂ))) g = _ from ind_res_eq_indChar (χ i) (ψ i) (q2 i) ⟨g, hg⟩]
omit [AdmissibleFieldClass] [ExactLiftClassFrame] in
theorem mtL (H : _root_.AdmissibleField.Prerequisites₂) {K L : Fld} [NumberField K] [NumberField L] (go : GalOver K L)
    (ai : ∀ (E : Fld) [NumberField E], K ≤ E → E ≤ L → AIx K E) {n : ℕ} (ρ : Gal K →* Mat n ℂ)
    (t : ∀ g : Gal K, (g : G) ∈ Gal L → ρ g = 1) : ∃ A : Isob K, MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) := by
  have fl : _root_.SolubleTowers.HasFiniteLevel₅ ρ := ⟨L, inferInstance, t⟩
  obtain ⟨J, _, dd, r, hr, ech⟩ := (H.vg K).2.2.2 n _ fl
  have P : ∀ j, ∃ π : CF K, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch (r j)) := fun j =>
    have t' : ∀ g : Gal K, (g : G) ∈ Gal L → r j g = 1 := fun g hg => (hr j).2 g (t g hg)
    H.v1 K _ ⟨dd j, r j, ⟨L, inferInstance, t'⟩, (hr j).1, fun g => SolubleArtinAutomorphy.e0 _ g⟩ (vaL H go ai (r j) t')
  choose π hπ using P
  have S : ∀ T : Finset J, ∃ A : Isob K, MatchesAlmostEverywhere₂ A (∑ j ∈ T, WeilDeligneTheory.ch (r j)) := fun T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simpa using mt0 K⟩
    | insert j T hj ih =>
      obtain ⟨A, hA'⟩ := ih
      rw [Finset.sum_insert hj]
      exact ⟨_, (H.mA K {π j} A _ _ (hπ j)).2.2.2.1 hA'⟩
  rw [ech]
  exact S Finset.univ
theorem strongArtin_of_trivial_on_class_member (H : _root_.AdmissibleField.Prerequisites₂) : StrongArtinAdmissibleExtension := by
  intro K M _ _ h aK aM n ρ ir hρ
  obtain ⟨N, _, gN, hM, mem⟩ := exists_galois_solubleSteps_admissible h aK aM
  have tN : ∀ g : Gal K, (g : G) ∈ Gal N → ρ g = 1 := fun g hg => hρ g (Gal_anti hM hg)
  have fl : _root_.SolubleTowers.HasFiniteLevel₅ ρ := ⟨N, inferInstance, tN⟩
  obtain ⟨J, _, m, Ki, χ, hK, hθ⟩ := H.brQ K N gN
  obtain ⟨hc, hs⟩ := hθ (WeilDeligneTheory.ch ρ) (SolubleArtinAutomorphy.Chf_ch_of_FL ρ fl)
  refine H.v1 K (WeilDeligneTheory.ch ρ) ⟨n, ρ, fl, ir, fun g => SolubleArtinAutomorphy.e0 _ g⟩ ((H.vg K).2.1 J m _ (WeilDeligneTheory.ch ρ) (fun i => ?_) hs)
  obtain ⟨ai, b, c, d⟩ := hK i
  have fin : ∀ E : Fld, E ≤ N → NumberField E := fun E l =>
    have : FiniteDimensional ℚ E :=
      FiniteDimensional.of_injective (IntermediateField.inclusion l).toLinearMap (IntermediateField.inclusion_injective l)
    { to_charZero := inferInstance, to_finiteDimensional := this }
  have nK := fin _ b
  have aKi := mem _ ai c
  have flρ : _root_.SolubleTowers.HasFiniteLevel₅ (ρ.comp (inc ai)) := ⟨N, inferInstance, fun g hg => tN _ hg⟩
  have flχ : _root_.SolubleTowers.HasFiniteLevel₅ (χ i) := ⟨N, inferInstance, d⟩
  have flτ := SolubleArtinAutomorphy.hasFiniteLevel_twist_character flρ flχ
  obtain ⟨A, mA⟩ := mtL H (WeilDeligneTheory.SolStep.galOver c) (fun E _ l₁ l₂ => (exact_induction_and_baseChange_of_admissible l₁ aKi (mem E (ai.trans l₁) (TotallyRealAndCMFunctoriality.solStep_mid l₁ l₂ c))).1)
    (SolubleArtinAutomorphy.twR (ρ.comp (inc ai)) (χ i)) fun x hx => by
      show (((χ i x : ℂˣ) : ℂ)) • ρ (inc ai x) = 1
      rw [tN _ hx, d x hx]
      simp
  obtain ⟨X, x⟩ := (exact_induction_and_baseChange_of_admissible ai aK aKi).1 A mA.1
  have mI := ((H.mB K (Ki i) ai X A _).2 (SolubleArtinAutomorphy.Chf_ch_of_FL _ flτ) mA x.1).1 ((H.xw K (Ki i) ai X A).1 mA.1 x)
  have eq : restrictConjCharacter (Gal (Ki i)) 1 (WeilDeligneTheory.ch (SolubleArtinAutomorphy.twR (ρ.comp (inc ai)) (χ i))) =
      restrictConjCharacter (Gal (Ki i)) 1 (WeilDeligneTheory.ch ρ * subgroupExtendByZero₃ fun g => (χ i g : ℂ)) := by
    show subgroupExtendByZero₃ _ = subgroupExtendByZero₃ _
    congr 1
    funext g
    simp only [inv_one, one_mul, mul_one]
    rw [Pi.mul_apply, SolubleArtinAutomorphy.e0, show WeilDeligneTheory.ch ρ (g : G) = _ from SolubleArtinAutomorphy.e0 _ (⟨g, Gal_anti ai g.2⟩ : Gal K),
      show WeilDeligneTheory.ch (SolubleArtinAutomorphy.twR (ρ.comp (inc ai)) (χ i)) (g : G) = _ from SolubleArtinAutomorphy.e0 _ g]
    show (((χ i g : ℂˣ) : ℂ) • ρ (inc ai g)).trace = _
    rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  rw [eq] at mI
  exact (H.vg K).2.2.1 X _ (hc i).2 mI
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField Filter
open scoped Classical Pointwise
open AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AdmissibleField.In (isobaricFamily ArtFin IsArtinInfiniteComponent)
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem exArt (H : _root_.AdmissibleField.Prerequisites₂) (X : ExactLifts₂.In.DifferenceRealizationAdmissible) : ExactLifts₂.In.ArtinMatchingEverywhere := by
  intro k _ a N ρ S fl mt v
  have cρ : Continuous ρ := SolubleTowers.UnramifiedConstituents.continuous_of_hasFiniteLevel fl
  obtain ⟨F, F', e⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.exists_inducedCharSum_sub_eq_artin LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.mLoc LocalLanglandsCorrespondence.galA) cρ
  obtain ⟨uS, B, hB⟩ := mt
  have R' : LocalLanglandsCorrespondence.Real S fun P => LocalLanglandsCorrespondence.RR F P - LocalLanglandsCorrespondence.RR F' P := ⟨uS, B, fun P hP o g hg => by
    show (LocalLanglandsCorrespondence.RR F P - LocalLanglandsCorrespondence.RR F' P) g = _
    rw [e P hP, WeilDeligneTheory.restrictConjCharacter_of_mem hg]
    simp only [inv_one, one_mul, mul_one]
    exact hB P hP o g hg⟩
  have key := X k a S F F' R' (ptV k v).P (ptV k v).max
  have key' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) S + LocalLanglandsCorrespondence.RR F' (ptV k v).P = LocalLanglandsCorrespondence.RR F (ptV k v).P := by
    simpa only [SolubleTowers.N.wS, dif_pos (ptV k v).max] using key
  have w : LocalLanglandsCorrespondence.wI (ptV k v) S = restrictConjCharacter (ptV k v).W 1 (WeilDeligneTheory.ch ρ) := by
    have a' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) S = LocalLanglandsCorrespondence.wI (ptV k v) S :=
      LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.isobaricChar_congr_place S (ptV k v).P (ptV k v).max _ v (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).ov (ptV k v).ov (LocalLanglandsCorrespondence.pg.place_point_of_placePoint v)
    rw [← a', eq_sub_of_add_eq key']
    exact e (ptV k v).P (ptV k v).max
  have Wl : WW k (ptV k v).P ≤ Gal k := fun g hg => ((weil.le (ptV k v)).2 hg).2
  obtain ⟨L, fd, -, -, t⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.open_L cρ
  let σ : WW k (ptV k v).P →* Mat N ℂ := ρ.comp (Subgroup.inclusion Wl)
  have sm : Smooth σ := ⟨L, fd, fun g _ hg => t _ hg⟩
  have bd : Bdd σ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.bdd_of t Wl
  let Vv : WeilDeligneRep₂ k (ptV k v).P ℂ N := ⟨σ, 0, sm, IsNilpotent.zero, fun w => by simp⟩
  refine ⟨Vv, rfl, fun w g e => ?_, ?_⟩
  · show ρ _ = ρ g
    exact congrArg ρ (Subtype.ext e.symm)
  have s1 : SymmetricPowerDeduction.Loc.Small (LocalLanglandsCorrespondence.parI (ptV k v) S) := fun a m => by
    obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 m
    exact ((H.smf H.Z).2 k π v (uS π hπ)).1 a ha
  have s2 : SymmetricPowerDeduction.Loc.Small (l := locOf (ptV k v)) Vv.par := fun a m => by
    rw [LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.charParam_snd_eq_zero_of_bounded (x := ptV k v) ⟨σ, sm, fun _ => bd, rfl⟩ a (WeilDeligneTheory.P.par_N0 (x := ptV k v) Vv rfl ▸ m)]
    norm_num
  refine (H.smf H.Z).1 (ptV k v) _ _ s1 s2 (((H.recS H.Z _).2 _ _).1.1 ?_)
  rw [WeilDeligneTheory.P.character_par (x := ptV k v) Vv]
  refine w.trans (funext fun g => ?_)
  by_cases hg : g ∈ (ptV k v).W
  · rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg]
    simp only [inv_one, one_mul, mul_one]
    rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, Wl hg⟩).trace from WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (Wl hg)]
    exact (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ (fun w : WW k (ptV k v).P => (σ w).trace) hg).symm
  · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg]
    exact (WeilDeligneTheory.subgroupExtendByZero_of_not_mem (fun w : WW k (ptV k v).P => (σ w).trace) hg).symm
theorem artinCuspidalClause_holds (H : _root_.AdmissibleField.Prerequisites₂) (R : StrongArtinAdmissibleExtension) (E : ExactLifts₂.In.ArtinMatchingEverywhere) (I : AdmissibleField.In.InfAll) : ExactLifts₂.In.ArtinCuspidalClause := by
  intro K M _ _ h aK aM N ρ ir t
  obtain ⟨π, m⟩ := R K M h aK aM N ρ ir t
  have fl : SolubleTowers.HasFiniteLevel₅ ρ := ⟨M, inferInstance, t⟩
  have rk : π.rk = N := by
    have e := (H.mA K {π} 0 _ 0 m).2.1
    have c : WeilDeligneTheory.ch ρ 1 = (N : ℂ) := by
      rw [show WeilDeligneTheory.ch ρ 1 = (ρ 1).trace from WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (one_mem _)]
      simp
    rw [c] at e
    have : AutomorphicTensorProduct.rank ({π} : AutomorphicTensorProduct.Isob K) = π.rk := by simp [AutomorphicTensorProduct.rank]
    rw [this] at e
    exact_mod_cast e
  let σ : UC K := ⟨π.1, π.2, m.1 π (Multiset.mem_singleton_self π)⟩
  have eσ : TotallyRealFunctoriality.ofUnitaryCusp σ = π := rfl
  have f := SingleCuspFormFamily.fam_one σ
  rw [eσ] at f
  refine ⟨σ, rk, ?_, ?_⟩
  · rw [← f]
    exact E K aK N ρ {π} fl m
  · rw [← f]
    exact I.2.2.2 K N ρ {π} fl m
end AdmissibleClasses.P.ExactLifts₂
end
