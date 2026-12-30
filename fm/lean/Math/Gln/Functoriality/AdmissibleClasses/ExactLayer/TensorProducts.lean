import Gln.Functoriality.AdmissibleClasses.ExactLayer.Defs
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open NumberField Filter
open scoped Classical Pointwise
open AdmissibleField AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open SolubleTowers.N.DeepCharacterCandidates
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
open AdmissibleField.UnitaryExactLifts
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
section
variable {K K' : Fld} [NumberField K] [NumberField K']
omit [AdmissibleFieldClass] [ExactLiftClassFrame] in
theorem bcU (H : _root_.AdmissibleField.Prerequisites₂) (h : K ≤ K') (m : AIx K K' ∧ BCx K K') (A : Isob K) (u : AutomorphicTensorProduct.Unit A) :
    ∃ B : Isob K', AutomorphicTensorProduct.Unit B ∧ wS B = CharacterSystemRestriction K' (wS A) ∧ WBC h A B ∧ rank B = rank A ∧
      ∀ w, SphI A (und h w) → SphI B w ∧ satI B w = (satI A (und h w)).map (· ^ fd h w) := by
  obtain ⟨B, x⟩ := m.2 A u
  have w := (H.xw K K' h A B).2.1 u x
  exact ⟨B, x.1, x.2, w, BaseChangeAndInduction.rank_eq_of_weakBaseChange H.I.glob w, fun v s => SolubleTowers.MixedArtinSystems.spherical_and_satake_baseChange H.I H.Z h u x.1 x.2 v s⟩
omit [AdmissibleFieldClass] [ExactLiftClassFrame] in
theorem aiU (H : _root_.AdmissibleField.Prerequisites₂) (h : K ≤ K') (m : AIx K K' ∧ BCx K K') (B : Isob K') (u : AutomorphicTensorProduct.Unit B) :
    ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ wS A = IndS K K' (wS B) ∧ IsWeakAutomorphicInduction h B A := by
  obtain ⟨A, x⟩ := m.1 B u
  exact ⟨A, x.1, x.2, (H.xw K K' h A B).1 u x⟩
end
theorem weakTensorProductsExist_holds₂ (H : _root_.AdmissibleField.Prerequisites₂) : ExactLifts₂.In.WeakTensorProductsExist₂ := by
  intro K _ a X Z uX uZ
  obtain ⟨F, _, hF, tp⟩ := ftp a
  obtain ⟨B, t⟩ := tp X Z uX uZ
  have W : IsWeakTensorProduct₂ X Z B := (SolubleTowers.Tc.eventually_goodPlace₂ H.I hF (X + Z)).mono fun w g => (t w trivial g).2
  exact ⟨B, AutomorphicTensorProduct.conjugate_selfTwist_rank_of_hypotheses H.I K X Z B W, W⟩
theorem lifts (H : _root_.AdmissibleField.Prerequisites₂) : ExactLifts₂.In.Lifts := by
  intro K K' _ _ h a a'
  have m := exact_induction_and_baseChange_of_admissible h a a'
  refine ⟨fun A => ?_, fun B => ?_⟩
  · have X := fun ρ : CF K => bcU H h m {U ρ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
    choose Bρ uB xB wB rB sB using X
    have W := TotallyRealFunctoriality.T3.weakBaseChange_sumTwistedBaseChange H.I h (Bρ := Bρ) (A := A) fun ρ _ => wB ρ
    refine ⟨sumTwistedBaseChange Bρ A, W, BaseChangeAndInduction.rank_eq_of_weakBaseChange H.I.glob W, unitary_sumTwistedBaseChange uB, fun w hw => ?_⟩
    have X : ∀ ρ ∈ A, SphI (Bρ ρ) w ∧ satI (Bρ ρ) w = (satI {U ρ} (und h w)).map (· ^ fd h w) := fun ρ m =>
      sB ρ w (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m))
    refine ⟨fun π m => ?_, ?_⟩
    · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := AutomorphicTensorProduct.exists_of_mem_sumTwistedBaseChange m
      exact AutomorphicTensorProduct.Sl.sph_abs _ ((X ρ mρ).1 ξ mξ)
    · rw [sumTwistedBaseChange, AutomorphicTensorProduct.isobaricSatake_bind, satI, Multiset.map_bind]
      refine Multiset.bind_congr fun ρ m => ?_
      have := NonUnitaryCyclicLifts.bc1 H.I h (U ρ) (yy ρ) w (X ρ m).1 (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m)) (X ρ m).2
      rwa [absTwist_unitaryPart, AutomorphicTensorProduct.isobaric_satake_singleton] at this
  · have X := fun ξ : CF K' => aiU H h m {U ξ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ)
    choose Aξ uA xA wA using X
    exact ⟨sumTwistedBaseChange Aξ B, isWeakInduction_cqA H h Aξ B fun ξ _ => wA ξ, unitary_sumTwistedBaseChange uA⟩
theorem exRes (H : _root_.AdmissibleField.Prerequisites₂) : ExactLifts₂.In.ExRes := by
  intro K K' _ _ h a a' A A' W
  have m := exact_induction_and_baseChange_of_admissible h a a'
  have X := fun ρ : CF K => bcU H h m {U ρ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
  choose Bρ uB xB wB rB sB using X
  have W₀ := TotallyRealFunctoriality.T3.weakBaseChange_sumTwistedBaseChange H.I h (Bρ := Bρ) (A := A) fun ρ _ => wB ρ
  obtain rfl : A' = sumTwistedBaseChange Bρ A := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I K' _ _ (by
    filter_upwards [W, W₀] with w p q
    rw [p, q])
  exact ⟨UnitaryNormalization.wS_cqA_eq_ResS H.ws h Bρ A fun ρ _ => xB ρ, fun v w o =>
    parameter_sumTwistedBaseChange_eq_restrict H.Z h fun ρ _ => res_one H h (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ) (uB ρ) (xB ρ) o⟩
theorem exInd (H : _root_.AdmissibleField.Prerequisites₂) : ExactLifts₂.In.ExInd := by
  intro K K' _ _ h a a' A B W
  have m := exact_induction_and_baseChange_of_admissible h a a'
  have X := fun ξ : CF K' => aiU H h m {U ξ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ)
  choose Aξ uA xA wA using X
  obtain rfl : A = sumTwistedBaseChange Aξ B := isWeakInduction_unique₄ H W (isWeakInduction_cqA H h Aξ B fun ξ _ => wA ξ)
  exact ⟨wS_cqA_eq_induction H h Aξ B fun ξ _ => xA ξ, fun v =>
    parameter_sumTwistedBaseChange_eq_induce H.Z h fun ξ _ => ind_one H h ξ (uA ξ) (xA ξ) v⟩
theorem weakTensorProducts_of_admissible (H : _root_.AdmissibleField.Prerequisites₂) {K : Fld} [NumberField K] (a : SO.Adm K) : SolubleTowers.TPw K := fun X Z uX uZ t => by
  obtain ⟨B, -, w⟩ := weakTensorProductsExist_holds₂ H K a X Z uX uZ
  exact ⟨B, H.uni K X Z B uX uZ t w, w⟩
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField
open AdmissibleField
open CharactersWithLocalConditions SolubleTowers SolubleTowers.N
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem localFamiliesSpanInClass_holds : In.LocalFamiliesSpanInClass := fun _ _ a => span_family_of_admissible a
theorem xVA (H : _root_.AdmissibleField.Prerequisites₂) : In.DifferenceRealizationAdmissible := fun _ _ a A R R' h P hP =>
  TensorSphericalPlaces.xV1 H.I H.Z H.recSp A R R' h P hP (span_family_of_admissible a P hP)
theorem t3A (H : _root_.AdmissibleField.Prerequisites₂) : In.T3A := by
  intro K _ a X Y B uX uY W
  have t : _root_.SolubleTowers.TPw K := weakTensorProducts_of_admissible H a
  refine funext fun P => ?_
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal B hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal X hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal Y hP]
    exact TensorSphericalPlaces.tenSp H.I H.Z H.recSp (span_family_of_admissible a) t hP uY W
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal B hP, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField AdmissibleField.WeakLiftExact AdmissibleField.TensorCuspidalSupport
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
section
variable {K : Fld} [NumberField K]
theorem isTensor_of_temperedAlmostEverywhere_left (H : _root_.AdmissibleField.Prerequisites₂) (I : AdmissibleField.In.TensorExactAtInfinity₂) (a : SO.Adm K) {X Z B : AutomorphicTensorProduct.Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (w : IsWeakTensorProduct₂ X Z B)
    (e : SolubleTowers.N.wS B = SolubleTowers.N.wS X * SolubleTowers.N.wS Z) (t : CMBaseChange.IsTemperedAlmostEverywhere₃ X) : AutomorphicTensorProduct.Unit B ∧ IsTensorFamily₂ (isobaricFamily X) (isobaricFamily Z) (isobaricFamily B) := by
  have uB := H.uni K X Z B uX uZ t w
  have T : ∀ π (m : π ∈ X), TotallyRealAndCMFunctoriality.Tempered (⟨π.1, π.2, uX π m⟩ : UC K) := fun π m => ft4 K a _ (temperedAE_singleton_of_mem₂ t m)
  obtain ⟨i1, i2⟩ := I K X Z B uX uZ uB w
  refine ⟨uB, fun v => ?_, fun u => i1 u fun b hb => ?_, fun u => i2 u fun b hb => ?_⟩
  · refine (H.smf H.Z).1 _ _ _ (small_parameter_of_unitary H uB v) (fun c hc => ?_) (support_tensor H e v)
    obtain ⟨a', ha', b, hb, -, e⟩ := mem_tensorParameter.1 hc
    obtain ⟨π, m, q⟩ := Multiset.mem_bind.1 ha'
    rw [e, (T π m).1 v a' q, zero_add]
    exact small_parameter_of_unitary H uZ v b hb
  · obtain ⟨π, m, q⟩ := Multiset.mem_bind.1 hb
    exact (T π m).2.1 u b q
  · obtain ⟨π, m, q⟩ := Multiset.mem_bind.1 hb
    exact (T π m).2.2 u b q
end
theorem exact (H : _root_.AdmissibleField.Prerequisites₂) (I : InfAll) (L : Lifts) (R : ExRes) (D : ExInd) (T : T3A) : Exact := by
  refine ⟨fun K K' _ _ h a a' A A' uA uA' => ⟨fun w => ⟨(D K K' h a a' A A' w).2, I.1 K K' h A' A uA' uA w⟩,
    fun w => ⟨(R K K' h a a' A A' w).2, I.2.1 K K' h (fun χ c => ?_) A A' uA uA' w⟩⟩, fun K _ a X Z B uX uZ w => ?_⟩
  · obtain ⟨M, W, u⟩ := (L K K' h a a').2 (CMBaseChange.heckeCharIsobaric χ)
    exact ⟨M, u (fun π m => by
      rw [Multiset.mem_singleton.1 m]
      exact (Hecke.unitary_iff χ).2 c), W⟩
  · have e := T K a X Z B uX uZ w
    refine ⟨support_tensor H e, fun t => ?_⟩
    rcases t with t | t
    · exact isTensor_of_temperedAlmostEverywhere_left H I.2.2.1 a uX uZ w e t
    · obtain ⟨u, i⟩ := isTensor_of_temperedAlmostEverywhere_left H I.2.2.1 a uZ uX (PolarisedDeformation.hi.weakTensor_comm w) (e.trans (mul_comm _ _)) t
      exact ⟨u, isTen_comm i⟩
theorem exactInductionClause_holds (H : _root_.AdmissibleField.Prerequisites₂) (L : Lifts) (E : Exact) : ExactInductionClause := by
  intro K K' _ _ h a a' σ
  obtain ⟨A, w, u⟩ := (L K K' h a a').2 {ofUnitaryCusp σ}
  have uσ : AutomorphicTensorProduct.Unit {ofUnitaryCusp σ} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp σ
  obtain ⟨S, -, us, e⟩ := exists_isobaric_rec_eq_family H A
  have x := ((E.1 K K' h a a' A _ (u uσ) uσ).1 w)
  rw [fam_one, ← e] at x
  exact ⟨S, us (u uσ), x.1, x.2⟩
theorem exactBaseChangeClause_holds (H : _root_.AdmissibleField.Prerequisites₂) (L : Lifts) (E : Exact) : ExactBaseChangeClause := by
  intro K K' _ _ h a a' π
  obtain ⟨A', w, -, u, -⟩ := (L K K' h a a').1 {ofUnitaryCusp π}
  have uπ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  obtain ⟨S, -, us, e⟩ := exists_isobaric_rec_eq_family H A'
  have x := ((E.1 K K' h a a' _ A' uπ (u uπ)).2 w)
  rw [fam_one, ← e] at x
  exact ⟨S, us (u uπ), x.1, x.2⟩
theorem tensorSupportClause_holds (H : _root_.AdmissibleField.Prerequisites₂) (T : WeakTensorProductsExist₂) (E : Exact) : TensorSupportClause := by
  intro K _ a π₁ π₂
  obtain ⟨B, rk, w⟩ := T K a {ofUnitaryCusp π₁} {ofUnitaryCusp π₂} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂)
  obtain ⟨S, r, us, e⟩ := exists_isobaric_rec_eq_family H B
  obtain ⟨s, t⟩ := E.2 K a _ _ B (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂) w
  have tp : ∀ π : UC K, TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π → CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} := fun π c =>
    ((PolarisedDeformation.mm2.sph_ae' _).and c).mono fun v h =>
      ((H.smf H.Z).2 K (ofUnitaryCusp π) v π.2.2).2.2.2 (h.1 _ (Multiset.mem_singleton_self _)) |>.1 h.2
  rw [fam_one, fam_one, ← e] at t
  rw [fam_one, fam_one, ← e] at s
  refine ⟨S, ?_, s, fun c => ?_⟩
  · rw [r, rk, TotallyRealFunctoriality.rank_one', TotallyRealFunctoriality.rank_one']
  · obtain ⟨u, i⟩ := t (c.imp (tp π₁) (tp π₂))
    exact ⟨us u, i⟩
theorem tensorExactOfMonodromyZero_holds₂ (H : _root_.AdmissibleField.Prerequisites₂) (T : WeakTensorProductsExist₂) (E : Exact) (D : DominanceOverAdmissible) (J : SupportEqOfDominance) : TensorExactOfMonodromyZero := by
  intro K _ a π₁ π₂
  obtain ⟨B, rk, w⟩ := T K a {ofUnitaryCusp π₁} {ofUnitaryCusp π₂} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂)
  obtain ⟨S, r, us, e⟩ := exists_isobaric_rec_eq_family H B
  obtain ⟨s, t⟩ := E.2 K a _ _ B (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂) w
  have m := fun v => D K a _ _ B v (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂) w
  have tp : ∀ π : UC K, TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π → CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} := fun π c =>
    ((PolarisedDeformation.mm2.sph_ae' _).and c).mono fun v h =>
      ((H.smf H.Z).2 K (ofUnitaryCusp π) v π.2.2).2.2.2 (h.1 _ (Multiset.mem_singleton_self _)) |>.1 h.2
  rw [fam_one, fam_one, ← e] at t
  rw [fam_one, fam_one, ← e] at s
  simp only [fam_one, ← e] at m
  refine ⟨S, ?_, s, fun v h₁ h₂ => ?_, fun c => ?_⟩
  · rw [r, rk, TotallyRealFunctoriality.rank_one', TotallyRealFunctoriality.rank_one']
  · have q : sup ((isobaricLocalParameters S).fin v) = tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v) := by
      rw [s v, cuspidalSupport_tensor, h₁, h₂]
    have n := m v
    rw [← q] at n
    exact (J _ _ n).symm.trans q
  · obtain ⟨u, i⟩ := t (c.imp (tp π₁) (tp π₂))
    exact ⟨us u, i⟩
end AdmissibleClasses.P.ExactLifts₂
end
