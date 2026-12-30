import Gln.Functoriality.Statements.Statements.AdmissibleFields.ExactLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorProduct
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Basic
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace WeakLiftExact
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
section
variable {K : Fld} [NumberField K]
theorem fam_eq {φ ψ : Fam K} (a : ∀ v, φ.fin v = ψ.fin v) (b : ∀ w, φ.re w = ψ.re w) (c : ∀ w, φ.co w = ψ.co w) : φ = ψ := by
  cases φ
  cases ψ
  simp only [Fam.mk.injEq]
  exact ⟨funext a, funext b, funext c⟩
theorem fam_one (σ : UC K) : isobaricFamily {ofUnitaryCusp σ} = cuspidalLocalParameters σ :=
  fam_eq (fun v => TotallyRealFunctoriality.localParameter_singleton_unitaryCusp v σ) (fun w => TotallyRealFunctoriality.realParameterOfSum_singleton_unitaryCusp σ w) fun w => Multiset.singleton_bind _ _
theorem exists_isobaric_rec_eq_family (H : Prerequisites₂) (U : AutomorphicTensorProduct.Isob K) : ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.rank S = rank U ∧ (AutomorphicTensorProduct.Unit U → TotallyRealAndCMFunctoriality.Unitary S) ∧ isobaricLocalParameters S = isobaricFamily U := by
  obtain ⟨S, r, u, f, e, c⟩ := H.dict H.Z K U
  exact ⟨S, r, u, fam_eq f e c⟩
theorem complexTensor_comm (φ ψ : Multiset (ℤ × ℂ)) : tenC φ ψ = tenC ψ φ := by
  unfold tenC
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => add_comm _ _
theorem temperedAE_singleton_of_mem₂ {X : AutomorphicTensorProduct.Isob K} (t : CMBaseChange.IsTemperedAlmostEverywhere₃ X) {π : CF K} (m : π ∈ X) : CMBaseChange.IsTemperedAlmostEverywhere₃ {π} :=
  t.mono fun v h => ⟨fun ρ r => h.1 ρ (by rwa [Multiset.mem_singleton.1 r]), fun α a => h.2 α (by
    obtain ⟨ρ, r, q⟩ := Multiset.mem_bind.1 a
    exact Multiset.mem_bind.2 ⟨ρ, by rwa [Multiset.mem_singleton.1 r], q⟩)⟩
theorem support_tensor (H : Prerequisites₂) {X Z B : AutomorphicTensorProduct.Isob K} (e : SolubleTowers.N.wS B = SolubleTowers.N.wS X * SolubleTowers.N.wS Z) (v : AutomorphicTensorProduct.Pl K) :
    sup (LocalLanglandsCorrespondence.parI (ptV K v) B) = sup (tenP (LocalLanglandsCorrespondence.parI (ptV K v) X) (LocalLanglandsCorrespondence.parI (ptV K v) Z)) := by
  have p : ∀ A : AutomorphicTensorProduct.Isob K, SolubleTowers.N.wS A (ptV K v).P = LocalLanglandsCorrespondence.wI (ptV K v) A := fun A =>
    (SolubleTowers.SystemsOfFormsBasic.weilSystem_of_isMaximal A (ptV K v).max).trans (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K v) A)
  have h : LocalLanglandsCorrespondence.wI (ptV K v) B = LocalLanglandsCorrespondence.wI (ptV K v) X * LocalLanglandsCorrespondence.wI (ptV K v) Z :=
    (p B).symm.trans ((congrFun e _).trans (congrArg₂ (· * ·) (p X) (p Z)))
  have r := (H.recS H.Z (ptV K v)).2 (LocalLanglandsCorrespondence.parI _ X) (LocalLanglandsCorrespondence.parI _ Z)
  have r' := (H.recS H.Z (ptV K v)).2 (LocalLanglandsCorrespondence.parI _ B) (tenP (LocalLanglandsCorrespondence.parI _ X) (LocalLanglandsCorrespondence.parI _ Z))
  exact r'.1.1 (h.trans r.2.1.symm)
theorem small_parameter_of_unitary (H : Prerequisites₂) {A : AutomorphicTensorProduct.Isob K} (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl K) : SymmetricPowerDeduction.Loc.Small (LocalLanglandsCorrespondence.parI (ptV K v) A) := fun a ha => by
  obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 ha
  exact ((H.smf H.Z).2 K ρ v (uA ρ hρ)).1 a m
theorem unitary_and_isTensor_of_temperedAE (H : Prerequisites₂) (I : AdmissibleField.In.TensorExactAtInfinity₂) (a : SolubleTowers.Adm K) {X Z B : AutomorphicTensorProduct.Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (w : IsWeakTensorProduct₂ X Z B)
    (e : SolubleTowers.N.wS B = SolubleTowers.N.wS X * SolubleTowers.N.wS Z) (t : CMBaseChange.IsTemperedAlmostEverywhere₃ X) : AutomorphicTensorProduct.Unit B ∧ IsTensorFamily₂ (isobaricFamily X) (isobaricFamily Z) (isobaricFamily B) := by
  have uB := H.uni K X Z B uX uZ t w
  have T : ∀ π (m : π ∈ X), TotallyRealAndCMFunctoriality.Tempered (⟨π.1, π.2, uX π m⟩ : UC K) := fun π m => H.t4A K a _ (temperedAE_singleton_of_mem₂ t m)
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
theorem isTen_comm {φ ψ χ : Fam K} (h : IsTensorFamily₂ φ ψ χ) : IsTensorFamily₂ ψ φ χ :=
  ⟨fun v => (h.1 v).trans (TotallyRealFunctoriality.tensorParameter_comm _ _ _), fun w => (h.2.1 w).trans (laws_real.tensorComm₂ _ _),
    fun w => (h.2.2 w).trans (complexTensor_comm _ _)⟩
end
end WeakLiftExact
open WeakLiftExact
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
theorem exact (H : Prerequisites₂) (I : InfAll) (L : Lifts) (R : ExRes) (D : ExInd) (T : T3A) : Exact := by
  refine ⟨fun K K' _ _ h a a' A A' uA uA' => ⟨fun w => ⟨(D K K' h a a' A A' w).2, I.1 K K' h A' A uA' uA w⟩,
    fun w => ⟨(R K K' h a a' A A' w).2, I.2.1 K K' h (fun χ c => ?_) A A' uA uA' w⟩⟩, fun K _ a X Z B uX uZ w => ?_⟩
  · obtain ⟨M, W, u⟩ := (L K K' h a a').2 (CMBaseChange.heckeCharIsobaric χ)
    exact ⟨M, u (fun π m => by
      rw [Multiset.mem_singleton.1 m]
      exact (Hecke.unitary_iff χ).2 c), W⟩
  · have e := T K a X Z B uX uZ w
    refine ⟨support_tensor H e, fun t => ?_⟩
    rcases t with t | t
    · exact unitary_and_isTensor_of_temperedAE H I.2.2.1 a uX uZ w e t
    · obtain ⟨u, i⟩ := unitary_and_isTensor_of_temperedAE H I.2.2.1 a uZ uX (PolarisedDeformation.hi.weakTensor_comm w) (e.trans (mul_comm _ _)) t
      exact ⟨u, isTen_comm i⟩
theorem automorphicInductionClause_of_lifts (H : Prerequisites₂) (L : Lifts) (E : Exact) : AutomorphicInductionClause := by
  intro K K' _ _ h a a' σ
  obtain ⟨A, w, u⟩ := (L K K' h a a').2 {ofUnitaryCusp σ}
  have uσ : AutomorphicTensorProduct.Unit {ofUnitaryCusp σ} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp σ
  obtain ⟨S, -, us, e⟩ := exists_isobaric_rec_eq_family H A
  have x := ((E.1 K K' h a a' A _ (u uσ) uσ).1 w)
  rw [fam_one, ← e] at x
  exact ⟨S, us (u uσ), x.1, x.2⟩
theorem baseChangeClause_of_lifts (H : Prerequisites₂) (L : Lifts) (E : Exact) : BaseChangeClause := by
  intro K K' _ _ h a a' π
  obtain ⟨A', w, -, u, -⟩ := (L K K' h a a').1 {ofUnitaryCusp π}
  have uπ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  obtain ⟨S, -, us, e⟩ := exists_isobaric_rec_eq_family H A'
  have x := ((E.1 K K' h a a' _ A' uπ (u uπ)).2 w)
  rw [fam_one, ← e] at x
  exact ⟨S, us (u uπ), x.1, x.2⟩
theorem tensorProductClause_of_exact (H : Prerequisites₂) (T : WeakTensorProductsExist) (E : Exact) : TensorProductClause := by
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
end AdmissibleField
