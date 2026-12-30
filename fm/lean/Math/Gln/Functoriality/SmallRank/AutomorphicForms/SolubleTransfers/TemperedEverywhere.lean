import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.AlmostEverywhereTempered
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.TemperedBound
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers
namespace TemperedEverywhere₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction hiding Tw
open UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents (Lw InducedWithExponentControl temperedAtInfinityOfSupercuspidal_of_induction primeCyclicTower_induction_over_CM_base temperedDescentAndLifting_of_primeCyclicTower tw_le isTotallyComplex_of_subfield unit_one halfIntegralInfinityType_iff_forall_mem exponentCondition_iff halfIntegralInfinityType_of_baseChange halfIntegralSupportExponents_descent exists_weakBaseChange_isobaric₂ rk_le)
variable {k M K K₁ K₂ : Fld} [NumberField k] [NumberField M] [NumberField K] [NumberField K₁] [NumberField K₂]
theorem main [IsCMField k] (I : In) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx)
    (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (bk : Base k) {s₁ σ₁ η₁ s₂ σ₂ η₂} (C₁ : CycExt K K₁ 2 s₁ σ₁ η₁)
    (C₂ : CycExt K₁ K₂ 2 s₂ σ₂ η₂) (tc₁ : IsTotallyComplex K₁) (t₂ : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw K₂ M) (t : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw k M)
    (π : CF K) (uπ : π.f.Unitary) (tπ : CMBaseChange.IsTemperedAlmostEverywhere₃ {π}) : HalfIntegralInfinityType {π} ∧ ∀ w, SplitIn C₁.le w → HalfIntegralSupportExponents {π} w := by
  have H := primeCyclicTower_induction_over_CM_base hI hB hA hC hL t bk (tw_le t)
  have TM := temperedAtInfinityOfSupercuspidal_of_induction hB bk H
  have tc₂ : IsTotallyComplex K₂ := isTotallyComplex_of_subfield C₂.le tc₁
  obtain ⟨T₂, L⟩ := temperedDescentAndLifting_of_primeCyclicTower hI hT hA hC hL t₂ tc₂ (tw_le t₂) TM
  have R₂ : ∀ a : CF K₂, a.f.Unitary → CMBaseChange.IsTemperedAlmostEverywhere₃ {a} → HalfIntegralInfinityType {a} ∧ ∀ u, HalfIntegralSupportExponents {a} u := fun a ua ta => by
    obtain ⟨A', uA', wA', iA', fA'⟩ := L a ua
    have tA : CMBaseChange.IsTemperedAlmostEverywhere₃ A' := AlmostEverywhereTempered.tempered_ae_of_weakBaseChange I ta wA'
    have mem : ∀ m ∈ A', HalfIntegralInfinityType {m} ∧ ∀ w, HalfIntegralSupportExponents {m} w := fun m hm =>
      AlmostEverywhereTempered.over_M I hP f i bk H m (uA' m hm) (AlmostEverywhereTempered.tempered_ae_of_mem hm tA)
    refine ⟨iA' (halfIntegralInfinityType_iff_forall_mem.2 fun m hm => (mem m hm).1), fun u => ?_⟩
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty (tw_le t₂) u
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact fA' w (exponentCondition_iff.2 fun m hm => (mem m hm).2 w)
  have p2 := Nat.prime_two
  have g₂ : IsTotallyComplex K₁ ∨ ((2 : ℕ) = 2 ∧ IsTotallyComplex K₂) := Or.inl tc₁
  have g₁ : IsTotallyComplex K ∨ ((2 : ℕ) = 2 ∧ IsTotallyComplex K₁) := Or.inr ⟨rfl, tc₁⟩
  have T₁ : TemperedAtInfinityOfSupercuspidal K₁ := hT K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 g₂ T₂
  have T₀ : TemperedAtInfinityOfSupercuspidal K := hT K K₁ 2 s₁ σ₁ η₁ C₁ p2 g₁ T₁
  have AI₂ : AllAutomorphicInduction C₂.le := hA K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 g₂ T₁
  have BC₂ : AllUnitaryCuspFormsHaveBaseChange C₂.le := hC K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 g₂ T₂ AI₂
  have AI₁ : AllAutomorphicInduction C₁.le := hA K K₁ 2 s₁ σ₁ η₁ C₁ p2 g₁ T₀
  have BC₁ : AllUnitaryCuspFormsHaveBaseChange C₁.le := hC K K₁ 2 s₁ σ₁ η₁ C₁ p2 g₁ T₁ AI₁
  obtain ⟨A₁, u₁, w₁, x₁⟩ := BC₁ π uπ
  obtain ⟨A₂, u₂, w₂⟩ := exists_weakBaseChange_isobaric₂ BC₂ A₁ u₁
  have t₁ : CMBaseChange.IsTemperedAlmostEverywhere₃ A₁ := AlmostEverywhereTempered.tempered_ae_of_weakBaseChange I tπ w₁
  have tA₂ : CMBaseChange.IsTemperedAlmostEverywhere₃ A₂ := AlmostEverywhereTempered.tempered_ae_of_weakBaseChange I t₁ w₂
  have z₂ : ∀ m ∈ A₂, HalfIntegralInfinityType {m} ∧ ∀ u, HalfIntegralSupportExponents {m} u := fun m hm => R₂ m (u₂ m hm) (AlmostEverywhereTempered.tempered_ae_of_mem hm tA₂)
  have z₁I : HalfIntegralInfinityType A₁ := halfIntegralInfinityType_of_baseChange hI C₂ p2 g₂ u₁ u₂ w₂ (halfIntegralInfinityType_iff_forall_mem.2 fun m hm => (z₂ m hm).1)
  have z₁F : ∀ u, HalfIntegralSupportExponents A₁ u := fun u => by
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₂.le u
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact (hL K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 tc₁ AI₂ BC₂ A₁ A₂ u₁ u₂ w₂ w).2 (exponentCondition_iff.2 fun m hm => (z₂ m hm).2 w)
  refine ⟨halfIntegralInfinityType_of_baseChange hI C₁ p2 g₁ (unit_one uπ) u₁ w₁ z₁I, fun w sp => ?_⟩
  obtain ⟨w', hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₁.le w
  obtain ⟨-, e, he⟩ := ((AutomorphicTensorProduct.places K K₁ 2 s₁ σ₁ η₁ C₁ p2 w).2.2.2.2.2.1 w' (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2.2.2 sp
  exact halfIntegralSupportExponents_descent x₁ he (z₁F w')
theorem halfIntegral_exponents_of_temperedAE (I : In) (hF : FieldX) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction)
    (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (adm : Adm K) (π : CF K) (uπ : π.f.Unitary) (tπ : CMBaseChange.IsTemperedAlmostEverywhere₃ {π}) :
    HalfIntegralInfinityType {π} ∧ ∀ w, HalfIntegralSupportExponents {π} w := by
  obtain ⟨F, L, _, tr, le₁, le₂, sol⟩ := adm
  haveI := tr
  have get : ∀ B : Finset (AutomorphicTensorProduct.Pl F), HalfIntegralInfinityType {π} ∧ ∀ w, und le₁ w ∈ B → HalfIntegralSupportExponents {π} w := fun B => by
    obtain ⟨k, K₁, K₂, M, _, _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, bk, tc, t₂, t, -, sp₁, -⟩ :=
      hF F K L le₁ le₂ sol B
    have := main I hP hI hT hB hA hC hL f i bk C₁ C₂ tc t₂ t π uπ tπ
    exact ⟨this.1, fun w hw => this.2 w (sp₁ w hw)⟩
  exact ⟨(get ∅).1, fun w => (get {und le₁ w}).2 w (Finset.mem_singleton_self _)⟩
theorem rec_tempered (I : In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hP : TemperedIffHalfIntegral) (π : UC K) (hi : HalfIntegralInfinityType {TotallyRealFunctoriality.ofUnitaryCusp π})
    (hf : ∀ w, HalfIntegralSupportExponents {TotallyRealFunctoriality.ofUnitaryCusp π} w) : TotallyRealAndCMFunctoriality.Tempered π := by
  have u : (TotallyRealFunctoriality.ofUnitaryCusp π).f.Unitary := π.2.2
  obtain ⟨a, -, f⟩ := hP K (TotallyRealFunctoriality.ofUnitaryCusp π) u
  have A := a.2 hi
  exact ⟨fun v => ((TotallyRealFunctoriality.smf I Z).2 K (TotallyRealFunctoriality.ofUnitaryCusp π) v u).2.1.1 ((f v).2 (hf v)),
    fun w a ha => A.1 w _ ((LocalHarmonicAnalysis.parR_iff (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha,
    fun w a ha => A.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha⟩
theorem tempered_almost_everywhere_ofUnitaryCusp {π : UC K} (t : RamanujanSelberg.IsTemperedAlmostEverywhere₄ π) : CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} := by
  refine Filter.Eventually.mono t fun v h => ?_
  have e : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v = RamanujanSelberg.sat π v := Multiset.singleton_bind _ _
  exact ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact h.1, fun z hz => h.2 z (e ▸ hz)⟩
end TemperedEverywhere₂
theorem temperedAll (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (m : ModelsInAlgClosure) (hF : UnitaryConverseTheorem.SolubleBaseChangeInduction.FieldX) (hP : UnitaryConverseTheorem.SolubleBaseChangeInduction.TemperedIffHalfIntegral) (hI : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter)
    (hT : UnitaryConverseTheorem.SolubleBaseChangeInduction.TemperedCyclicDescent) (hB : UnitaryConverseTheorem.SolubleBaseChangeInduction.TemperedFromInduction) (hA : UnitaryConverseTheorem.SolubleBaseChangeInduction.AIo) (hC : UnitaryConverseTheorem.SolubleBaseChangeInduction.BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) :
    TemperedAll := by
  intro K _ _ adm φ
  intro tφ
  obtain ⟨k, -, _, _, _, s, -, -, -, -, -, ha, -, -⟩ := m K K
  obtain ⟨π, -, hs, -, -, hd⟩ := T.dn K φ
  refine hd ?_
  obtain ⟨pl, -, h⟩ := T.tr k K s
  obtain ⟨π', -, e2, e3⟩ := h π
  have tπ : RamanujanSelberg.IsTemperedAlmostEverywhere₄ π := Filter.Eventually.mono tφ fun v hv => by
    obtain ⟨a, ha', hz⟩ := hv
    obtain ⟨p, e⟩ := hs v a ha'
    exact ⟨p, by rw [e]; exact hz⟩
  have tπ' : RamanujanSelberg.IsTemperedAlmostEverywhere₄ π' := by
    have := pl.symm.injective.tendsto_cofinite.eventually tπ
    refine Filter.Eventually.mono this fun x hx => ?_
    have c := e3 (pl.symm x)
    rw [Equiv.apply_symm_apply] at c
    exact ⟨c.1.2 hx.1, fun z hz => hx.2 z (by rw [← c.2.1 hx.1]; exact hz)⟩
  obtain ⟨zi, zf⟩ := TemperedEverywhere₂.halfIntegral_exponents_of_temperedAE I hF hP hI hT hB hA hC hL f i (ha adm) (TotallyRealFunctoriality.ofUnitaryCusp π') π'.2.2 (TemperedEverywhere₂.tempered_almost_everywhere_ofUnitaryCusp tπ')
  have R : RamanujanSelberg.TpR π' := RamanujanSelberg.TemperedSatakeParameter.temperedCondition_of_tempered ⟨I, Z⟩ (RamanujanSelberg.TemperedCasselmanBound₂.jacquetTemperedCasselmanBound_of_supercuspidalCorrespondence (TotallyRealFunctoriality.smf I) Z) π' (TemperedEverywhere₂.rec_tempered I Z hP π' zi zf)
  obtain ⟨r1, r2, r3⟩ := R
  refine ⟨fun v sv => ?_, fun v => (e3 v).2.2.2.1 (r2 _), fun τ z hz => r3 (τ.comp (s : k →+* K)) z (by rw [e2]; exact hz)⟩
  have c := e3 v
  have t := r1 _ (c.1.2 sv)
  exact ⟨sv, fun z hz => t.2 z (by rw [c.2.1 sv]; exact hz)⟩
end SolubleTowers
