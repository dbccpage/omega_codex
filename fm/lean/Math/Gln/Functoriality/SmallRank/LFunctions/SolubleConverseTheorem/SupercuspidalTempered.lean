import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.AlmostEverywhereTempered
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.LiftingTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SupercuspidalSplitTempered
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le spl_mid TemperedIffHalfIntegral WeakBaseChangeInfinitesimalCharacter TemperedCyclicDescent TemperedFromInduction AIo BaseChangeOfAutomorphicInduction TemperedAtInfinityOfSupercuspidal AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange HalfIntegralSupportExponents HalfIntegralInfinityType)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents (Lw InducedWithExponentControl primeCyclicTower_induction_over_CM_base temperedAtInfinityOfSupercuspidal_of_induction tw_le isTotallyComplex_of_subfield unit_one halfIntegralInfinityType_iff_forall_mem exponentCondition_iff halfIntegralInfinityType_of_baseChange)
section
variable {k X X' : Fld} [NumberField k] [NumberField X] [NumberField X']
def E0 (A : Isob X) (p : AutomorphicTensorProduct.Pl Q0) : Prop := ∀ x, und (rationals_le X) x = p → ∀ c ∈ isobaricSupport A x, Ex c 0
def TowerLiftExponentControl (h : k ≤ X) : Prop := TemperedAtInfinityOfSupercuspidal X → TemperedAtInfinityOfSupercuspidal k ∧ ∀ a : CF k, a.f.Unitary → ∃ A' : Isob X, AutomorphicTensorProduct.Unit A' ∧ WBC h {a} A' ∧
  (HalfIntegralInfinityType A' → HalfIntegralInfinityType {a}) ∧ (∀ w, HalfIntegralSupportExponents A' w → HalfIntegralSupportExponents {a} (und h w)) ∧ ∀ p, SplitIn (rationals_le X) p → E0 {a} p → E0 A' p
theorem exists_unitary_weakBaseChange_and_exBC {h : k ≤ X} (H : AllUnitaryCuspFormsHaveBaseChange h) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) : ∃ A' : Isob X, AutomorphicTensorProduct.Unit A' ∧ WBC h A A' ∧ IsExactAtSplitPlaces h A A' := by
  induction A using Multiset.induction_on with
  | empty =>
    exact ⟨0, fun π hπ => absurd hπ (Multiset.notMem_zero _), Eventually.of_forall fun w => by simp [satI],
      fun v w e _ => by simp [isobaricSupport]⟩
  | cons a s ih =>
    rw [← Multiset.singleton_add]
    obtain ⟨A₁, u₁, w₁, x₁⟩ := H a (uA a (Multiset.mem_cons_self _ _))
    obtain ⟨A₂, u₂, w₂, x₂⟩ := ih fun π hπ => uA π (Multiset.mem_cons_of_mem hπ)
    exact ⟨A₁ + A₂, fun π hπ => (Multiset.mem_add.1 hπ).elim (u₁ π) (u₂ π),
      ((BaseChangeAndInduction.Main.wOps k X h {a} s A₁ A₂).2 w₁).1 w₂, fun v w e he => by
        rw [TotallyRealFunctoriality.cuspidalSupport_add, TotallyRealFunctoriality.cuspidalSupport_add, x₁ v w e he, x₂ v w e he, Multiset.map_add]⟩
theorem dim_pos_of_mem_support {A : Isob X} {x : AutomorphicTensorProduct.Pl X} {c} (hc : c ∈ isobaricSupport A x) : 0 < dm c := by
  obtain ⟨π, -, m⟩ := Multiset.mem_bind.1 hc
  obtain ⟨-, -, -, d, -⟩ := BaseChangeAndInduction.Main.glob X _ π.f x π.2
  exact (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [d]; exact π.2) c m).pos
theorem e0_up {h : X ≤ X'} {A : Isob X} {A' : Isob X'} {p : AutomorphicTensorProduct.Pl Q0} (x : IsExactAtSplitPlaces h A A') (sp : SplitIn (rationals_le X') p) (E : E0 A p) :
    E0 A' p := fun y hy c hc => by
  have hv : und (rationals_le X) (und h y) = p := (BaseChangeAndInduction.placeUnder_trans₂ (rationals_le X) h y).symm.trans hy
  obtain ⟨f1, e, he⟩ := TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn (spl_mid h (le_refl X') sp hv) rfl
  have tp := splE_incl he f1
  rw [x _ y e he] at hc
  obtain ⟨c₀, h₀, rfl⟩ := Multiset.mem_map.1 hc
  exact TotallyRealFunctoriality.TemperednessDescent.ex_pull tp.symm (dim_pos_of_mem_support h₀) (E _ hv c₀ h₀)
theorem spl_dn (h : X ≤ X') {p : AutomorphicTensorProduct.Pl Q0} (sp : SplitIn (rationals_le X') p) : SplitIn (rationals_le X) p :=
  spl_mid (rationals_le X) h sp (BaseChangeAndInduction.Ar.placeUnder_refl₄ p)
theorem e0_mem {A : Isob X} {p : AutomorphicTensorProduct.Pl Q0} {m : CF X} (hm : m ∈ A) (E : E0 A p) : E0 {m} p := fun x hx c hc =>
  E x hx c (Multiset.mem_bind.2 ⟨m, hm, by simpa [isobaricSupport] using hc⟩)
theorem up3 (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (tc : IsTotallyComplex k) {d s σ η}
    (C : CycExt X X' d s σ η) (hd : d.Prime) {h : k ≤ X} (H : TowerLiftExponentControl h) : TowerLiftExponentControl (h.trans C.le) := fun T' => by
  have tX : IsTotallyComplex X := isTotallyComplex_of_subfield h tc
  have T : TemperedAtInfinityOfSupercuspidal X := hT X X' d s σ η C hd (Or.inl tX) T'
  obtain ⟨TK, L⟩ := H T
  have AI : AllAutomorphicInduction C.le := hA X X' d s σ η C hd (Or.inl tX) T
  have BC : AllUnitaryCuspFormsHaveBaseChange C.le := hC X X' d s σ η C hd (Or.inl tX) T' AI
  refine ⟨TK, fun a ua => ?_⟩
  obtain ⟨A', uA', wA', iA', fA', eA'⟩ := L a ua
  obtain ⟨A'', uA'', wA'', xA''⟩ := exists_unitary_weakBaseChange_and_exBC BC A' uA'
  refine ⟨A'', uA'', ((BaseChangeAndInduction.Main.wOps k X h {a} 0 A' 0).2 wA').2.2.2.2.2 X' C.le A'' wA'',
    fun i => iA' (halfIntegralInfinityType_of_baseChange hI C hd (Or.inl tX) uA' uA'' wA'' i), fun w H => ?_,
    fun p sp E => e0_up xA'' sp (eA' p (spl_dn C.le sp) E)⟩
  rw [BaseChangeAndInduction.placeUnder_trans₂ h C.le w]
  exact fA' _ ((hL X X' d s σ η C hd tX AI BC A' A'' uA' uA'' wA'' w).2 H)
end
theorem ind3 (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) {k X : Fld} (t : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw k X) :
    ∀ [NumberField k] [NumberField X] (tc : IsTotallyComplex k) (h : k ≤ X), TowerLiftExponentControl h := by
  induction t with
  | refl => exact fun tc h T => ⟨T, fun a ua => ⟨{a}, unit_one ua, UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.weakBaseChange_refl₂ _, id,
      fun w H => by rwa [BaseChangeAndInduction.Ar.placeUnder_refl₄], fun p _ E => E⟩⟩
  | step k' k'' d s σ η C t hd ih =>
    intro _ _ tc h
    exact up3 hI hT hA hC hL tc C hd (ih tc (tw_le t))
theorem tw_cat {a b c : Fld} (h : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw a b) (t : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw b c) : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw a c := by
  induction t with
  | refl => exact h
  | step k' k'' d s σ η C t hd ih => exact UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw.step _ _ _ d s σ η C ih hd
theorem over_M {k M : Fld} [NumberField k] [IsCMField k] [NumberField M] (hP : TemperedIffHalfIntegral) (hd : TensorProductLocalParameters.Del 5) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i)
    (bk : Base k) {h : k ≤ M} (H : Lw h) (m : CF M) (um : m.f.Unitary) {p : AutomorphicTensorProduct.Pl Q0} (sp : SplitIn (rationals_le M) p) (E : E0 {m} p) :
    HalfIntegralInfinityType {m} ∧ ∀ w, HalfIntegralSupportExponents {m} w := by
  obtain ⟨A, dA⟩ := H m um
  obtain ⟨v, hv⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le k) p
  have sv : SplitIn h v := spl_mid h (le_refl M) sp hv
  have X := dA.x v (fun w => TotallyRealFunctoriality.pp (incl h) v w) fun w hw => by
    obtain ⟨-, e, he⟩ := TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn sv (BaseChangeAndInduction.mem_placesOver₆.1 hw)
    exact ⟨e, he, TotallyRealFunctoriality.localPullback_eq_pull_of_split he⟩
  have key : ∀ c ∈ isobaricSupport A v, Ex c 0 := fun c hc => by
    rw [X] at hc
    obtain ⟨w, hw, hc⟩ := Multiset.mem_sum.1 hc
    have hwv := BaseChangeAndInduction.mem_placesOver₆.1 hw
    obtain ⟨f1, e, he⟩ := TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn sv hwv
    have tp := splE_incl he f1
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hc
    rw [TotallyRealFunctoriality.localPullback_eq_pull_of_split he]
    exact TotallyRealFunctoriality.TemperednessDescent.ex_pull tp (dim_pos_of_mem_support hc') (E w ((BaseChangeAndInduction.placeUnder_trans₂ (rationals_le k) h w).trans (by rw [hwv, hv])) c' hc')
  have tc : IsTotallyComplex k := CMBaseChange.isTotallyComplex_of_isCMField_le (le_refl k)
  have z : ∀ a ∈ A, HalfIntegralInfinityType {a} ∧ ∀ u, HalfIntegralSupportExponents {a} u := fun a ha => by
    have ua := dA.u a ha
    have ts := hd k bk a ua (.inr ⟨v, fun c hc => key c (Multiset.mem_bind.2 ⟨a, ha, hc⟩)⟩)
    obtain ⟨-, x, y⟩ := hP k a ua
    exact ⟨(x tc).1 (i k bk a ua ts), fun u => (y u).1 (f k bk a ua ts u)⟩
  exact ⟨dA.i (halfIntegralInfinityType_iff_forall_mem.2 fun a ha => (z a ha).1), fun w => dA.f w (exponentCondition_iff.2 fun a ha => (z a ha).2 _)⟩
end SolubleTowers.SupercuspidalSplitTempered
namespace SolubleTowers.Cv
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le TemperedIffHalfIntegral WeakBaseChangeInfinitesimalCharacter TemperedCyclicDescent TemperedFromInduction AIo BaseChangeOfAutomorphicInduction TemperedAtInfinityOfSupercuspidal HalfIntegralSupportExponents HalfIntegralInfinityType)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents (primeCyclicTower_induction_over_CM_base temperedAtInfinityOfSupercuspidal_of_induction tw_le halfIntegralInfinityType_iff_forall_mem exponentCondition_iff)
theorem tpS (hF : UnitaryConverseTheorem.SolubleBaseChangeInduction.FieldX) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx)
    (hd : TensorProductLocalParameters.Del 5) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) : TpS := by
  rintro K _ ⟨F, L, _, tr, le₁, le₂, sol⟩ tcK
  have := tr
  obtain ⟨k, K₁, K₂, M, _, _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, bk, tc, t₂, t, gal, -, -⟩ := hF F K L le₁ le₂ sol ∅
  have p2 := Nat.prime_two
  have tK : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw K M := SupercuspidalSplitTempered.tw_cat (UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw.step K K₁ K₂ 2 s₂ σ₂ η₂ C₂
    (UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw.step K K K₁ 2 s₁ σ₁ η₁ C₁ (UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw.refl K) p2) p2) t₂
  refine ⟨M, inferInstance, tw_le tK, fun p σ sp uσ cu => ?_⟩
  have H := primeCyclicTower_induction_over_CM_base hI hB hA hC hL t bk (tw_le t)
  have TM : TemperedAtInfinityOfSupercuspidal M := temperedAtInfinityOfSupercuspidal_of_induction hB bk H
  obtain ⟨-, L'⟩ := SupercuspidalSplitTempered.ind3 hI hT hA hC hL tK tcK (tw_le tK) TM
  obtain ⟨A', uA', wA', iA', fA', eA'⟩ := L' σ uσ
  have E : SupercuspidalSplitTempered.E0 {σ} p := fun x hx c hc => by
    have m : c ∈ supp (localComponentClass σ.f x) := by simpa [isobaricSupport] using hc
    rw [(cu x hx).supp] at m
    rw [Multiset.mem_singleton.1 m]
    exact AutomorphicTensorProduct.cc_unit uσ x
  have E' := eA' p sp E
  have z : ∀ m ∈ A', HalfIntegralInfinityType {m} ∧ ∀ w, HalfIntegralSupportExponents {m} w := fun m hm =>
    SupercuspidalSplitTempered.over_M hP hd f i bk H m (uA' m hm) sp (SupercuspidalSplitTempered.e0_mem hm E')
  have zI : HalfIntegralInfinityType {σ} := iA' (halfIntegralInfinityType_iff_forall_mem.2 fun m hm => (z m hm).1)
  have zF : ∀ v, HalfIntegralSupportExponents {σ} v := fun v => by
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty (tw_le tK) v
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact fA' w (exponentCondition_iff.2 fun m hm => (z m hm).2 w)
  obtain ⟨a, -, c⟩ := hP K σ uσ
  refine ⟨?_, a.2 zI, fun v x hx => (LocalLanglandsCorrespondence.uniP_of_in I Z K σ v uσ).2.1.1 ((c v).2 (zF v)) x hx⟩
  filter_upwards [AutomorphicTensorProduct.sph_ev I {σ}] with v s
  exact AlmostEverywhereTempered.tempered_of_spherical_of_halfIntegral_exponents I uσ s (zF v)
end SolubleTowers.Cv
