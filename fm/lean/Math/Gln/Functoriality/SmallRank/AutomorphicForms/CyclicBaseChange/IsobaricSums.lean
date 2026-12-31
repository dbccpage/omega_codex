import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TemperednessDescent
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace IsobaricSumExponents
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem exponentCondition_iff {A : Isob k} {v : AutomorphicTensorProduct.Pl k} : HalfIntegralSupportExponents A v ↔ ∀ a ∈ A, HalfIntegralSupportExponents {a} v := by
  simp only [HalfIntegralSupportExponents, isobaricSupport, Multiset.mem_bind, Multiset.singleton_bind]
  exact ⟨fun H a ha c hc => H c ⟨a, ha, hc⟩, fun H c ⟨a, ha, hc⟩ => H a ha c hc⟩
theorem halfIntegralInfinityType_iff_forall_mem {A : Isob k} : HalfIntegralInfinityType A ↔ ∀ a ∈ A, HalfIntegralInfinityType {a} := by
  simp only [HalfIntegralInfinityType, isobaricInfinitesimalCharacter, Multiset.mem_bind, Multiset.singleton_bind]
  exact ⟨fun H a ha φ p hp => H φ p ⟨a, ha, hp⟩, fun H φ p ⟨a, ha, hp⟩ => H a ha φ p hp⟩
theorem halfIntegralSupportExponents_add {A B : Isob k} {v : AutomorphicTensorProduct.Pl k} : HalfIntegralSupportExponents (A + B) v ↔ HalfIntegralSupportExponents A v ∧ HalfIntegralSupportExponents B v := by
  simp only [exponentCondition_iff (A := A + B), exponentCondition_iff (A := A), exponentCondition_iff (A := B), Multiset.mem_add]
  exact ⟨fun H => ⟨fun a h => H a (Or.inl h), fun a h => H a (Or.inr h)⟩, fun H a h => h.elim (H.1 a) (H.2 a)⟩
theorem halfIntegralInfinityType_add {A B : Isob k} : HalfIntegralInfinityType (A + B) ↔ HalfIntegralInfinityType A ∧ HalfIntegralInfinityType B := by
  simp only [halfIntegralInfinityType_iff_forall_mem (A := A + B), halfIntegralInfinityType_iff_forall_mem (A := A), halfIntegralInfinityType_iff_forall_mem (A := B), Multiset.mem_add]
  exact ⟨fun H => ⟨fun a h => H a (Or.inl h), fun a h => H a (Or.inr h)⟩, fun H a h => h.elim (H.1 a) (H.2 a)⟩
theorem halfIntegralSupportExponents_zero (v : AutomorphicTensorProduct.Pl k) : HalfIntegralSupportExponents (0 : Isob k) v := exponentCondition_iff.2 fun a h => absurd h (Multiset.notMem_zero _)
theorem halfIntegralInfinityType_zero : HalfIntegralInfinityType (0 : Isob k) := halfIntegralInfinityType_iff_forall_mem.2 fun a h => absurd h (Multiset.notMem_zero _)
structure InducedWithExponentControl (h : k ≤ k') (B : Isob k') (A : Isob k) : Prop where
  u : AutomorphicTensorProduct.Unit A
  w : IsWeakAutomorphicInduction h B A
  x : ExactInductionAtSplit h B A
  i : HalfIntegralInfinityType A → HalfIntegralInfinityType B
  f : ∀ w, HalfIntegralSupportExponents A (und h w) → HalfIntegralSupportExponents B w
theorem InducedWithExponentControl.add {h : k ≤ k'} {B₁ B₂ : Isob k'} {A₁ A₂ : Isob k} (a : InducedWithExponentControl h B₁ A₁) (b : InducedWithExponentControl h B₂ A₂) :
    InducedWithExponentControl h (B₁ + B₂) (A₁ + A₂) where
  u := fun π hπ => (Multiset.mem_add.1 hπ).elim (a.u π) (b.u π)
  w := ((BaseChangeAndInduction.Main.wOps k k' h A₁ A₂ B₁ B₂).1 a.w).1 b.w
  x := fun v p hp => by
    rw [TotallyRealFunctoriality.cuspidalSupport_add, a.x v p hp, b.x v p hp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [TotallyRealFunctoriality.cuspidalSupport_add, Multiset.map_add]
  i := fun H => halfIntegralInfinityType_add.2 ⟨a.i (halfIntegralInfinityType_add.1 H).1, b.i (halfIntegralInfinityType_add.1 H).2⟩
  f := fun w H => halfIntegralSupportExponents_add.2 ⟨a.f w (halfIntegralSupportExponents_add.1 H).1, b.f w (halfIntegralSupportExponents_add.1 H).2⟩
theorem InducedWithExponentControl.zero (h : k ≤ k') : InducedWithExponentControl h (0 : Isob k') 0 := by
  obtain ⟨A, -, -, -⟩ := TotallyRealFunctoriality.hasAutomorphicInduction_zero h
  refine ⟨fun π hπ => absurd hπ (Multiset.notMem_zero _), TotallyRealFunctoriality.isWeakInduction_iff_eulerPoly.2 (Eventually.of_forall fun v => ?_),
    fun v p _ => ?_, fun _ => halfIntegralInfinityType_zero, fun w _ => halfIntegralSupportExponents_zero w⟩
  · simp [satI, eulerPolynomial₂]
  · simp [isobaricSupport]
theorem dn_all {h : k ≤ k'} (H : ∀ b : CF k', b.f.Unitary → ∃ A, InducedWithExponentControl h {b} A) (B : Isob k') (uB : AutomorphicTensorProduct.Unit B) :
    ∃ A, InducedWithExponentControl h B A := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, InducedWithExponentControl.zero h⟩
  | cons a s ih =>
    rw [← Multiset.singleton_add]
    obtain ⟨A₁, d₁⟩ := H a (uB a (Multiset.mem_cons_self _ _))
    obtain ⟨A₂, d₂⟩ := ih fun π hπ => uB π (Multiset.mem_cons_of_mem hπ)
    exact ⟨_, d₁.add d₂⟩
theorem exists_weakBaseChange_isobaric₂ {h : k ≤ k'} (H : AllUnitaryCuspFormsHaveBaseChange h) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) : ∃ A' : Isob k', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, fun π hπ => absurd hπ (Multiset.notMem_zero _), Eventually.of_forall fun w => by simp [satI]⟩
  | cons a s ih =>
    rw [← Multiset.singleton_add]
    obtain ⟨A₁, u₁, w₁, -⟩ := H a (uA a (Multiset.mem_cons_self _ _))
    obtain ⟨A₂, u₂, w₂⟩ := ih fun π hπ => uA π (Multiset.mem_cons_of_mem hπ)
    exact ⟨A₁ + A₂, fun π hπ => (Multiset.mem_add.1 hπ).elim (u₁ π) (u₂ π),
      ((BaseChangeAndInduction.Main.wOps k k' h {a} s A₁ A₂).2 w₁).1 w₂⟩
theorem ext_emb (h : k ≤ k') (φ : k →+* ℂ) : ∃ φ' : k' →+* ℂ, φ'.comp (incl h) = φ := by
  letI := (incl h).toAlgebra
  letI := φ.toAlgebra
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  exact ⟨(IsAlgClosed.lift : k' →ₐ[k] ℂ).toRingHom, RingHom.ext fun a => (IsAlgClosed.lift : k' →ₐ[k] ℂ).commutes a⟩
theorem halfIntegralSupportExponents_of_orbit {σ : k' ≃+* k'} {d : ℕ} (hd : 0 < d) {b : CF k'} {w : AutomorphicTensorProduct.Pl k'} (H : HalfIntegralSupportExponents (orb σ d {b}) w) : HalfIntegralSupportExponents {b} w :=
  exponentCondition_iff.1 H b (Multiset.mem_sum.2 ⟨0, Finset.mem_range.2 hd, Multiset.mem_map.2 ⟨b, Multiset.mem_singleton_self b,
    BaseChangeAndInduction.TwistActionPoleCount.galoisPowerConjugate_zero σ b⟩⟩)
theorem dn_refl (b : CF k) (ub : b.f.Unitary) : InducedWithExponentControl (le_refl k) {b} {b} := by
  refine ⟨fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact ub, TotallyRealFunctoriality.isWeakInduction_iff_eulerPoly.2 (Eventually.of_forall fun v => ?_),
    fun v p hp => ?_, id, fun w H => ?_⟩
  · rw [BaseChangeAndInduction.Ar.placesOver_refl₃, Finset.prod_singleton, BaseChangeAndInduction.Ar.fd_refl, Polynomial.expand_one]
  · rw [BaseChangeAndInduction.Ar.placesOver_refl₃, Finset.sum_singleton]
    obtain ⟨e, he, hpe⟩ := hp v (by rw [BaseChangeAndInduction.Ar.placesOver_refl₃]; exact Finset.mem_singleton_self v)
    have e1 : e = RingEquiv.refl _ := BaseChangeAndInduction.isSplitCompletionIso_unique he ⟨continuous_id, fun a => rfl⟩
    have e2 : ∀ c, p v c = c := fun c => by
      rw [hpe, e1]; exact BaseChangeAndInduction.pull_id c
    simp [e2]
  · rwa [BaseChangeAndInduction.Ar.placeUnder_refl₄] at H
theorem weakBaseChange_refl₂ (a : Isob k) : WBC (le_refl k) a a := Eventually.of_forall fun w => by
  rw [BaseChangeAndInduction.Ar.placeUnder_refl₄, BaseChangeAndInduction.Ar.fd_refl]; simp
theorem halfIntegralSupportExponents_descent {h : k ≤ k'} {π : CF k} {A' : Isob k'} (hx : IsExactAtSplitPlaces h {π} A') {v : AutomorphicTensorProduct.Pl k} {x : AutomorphicTensorProduct.Pl k'} {e}
    (he : IsSplitCompletionIso (incl h) v x e) (H : HalfIntegralSupportExponents A' x) : HalfIntegralSupportExponents {π} v := fun c hc => by
  have tp := splE_incl he (BaseChangeAndInduction.SplitPlaceTransport.residueDegree_eq_one_of_localIso he)
  have s0 : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
  have m : pull e.symm.toRingHom c ∈ isobaricSupport A' x := by
    rw [hx v x e he]; exact Multiset.mem_map_of_mem _ hc
  obtain ⟨t, ht⟩ := H _ m
  obtain ⟨-, -, -, d, -⟩ := BaseChangeAndInduction.Main.glob k _ π.f v π.2
  have pc : 0 < dm c := (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [d]; exact π.2) c (s0 ▸ hc)).pos
  have pd : 0 < dm (pull e.symm.toRingHom c) := by rw [rank_pull_class tp.symm]; exact pc
  have := TotallyRealFunctoriality.TemperednessDescent.ex_pull tp pd ht
  rw [BaseChangeAndInduction.pull_pull, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from RingHom.ext fun a => by simp, BaseChangeAndInduction.pull_id] at this
  exact ⟨t, this⟩
end IsobaricSumExponents
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace IsobaricSumExponents

theorem tw_le {k X : Fld} (t : Tw k X) : k ≤ X := by
  induction t with
  | refl => exact le_refl k
  | step k' k'' d s σ η C t hd ih => exact ih.trans C.le
theorem isTotallyComplex_of_subfield {K X : Fld} [NumberField K] [NumberField X] (h : K ≤ X) (tc : IsTotallyComplex K) : IsTotallyComplex X := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  exact isTotallyComplex_of_algebra (F := ↥K) (K := ↥X)
section
variable {k X X' : Fld} [NumberField k] [NumberField X] [NumberField X']
def Lw (h : k ≤ X) : Prop := ∀ b : CF X, b.f.Unitary → ∃ A, InducedWithExponentControl h {b} A
def TemperedDescentAndLifting (h : k ≤ X) : Prop := TemperedAtInfinityOfSupercuspidal X → TemperedAtInfinityOfSupercuspidal k ∧ ∀ a : CF k, a.f.Unitary → ∃ A' : Isob X, AutomorphicTensorProduct.Unit A' ∧ WBC h {a} A' ∧
  (HalfIntegralInfinityType A' → HalfIntegralInfinityType {a}) ∧ ∀ w, HalfIntegralSupportExponents A' w → HalfIntegralSupportExponents {a} (und h w)
theorem unit_one {b : CF X} (ub : b.f.Unitary) : AutomorphicTensorProduct.Unit {b} := fun π hπ => by
  rw [Multiset.mem_singleton.1 hπ]; exact ub
theorem temperedAtInfinityOfSupercuspidal_of_induction [IsCMField k] (hB : TemperedFromInduction) (bk : Base k) {h : k ≤ X} (H : Lw h) : TemperedAtInfinityOfSupercuspidal X := hB k bk X h fun b ub => by
  obtain ⟨A, d⟩ := H b ub
  exact ⟨A, d.u, d.w, d.x, d.i⟩
theorem up1 [IsCMField k] (hI : WeakBaseChangeInfinitesimalCharacter) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : LocEx) (bk : Base k) {d s σ η}
    (C : CycExt X X' d s σ η) (hd : d.Prime) {h : k ≤ X} (H : Lw h) : Lw (h.trans C.le) := by
  have tc : IsTotallyComplex X := CMBaseChange.isTotallyComplex_of_isCMField_le h
  have T := temperedAtInfinityOfSupercuspidal_of_induction hB bk H
  have AI : AllAutomorphicInduction C.le := hA X X' d s σ η C hd (Or.inl tc) T
  have key : ∀ b : CF X', b.f.Unitary → ∃ B A, AutomorphicTensorProduct.Unit B ∧ IsWeakAutomorphicInduction C.le {b} B ∧ ExactInductionAtSplit C.le {b} B ∧ InducedWithExponentControl h B A ∧
      (HalfIntegralInfinityType A → HalfIntegralInfinityType {b}) := fun b ub => by
    obtain ⟨B, uB, wB, xB⟩ := AI b ub
    obtain ⟨A, dA⟩ := dn_all H B uB
    refine ⟨B, A, uB, wB, xB, dA, fun i => ?_⟩
    have e := (hI X X' d s σ η C hd (Or.inl tc) B {b} uB (unit_one ub)).2 tc wB
    intro φ p hp
    exact dA.i i (φ.comp (incl C.le)) p (by
      rw [e]; exact Multiset.mem_sum.2 ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hp⟩)
  have T' : TemperedAtInfinityOfSupercuspidal X' := hB k bk X' (h.trans C.le) fun b ub => by
    obtain ⟨B, A, uB, wB, xB, dA, i⟩ := key b ub
    exact ⟨A, dA.u, TotallyRealFunctoriality.isWeakInduction_trans dA.w wB, TotallyRealFunctoriality.ex_tr dA.x xB, i⟩
  have BC : AllUnitaryCuspFormsHaveBaseChange C.le := hC X X' d s σ η C hd (Or.inl tc) T' AI
  intro b ub
  obtain ⟨B, A, uB, wB, xB, dA, i⟩ := key b ub
  refine ⟨A, dA.u, TotallyRealFunctoriality.isWeakInduction_trans dA.w wB, TotallyRealFunctoriality.ex_tr dA.x xB, i, fun w H => ?_⟩
  have hz : HalfIntegralSupportExponents B (und C.le w) := dA.f _ (by rwa [BaseChangeAndInduction.placeUnder_trans₂ h C.le w] at H)
  have W : WBC C.le B (orb σ d {b}) :=
    (((BaseChangeAndInduction.Main.p1 X X' d s σ η C hd B B {b} {b} uB uB (unit_one ub) (unit_one ub)).2.1).1 wB).1
  exact halfIntegralSupportExponents_of_orbit hd.pos ((hL X X' d s σ η C hd tc AI BC B _ uB (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d (unit_one ub)) W w).1 hz)
theorem halfIntegralInfinityType_of_baseChange (hI : WeakBaseChangeInfinitesimalCharacter) {d s σ η} (C : CycExt X X' d s σ η) (hd : d.Prime)
    (g : IsTotallyComplex X ∨ (d = 2 ∧ IsTotallyComplex X')) {A : Isob X} {A' : Isob X'} (uA : AutomorphicTensorProduct.Unit A)
    (uA' : AutomorphicTensorProduct.Unit A') (W : WBC C.le A A') (H : HalfIntegralInfinityType A') : HalfIntegralInfinityType A := fun φ p hp => by
  obtain ⟨φ', e⟩ := ext_emb C.le φ
  refine H φ' p ?_
  rw [(hI X X' d s σ η C hd g A A' uA uA').1 W φ', e]
  exact hp
theorem up2 (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : LocEx) (tc : IsTotallyComplex k) {d s σ η}
    (C : CycExt X X' d s σ η) (hd : d.Prime) {h : k ≤ X} (H : TemperedDescentAndLifting h) : TemperedDescentAndLifting (h.trans C.le) := fun T' => by
  have tX : IsTotallyComplex X := isTotallyComplex_of_subfield h tc
  have T : TemperedAtInfinityOfSupercuspidal X := hT X X' d s σ η C hd (Or.inl tX) T'
  obtain ⟨TK, L⟩ := H T
  have AI : AllAutomorphicInduction C.le := hA X X' d s σ η C hd (Or.inl tX) T
  have BC : AllUnitaryCuspFormsHaveBaseChange C.le := hC X X' d s σ η C hd (Or.inl tX) T' AI
  refine ⟨TK, fun a ua => ?_⟩
  obtain ⟨A', uA', wA', iA', fA'⟩ := L a ua
  obtain ⟨A'', uA'', wA''⟩ := exists_weakBaseChange_isobaric₂ BC A' uA'
  refine ⟨A'', uA'', ((BaseChangeAndInduction.Main.wOps k X h {a} 0 A' 0).2 wA').2.2.2.2.2 X' C.le A'' wA'',
    fun i => iA' (halfIntegralInfinityType_of_baseChange hI C hd (Or.inl tX) uA' uA'' wA'' i), fun w H => ?_⟩
  rw [BaseChangeAndInduction.placeUnder_trans₂ h C.le w]
  exact fA' _ ((hL X X' d s σ η C hd tX AI BC A' A'' uA' uA'' wA'' w).2 H)
end
theorem primeCyclicTower_induction_over_CM_base (hI : WeakBaseChangeInfinitesimalCharacter) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : LocEx) {k X : Fld} (t : Tw k X) :
    ∀ [NumberField k] [IsCMField k] [NumberField X] (bk : Base k) (h : k ≤ X), Lw h := by
  induction t with
  | refl => intro _ _ _ bk h b ub; exact ⟨{b}, dn_refl b ub⟩
  | step k' k'' d s σ η C t hd ih =>
    intro _ _ _ bk h
    exact up1 hI hB hA hC hL bk C hd (ih bk (tw_le t))
theorem temperedDescentAndLifting_of_primeCyclicTower (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : LocEx) {k X : Fld} (t : Tw k X) :
    ∀ [NumberField k] [NumberField X] (tc : IsTotallyComplex k) (h : k ≤ X), TemperedDescentAndLifting h := by
  induction t with
  | refl => exact fun tc h T => ⟨T, fun a ua => ⟨{a}, unit_one ua, weakBaseChange_refl₂ _, id, fun w H => by rwa [BaseChangeAndInduction.Ar.placeUnder_refl₄]⟩⟩
  | step k' k'' d s σ η C t hd ih =>
    intro _ _ tc h
    exact up2 hI hT hA hC hL tc C hd (ih tc (tw_le t))
end IsobaricSumExponents
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace IsobaricSumExponents

section
variable {k M : Fld} [NumberField k] [IsCMField k] [NumberField M]
theorem over_M (hP : TemperedIffHalfIntegral) (hD : Del109) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (bk : Base k) (gal : GalOver k M) {h : k ≤ M}
    (H : Lw h) (b : CF M) (ub : b.f.Unitary) (r : b.rk ≤ 5) : HalfIntegralInfinityType {b} ∧ ∀ w, HalfIntegralSupportExponents {b} w := by
  obtain ⟨A, dA⟩ := H b ub
  have T : CMBaseChange.IsTemperedAlmostEverywhere₃ A := hD k bk M h gal (fun b ub => let ⟨A, d⟩ := H b ub; ⟨A, d.u, d.w, d.x⟩) b ub r A dA.u dA.w
  have tc : IsTotallyComplex k := CMBaseChange.isTotallyComplex_of_isCMField_le (le_refl k)
  have key : ∀ ρ ∈ A, HalfIntegralInfinityType {ρ} ∧ ∀ v, HalfIntegralSupportExponents {ρ} v := fun ρ hρ => by
    have uρ := dA.u ρ hρ
    have ts : ∀ᶠ v in cofinite, TensorProductLocalParameters.TpS ρ v := T.mono fun v hv =>
      ⟨fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hv.1 ρ hρ,
       fun α hα => hv.2 α (Multiset.mem_bind.2 ⟨ρ, hρ, by simpa [satI] using hα⟩)⟩
    obtain ⟨-, a, c⟩ := hP k ρ uρ
    exact ⟨(a tc).1 (i k bk ρ uρ ts), fun v => (c v).1 (f k bk ρ uρ ts v)⟩
  exact ⟨dA.i (halfIntegralInfinityType_iff_forall_mem.2 fun ρ h => (key ρ h).1), fun w => dA.f w (exponentCondition_iff.2 fun ρ h => (key ρ h).2 _)⟩
end
theorem rk_le {k : Fld} [NumberField k] {A : Isob k} {m : CF k} (hm : m ∈ A) : m.rk ≤ rank A :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk hm)
theorem rank_one {k : Fld} [NumberField k] (a : CF k) : rank {a} = a.rk := by simp [rank]
theorem main (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : LocEx) (hD : Del109)
    (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) {k K K₁ K₂ M : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField K₁]
    [NumberField K₂] [NumberField M] (bk : Base k) {s₁ σ₁ η₁ s₂ σ₂ η₂} (C₁ : CycExt K K₁ 2 s₁ σ₁ η₁)
    (C₂ : CycExt K₁ K₂ 2 s₂ σ₂ η₂) (tc₁ : IsTotallyComplex K₁) (t₂ : Tw K₂ M) (t : Tw k M) (gal : GalOver k M)
    (π : CF K) (uπ : π.f.Unitary) (r : π.rk ≤ 5) : HalfIntegralInfinityType {π} ∧ ∀ w, SplitIn C₁.le w → HalfIntegralSupportExponents {π} w := by
  have H := primeCyclicTower_induction_over_CM_base hI hB hA hC hL t bk (tw_le t)
  have TM := temperedAtInfinityOfSupercuspidal_of_induction hB bk H
  have tc₂ : IsTotallyComplex K₂ := isTotallyComplex_of_subfield C₂.le tc₁
  obtain ⟨T₂, L⟩ := temperedDescentAndLifting_of_primeCyclicTower hI hT hA hC hL t₂ tc₂ (tw_le t₂) TM
  have R₂ : ∀ a : CF K₂, a.f.Unitary → a.rk ≤ 5 → HalfIntegralInfinityType {a} ∧ ∀ u, HalfIntegralSupportExponents {a} u := fun a ua ra => by
    obtain ⟨A', uA', wA', iA', fA'⟩ := L a ua
    have rA : rank A' = a.rk := (BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob wA').trans (rank_one a)
    have mem : ∀ m ∈ A', HalfIntegralInfinityType {m} ∧ ∀ w, HalfIntegralSupportExponents {m} w := fun m hm =>
      over_M hP hD f i bk gal H m (uA' m hm) ((rk_le hm).trans (rA.le.trans ra))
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
  have r₂ : rank A₂ ≤ 5 := by
    rw [BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob w₂, BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob w₁, rank_one]; exact r
  have z₂ : ∀ m ∈ A₂, HalfIntegralInfinityType {m} ∧ ∀ u, HalfIntegralSupportExponents {m} u := fun m hm => R₂ m (u₂ m hm) ((rk_le hm).trans r₂)
  have z₁I : HalfIntegralInfinityType A₁ := halfIntegralInfinityType_of_baseChange hI C₂ p2 g₂ u₁ u₂ w₂ (halfIntegralInfinityType_iff_forall_mem.2 fun m hm => (z₂ m hm).1)
  have z₁F : ∀ u, HalfIntegralSupportExponents A₁ u := fun u => by
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₂.le u
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact (hL K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 tc₁ AI₂ BC₂ A₁ A₂ u₁ u₂ w₂ w).2 (exponentCondition_iff.2 fun m hm => (z₂ m hm).2 w)
  refine ⟨halfIntegralInfinityType_of_baseChange hI C₁ p2 g₁ (unit_one uπ) u₁ w₁ z₁I, fun w sp => ?_⟩
  obtain ⟨w', hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₁.le w
  obtain ⟨-, e, he⟩ := ((AutomorphicTensorProduct.places K K₁ 2 s₁ σ₁ η₁ C₁ p2 w).2.2.2.2.2.1 w' (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2.2.2 sp
  exact halfIntegralSupportExponents_descent x₁ he (z₁F w')
end IsobaricSumExponents
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
