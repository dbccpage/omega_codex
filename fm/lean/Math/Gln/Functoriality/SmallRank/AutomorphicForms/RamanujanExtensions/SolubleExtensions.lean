import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace CyclicBaseChange.SolvableCase
open UnitaryConverseTheorem.SolubleBaseChangeInduction UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {k k' X X' : Fld} [NumberField k] [NumberField k'] [NumberField X] [NumberField X']
def InfCharRealPartsCongruent (c : ℝ) (A : Isob k) : Prop := ∀ φ, ∀ p ∈ isobaricInfinitesimalCharacter A φ, ∃ m : ℤ, p.re = c + m
theorem infinitesimalChar_singleton (a : CF k) (φ : k →+* ℂ) : isobaricInfinitesimalCharacter {a} φ = a.f.inf φ := by simp [isobaricInfinitesimalCharacter]
theorem aligned_iff {c : ℝ} {A : Isob k} : InfCharRealPartsCongruent c A ↔ ∀ a ∈ A, InfCharRealPartsCongruent c {a} := by
  simp only [InfCharRealPartsCongruent, isobaricInfinitesimalCharacter, Multiset.mem_bind, Multiset.singleton_bind]
  exact ⟨fun H a ha φ p hp => H φ p ⟨a, ha, hp⟩, fun H φ p ⟨a, ha, hp⟩ => H a ha φ p hp⟩
theorem infCharRealPartsCongruent_add {c : ℝ} {A B : Isob k} : InfCharRealPartsCongruent c (A + B) ↔ InfCharRealPartsCongruent c A ∧ InfCharRealPartsCongruent c B := by
  simp only [aligned_iff (A := A + B), aligned_iff (A := A), aligned_iff (A := B), Multiset.mem_add]
  exact ⟨fun H => ⟨fun a h => H a (Or.inl h), fun a h => H a (Or.inr h)⟩, fun H a h => h.elim (H.1 a) (H.2 a)⟩
theorem infCharRealPartsCongruent_zero {c : ℝ} : InfCharRealPartsCongruent c (0 : Isob k) := aligned_iff.2 fun a h => absurd h (Multiset.notMem_zero _)
def DescendsWithClass (h : k ≤ k') (B : Isob k') (A : Isob k) : Prop := InducedWithExponentControl h B A ∧ ∀ c, InfCharRealPartsCongruent c B → InfCharRealPartsCongruent c A
theorem DescendsWithClass.add {h : k ≤ k'} {B₁ B₂ : Isob k'} {A₁ A₂ : Isob k} (a : DescendsWithClass h B₁ A₁) (b : DescendsWithClass h B₂ A₂) :
    DescendsWithClass h (B₁ + B₂) (A₁ + A₂) :=
  ⟨a.1.add b.1, fun c H => infCharRealPartsCongruent_add.2 ⟨a.2 c (infCharRealPartsCongruent_add.1 H).1, b.2 c (infCharRealPartsCongruent_add.1 H).2⟩⟩
theorem exists_descendsWithClass_of_unitary {h : k ≤ k'} (H : ∀ b : CF k', b.f.Unitary → ∃ A, DescendsWithClass h {b} A) (B : Isob k') (uB : AutomorphicTensorProduct.Unit B) :
    ∃ A, DescendsWithClass h B A := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, InducedWithExponentControl.zero h, fun c _ => infCharRealPartsCongruent_zero⟩
  | cons a s ih =>
    rw [← Multiset.singleton_add]
    obtain ⟨A₁, d₁⟩ := H a (uB a (Multiset.mem_cons_self _ _))
    obtain ⟨A₂, d₂⟩ := ih fun π hπ => uB π (Multiset.mem_cons_of_mem hπ)
    exact ⟨_, d₁.add d₂⟩
def UnitaryFormsDescend (h : k ≤ X) : Prop := ∀ b : CF X, b.f.Unitary → ∃ A, DescendsWithClass h {b} A
def UnitaryFormsBaseChange (h : k ≤ X) : Prop := TemperedAtInfinityOfSupercuspidal X → TemperedAtInfinityOfSupercuspidal k ∧ ∀ a : CF k, a.f.Unitary → ∃ A' : Isob X, AutomorphicTensorProduct.Unit A' ∧ WBC h {a} A' ∧
  (HalfIntegralInfinityType A' → HalfIntegralInfinityType {a}) ∧ (∀ w, HalfIntegralSupportExponents A' w → HalfIntegralSupportExponents {a} (und h w)) ∧ ∀ c, InfCharRealPartsCongruent c {a} → InfCharRealPartsCongruent c A'
theorem descent_condition_of_unitaryFormsDescend {h : k ≤ X} (H : UnitaryFormsDescend h) : Lw h := fun b ub => let ⟨A, d⟩ := H b ub; ⟨A, d.1⟩
theorem unitaryFormsDescend_trans_cyclic [IsCMField k] (hI : WeakBaseChangeInfinitesimalCharacter) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (bk : Base k) {d s σ η}
    (C : CycExt X X' d s σ η) (hd : d.Prime) {h : k ≤ X} (H : UnitaryFormsDescend h) : UnitaryFormsDescend (h.trans C.le) := by
  have tc : IsTotallyComplex X := CMBaseChange.isTotallyComplex_of_isCMField_le h
  have T := temperedAtInfinityOfSupercuspidal_of_induction hB bk (descent_condition_of_unitaryFormsDescend H)
  have AI : AllAutomorphicInduction C.le := hA X X' d s σ η C hd (Or.inl tc) T
  have key : ∀ b : CF X', b.f.Unitary → ∃ B A, AutomorphicTensorProduct.Unit B ∧ IsWeakAutomorphicInduction C.le {b} B ∧ ExactInductionAtSplit C.le {b} B ∧ DescendsWithClass h B A ∧
      (HalfIntegralInfinityType A → HalfIntegralInfinityType {b}) ∧ ∀ c, InfCharRealPartsCongruent c {b} → InfCharRealPartsCongruent c A := fun b ub => by
    obtain ⟨B, uB, wB, xB⟩ := AI b ub
    obtain ⟨A, dA⟩ := exists_descendsWithClass_of_unitary H B uB
    have e := (hI X X' d s σ η C hd (Or.inl tc) B {b} uB (unit_one ub)).2 tc wB
    refine ⟨B, A, uB, wB, xB, dA, fun i => ?_, fun c a => dA.2 c fun φ p hp => ?_⟩
    · intro φ p hp
      exact dA.1.i i (φ.comp (incl C.le)) p (by
        rw [e]; exact Multiset.mem_sum.2 ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hp⟩)
    · rw [e] at hp
      obtain ⟨φ', -, hp'⟩ := Multiset.mem_sum.1 hp
      exact a φ' p hp'
  have T' : TemperedAtInfinityOfSupercuspidal X' := hB k bk X' (h.trans C.le) fun b ub => by
    obtain ⟨B, A, uB, wB, xB, dA, i, -⟩ := key b ub
    exact ⟨A, dA.1.u, TotallyRealFunctoriality.isWeakInduction_trans dA.1.w wB, TotallyRealFunctoriality.ex_tr dA.1.x xB, i⟩
  have BC : AllUnitaryCuspFormsHaveBaseChange C.le := hC X X' d s σ η C hd (Or.inl tc) T' AI
  intro b ub
  obtain ⟨B, A, uB, wB, xB, dA, i, al⟩ := key b ub
  refine ⟨A, ⟨dA.1.u, TotallyRealFunctoriality.isWeakInduction_trans dA.1.w wB, TotallyRealFunctoriality.ex_tr dA.1.x xB, i, fun w H => ?_⟩, al⟩
  have hz : HalfIntegralSupportExponents B (und C.le w) := dA.1.f _ (by rwa [BaseChangeAndInduction.placeUnder_trans₂ h C.le w] at H)
  have W : WBC C.le B (orb σ d {b}) :=
    (((BaseChangeAndInduction.Main.p1 X X' d s σ η C hd B B {b} {b} uB uB (unit_one ub) (unit_one ub)).2.1).1 wB).1
  exact halfIntegralSupportExponents_of_orbit hd.pos ((hL X X' d s σ η C hd tc AI BC B _ uB (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d (unit_one ub)) W w).1 hz)
theorem al_of_weakBaseChange (hI : WeakBaseChangeInfinitesimalCharacter) {d s σ η} (C : CycExt X X' d s σ η) (hd : d.Prime)
    (g : IsTotallyComplex X ∨ (d = 2 ∧ IsTotallyComplex X')) {A : Isob X} {A' : Isob X'} (uA : AutomorphicTensorProduct.Unit A)
    (uA' : AutomorphicTensorProduct.Unit A') (W : WBC C.le A A') {c : ℝ} (H : InfCharRealPartsCongruent c A) : InfCharRealPartsCongruent c A' := fun φ' p hp => by
  rw [(hI X X' d s σ η C hd g A A' uA uA').1 W φ'] at hp
  exact H _ p hp
theorem unitaryFormsBaseChange_trans_cyclic (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (tc : IsTotallyComplex k) {d s σ η}
    (C : CycExt X X' d s σ η) (hd : d.Prime) {h : k ≤ X} (H : UnitaryFormsBaseChange h) : UnitaryFormsBaseChange (h.trans C.le) := fun T' => by
  have tX : IsTotallyComplex X := isTotallyComplex_of_subfield h tc
  have T : TemperedAtInfinityOfSupercuspidal X := hT X X' d s σ η C hd (Or.inl tX) T'
  obtain ⟨TK, L⟩ := H T
  have AI : AllAutomorphicInduction C.le := hA X X' d s σ η C hd (Or.inl tX) T
  have BC : AllUnitaryCuspFormsHaveBaseChange C.le := hC X X' d s σ η C hd (Or.inl tX) T' AI
  refine ⟨TK, fun a ua => ?_⟩
  obtain ⟨A', uA', wA', iA', fA', aA'⟩ := L a ua
  obtain ⟨A'', uA'', wA''⟩ := exists_weakBaseChange_isobaric₂ BC A' uA'
  refine ⟨A'', uA'', ((BaseChangeAndInduction.Main.wOps k X h {a} 0 A' 0).2 wA').2.2.2.2.2 X' C.le A'' wA'',
    fun i => iA' (halfIntegralInfinityType_of_baseChange hI C hd (Or.inl tX) uA' uA'' wA'' i), fun w H => ?_,
    fun c x => al_of_weakBaseChange hI C hd (Or.inl tX) uA' uA'' wA'' (aA' c x)⟩
  rw [BaseChangeAndInduction.placeUnder_trans₂ h C.le w]
  exact fA' _ ((hL X X' d s σ η C hd tX AI BC A' A'' uA' uA'' wA'' w).2 H)
end
theorem unitaryFormsDescend_of_tower (hI : WeakBaseChangeInfinitesimalCharacter) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) {k X : Fld} (t : Tw k X) :
    ∀ [NumberField k] [IsCMField k] [NumberField X] (bk : Base k) (h : k ≤ X), UnitaryFormsDescend h := by
  induction t with
  | refl => intro _ _ _ bk h b ub; exact ⟨{b}, dn_refl b ub, fun c a => a⟩
  | step k' k'' d s σ η C t hd ih =>
    intro _ _ _ bk h
    exact unitaryFormsDescend_trans_cyclic hI hB hA hC hL bk C hd (ih bk (tw_le t))
theorem unitaryFormsBaseChange_of_tower (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) {k X : Fld} (t : Tw k X) :
    ∀ [NumberField k] [NumberField X] (tc : IsTotallyComplex k) (h : k ≤ X), UnitaryFormsBaseChange h := by
  induction t with
  | refl => exact fun tc h T => ⟨T, fun a ua => ⟨{a}, unit_one ua, weakBaseChange_refl₂ _, id, fun w H => by rwa [BaseChangeAndInduction.Ar.placeUnder_refl₄],
      fun c x => x⟩⟩
  | step k' k'' d s σ η C t hd ih =>
    intro _ _ tc h
    exact unitaryFormsBaseChange_trans_cyclic hI hT hA hC hL tc C hd (ih tc (tw_le t))
def CMFieldHalfIntegrality : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (ρ : CF k) (c : ℝ), ρ.f.Unitary → InfCharRealPartsCongruent c {ρ} →
  HalfIntegralInfinityType {ρ} ∧ ∀ v, HalfIntegralSupportExponents {ρ} v
theorem over_Mc {k M : Fld} [NumberField k] [IsCMField k] [NumberField M] (bs : CMFieldHalfIntegrality) {h : k ≤ M} (H : UnitaryFormsDescend h) (b : CF M)
    (ub : b.f.Unitary) {c : ℝ} (al : InfCharRealPartsCongruent c {b}) : HalfIntegralInfinityType {b} ∧ ∀ w, HalfIntegralSupportExponents {b} w := by
  obtain ⟨A, dA, aA⟩ := H b ub
  have key : ∀ ρ ∈ A, HalfIntegralInfinityType {ρ} ∧ ∀ v, HalfIntegralSupportExponents {ρ} v := fun ρ hρ => bs k ρ c (dA.u ρ hρ) (aligned_iff.1 (aA c al) ρ hρ)
  exact ⟨dA.i (halfIntegralInfinityType_iff_forall_mem.2 fun ρ h => (key ρ h).1), fun w => dA.f w (exponentCondition_iff.2 fun ρ h => (key ρ h).2 _)⟩
theorem hZ_of_single_real_part_class (bs : CMFieldHalfIntegrality) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx)
    {k K K₁ K₂ M : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField K₁]
    [NumberField K₂] [NumberField M] (bk : Base k) {s₁ σ₁ η₁ s₂ σ₂ η₂} (C₁ : CycExt K K₁ 2 s₁ σ₁ η₁)
    (C₂ : CycExt K₁ K₂ 2 s₂ σ₂ η₂) (tc₁ : IsTotallyComplex K₁) (t₂ : Tw K₂ M) (t : Tw k M)
    (π : CF K) (uπ : π.f.Unitary) {c : ℝ} (al : InfCharRealPartsCongruent c {π}) : HalfIntegralInfinityType {π} ∧ ∀ w, SplitIn C₁.le w → HalfIntegralSupportExponents {π} w := by
  have H := unitaryFormsDescend_of_tower hI hB hA hC hL t bk (tw_le t)
  have TM := temperedAtInfinityOfSupercuspidal_of_induction hB bk (descent_condition_of_unitaryFormsDescend H)
  have tc₂ : IsTotallyComplex K₂ := isTotallyComplex_of_subfield C₂.le tc₁
  obtain ⟨T₂, L⟩ := unitaryFormsBaseChange_of_tower hI hT hA hC hL t₂ tc₂ (tw_le t₂) TM
  have R₂ : ∀ a : CF K₂, a.f.Unitary → InfCharRealPartsCongruent c {a} → HalfIntegralInfinityType {a} ∧ ∀ u, HalfIntegralSupportExponents {a} u := fun a ua ra => by
    obtain ⟨A', uA', wA', iA', fA', aA'⟩ := L a ua
    have mem : ∀ m ∈ A', HalfIntegralInfinityType {m} ∧ ∀ w, HalfIntegralSupportExponents {m} w := fun m hm =>
      over_Mc bs H m (uA' m hm) (aligned_iff.1 (aA' c ra) m hm)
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
  have a₁ : InfCharRealPartsCongruent c A₁ := al_of_weakBaseChange hI C₁ p2 g₁ (unit_one uπ) u₁ w₁ al
  have a₂ : InfCharRealPartsCongruent c A₂ := al_of_weakBaseChange hI C₂ p2 g₂ u₁ u₂ w₂ a₁
  have z₂ : ∀ m ∈ A₂, HalfIntegralInfinityType {m} ∧ ∀ u, HalfIntegralSupportExponents {m} u := fun m hm => R₂ m (u₂ m hm) (aligned_iff.1 a₂ m hm)
  have z₁I : HalfIntegralInfinityType A₁ := halfIntegralInfinityType_of_baseChange hI C₂ p2 g₂ u₁ u₂ w₂ (halfIntegralInfinityType_iff_forall_mem.2 fun m hm => (z₂ m hm).1)
  have z₁F : ∀ u, HalfIntegralSupportExponents A₁ u := fun u => by
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₂.le u
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact (hL K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 tc₁ AI₂ BC₂ A₁ A₂ u₁ u₂ w₂ w).2 (exponentCondition_iff.2 fun m hm => (z₂ m hm).2 w)
  refine ⟨halfIntegralInfinityType_of_baseChange hI C₁ p2 g₁ (unit_one uπ) u₁ w₁ z₁I, fun w sp => ?_⟩
  obtain ⟨w', hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₁.le w
  obtain ⟨-, e, he⟩ := ((AutomorphicTensorProduct.places K K₁ 2 s₁ σ₁ η₁ C₁ p2 w).2.2.2.2.2.1 w' (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2.2.2 sp
  exact halfIntegralSupportExponents_descent x₁ he (z₁F w')
theorem corec (bs : CMFieldHalfIntegrality) (hF : FieldX) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx)
    (F K L : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (le₁ : F ≤ K) (le₂ : K ≤ L) (sol : SolStep F L)
    (π : CF K) (uπ : π.f.Unitary) {c : ℝ} (al : InfCharRealPartsCongruent c {π}) : HalfIntegralInfinityType {π} ∧ ∀ w, HalfIntegralSupportExponents {π} w := by
  have get : ∀ B : Finset (AutomorphicTensorProduct.Pl F), HalfIntegralInfinityType {π} ∧ ∀ w, und le₁ w ∈ B → HalfIntegralSupportExponents {π} w := fun B => by
    obtain ⟨k, K₁, K₂, M, _, _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, bk, tc, t₂, t, gal, sp₁, -⟩ :=
      hF F K L le₁ le₂ sol B
    have := hZ_of_single_real_part_class bs hI hT hB hA hC hL bk C₁ C₂ tc t₂ t π uπ al
    exact ⟨this.1, fun w hw => this.2 w (sp₁ w hw)⟩
  exact ⟨(get ∅).1, fun w => (get {und le₁ w}).2 w (Finset.mem_singleton_self _)⟩
theorem cmFieldHalfIntegrality_of_tempered (P : TemperedOfCongruentAtInfinity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (T : TemperedIffHalfIntegral) : CMFieldHalfIntegrality := fun k _ _ ρ c u al => by
  let π : UC k := ⟨ρ.1, ρ.2, u⟩
  obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
  have t : TotallyRealAndCMFunctoriality.Tempered π := P k (Or.inr inferInstance) π ⟨φ, fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨m, hm⟩ := al φ x (by rw [infinitesimalChar_singleton]; exact hx)
    obtain ⟨l, hl⟩ := al φ y (by rw [infinitesimalChar_singleton]; exact hy)
    exact ⟨m - l, by rw [hm, hl]; push_cast; ring⟩⟩
  have a : TotallyRealFunctoriality.TpA ρ.f := ⟨fun w ψ H a ha => by
      have e := (LocalHarmonicAnalysis.parR_iff ρ.f w ψ).1 H
      subst e
      exact t.2.1 w a ha, fun w ψ H a ha => by
      have e := (LocalHarmonicAnalysis.parC_jC_iff_eq ρ.f w ψ).1 H
      subst e
      exact t.2.2 w a ha⟩
  exact ⟨(T k ρ u).1.1 a, fun v => ((T k ρ u).2.2 v).1 ((((hs S).2 k ρ v u).2.1).2 (t.1 v))⟩
theorem sol (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (T : TemperedIffHalfIntegral)
    (H : ∀ (F K L : Fld) [NumberField F] [IsTotallyReal F] [NumberField K], F ≤ K → K ≤ L → SolStep F L →
      ∀ (π : CF K) (c : ℝ), π.f.Unitary → InfCharRealPartsCongruent c {π} → HalfIntegralInfinityType {π} ∧ ∀ w, HalfIntegralSupportExponents {π} w)
    (F K L : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h1 : F ≤ K) (h2 : K ≤ L) (st : SolStep F L)
    (π : UC K) (c : ℝ) (al : ∀ φ, ∀ z ∈ π.1.2.inf φ, ∃ m : ℤ, z.re = c + m) : TotallyRealAndCMFunctoriality.Tempered π := by
  have u : (TotallyRealFunctoriality.ofUnitaryCusp π).f.Unitary := π.2.2
  obtain ⟨hi, hf⟩ := H F K L h1 h2 st (TotallyRealFunctoriality.ofUnitaryCusp π) c u fun φ p hp => al φ p (by rw [infinitesimalChar_singleton] at hp; exact hp)
  obtain ⟨a, -, f⟩ := T K (TotallyRealFunctoriality.ofUnitaryCusp π) u
  have A := a.2 hi
  exact ⟨fun v => ((hs S).2 K (TotallyRealFunctoriality.ofUnitaryCusp π) v u).2.1.1 ((f v).2 (hf v)),
    fun w a ha => A.1 w _ ((LocalHarmonicAnalysis.parR_iff (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha,
    fun w a ha => A.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha⟩
end CyclicBaseChange.SolvableCase
