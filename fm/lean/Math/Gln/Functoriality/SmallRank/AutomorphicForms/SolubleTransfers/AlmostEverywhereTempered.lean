import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.RankinSelbergExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers
namespace AlmostEverywhereTempered
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction hiding Tw
open UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents (Lw InducedWithExponentControl temperedAtInfinityOfSupercuspidal_of_induction primeCyclicTower_induction_over_CM_base temperedDescentAndLifting_of_primeCyclicTower tw_le isTotallyComplex_of_subfield unit_one halfIntegralInfinityType_iff_forall_mem exponentCondition_iff halfIntegralInfinityType_of_baseChange halfIntegralSupportExponents_descent exists_weakBaseChange_isobaric₂ rk_le)
variable {k k' M : Fld} [NumberField k] [NumberField k'] [NumberField M]
theorem tempered_ae_of_mem {A : Isob k} {ρ : CF k} (m : ρ ∈ A) (T : CMBaseChange.IsTemperedAlmostEverywhere₃ A) : CMBaseChange.IsTemperedAlmostEverywhere₃ {ρ} := T.mono fun v hv =>
  ⟨fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hv.1 ρ m,
   fun α hα => hv.2 α (Multiset.mem_bind.2 ⟨ρ, m, by simpa [satI] using hα⟩)⟩
theorem tempered_ae_of_weakBaseChange (I : In) {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (T : CMBaseChange.IsTemperedAlmostEverywhere₃ A) (W : WBC h A A') : CMBaseChange.IsTemperedAlmostEverywhere₃ A' := by
  filter_upwards [AutomorphicTensorProduct.sph_ev I A', W, BaseChangeAndInduction.eventually_placeUnder (h := h) T] with u a c d
  refine ⟨a, fun α m => ?_⟩
  rw [c] at m
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m
  rw [norm_pow, d.2 β hβ, one_pow]
theorem eval_eulerPolynomial_eq_prod₄ (s : Multiset ℂ) (x : ℂ) : Polynomial.eval x (eulerPolynomial₂ s) = (s.map fun a => 1 - a * x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih =>
    have : eulerPolynomial₂ (a ::ₘ s) = (1 - Polynomial.C a * Polynomial.X) * eulerPolynomial₂ s := by simp [eulerPolynomial₂]
    rw [this, Polynomial.eval_mul, ih]
    simp
theorem tempered_ae_of_isWeakInduction (I : In) {h : k ≤ k'} {A : Isob k} {B : Isob k'} (u : AutomorphicTensorProduct.Unit A) (T : CMBaseChange.IsTemperedAlmostEverywhere₃ B) (W : IsWeakAutomorphicInduction h B A) :
    CMBaseChange.IsTemperedAlmostEverywhere₃ A := by
  refine DL.temperedAlmostEverywhere_of_norm_satake_le_one I u ?_
  filter_upwards [TotallyRealFunctoriality.isWeakInduction_iff_eulerPoly.1 W, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ h T] with v e t α hα
  by_cases a0 : α = 0
  · simp [a0]
  have ev := congrArg (Polynomial.eval α⁻¹) e
  have l : Polynomial.eval α⁻¹ (eulerPolynomial₂ (satI A v)) = 0 := by
    rw [eval_eulerPolynomial_eq_prod₄]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, hα, ?_⟩)
    simp [a0]
  rw [l, Polynomial.eval_prod] at ev
  obtain ⟨w, hw, z⟩ := Finset.prod_eq_zero_iff.1 ev.symm
  rw [Polynomial.expand_eval, eval_eulerPolynomial_eq_prod₄] at z
  obtain ⟨β, hβ, z⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 z)
  have nb := (t w hw).2 β hβ
  have e1 : β = α ^ fd h w := by
    have p0 : α ^ fd h w ≠ 0 := pow_ne_zero _ a0
    rw [inv_pow] at z
    field_simp at z
    linear_combination -z
  rw [e1, norm_pow] at nb
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (BaseChangeAndInduction.fd_pos h w).ne').1 nb).le
theorem tempered_of_spherical_of_halfIntegral_exponents (I : In) {π : CF k} {v : AutomorphicTensorProduct.Pl k} (u : π.f.Unitary) (s : SphI {π} v) (H : HalfIntegralSupportExponents {π} v) : CMBaseChange.Tp {π} v := by
  have s' := AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 s
  obtain ⟨-, -, -, -, -, -, -, -, -, G, -⟩ := I.glob k _ π.f v π.2
  obtain ⟨-, Z, eZ, eS⟩ := G s'
  have b := ((I.exp k _ π.f v π.2 u).1 s').1
  refine ⟨s, fun α m => ?_⟩
  rw [AutomorphicTensorProduct.isobaric_satake_singleton] at m
  have b' := b α m
  rw [eZ] at m
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨n, E⟩ := H (BaseChangeAndInduction.ch (nu _ z)) (by
    simp only [isobaricSupport, Multiset.singleton_bind]
    rw [eS]; exact Multiset.mem_map_of_mem _ hz)
  have re := AutomorphicTensorProduct.TensorLocalData.re_eq_of_hasCentralExponent_character E
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have nα : ‖((SymplecticTransfer.qv v : ℂ) ^ (-z))‖ = (SymplecticTransfer.qv v : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re, re]; congr 1; ring
  obtain ⟨b1, b2⟩ := b'
  rw [norm_inv, nα] at b2
  rw [nα] at b1
  have e1 : ((SymplecticTransfer.qv v : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = (SymplecticTransfer.qv v : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; congr 1; push_cast; ring
  have e2 : (((SymplecticTransfer.qv v : ℝ) ^ (-(n : ℝ) / 2))⁻¹) ^ 2 = (SymplecticTransfer.qv v : ℝ) ^ (n : ℝ) := by
    rw [inv_pow, e1, Real.rpow_neg q0.le, inv_inv]
  rw [e1] at b1
  rw [e2] at b2
  have c1 : -(n : ℝ) < 1 := (Real.rpow_lt_rpow_left_iff q1).1 (by rwa [Real.rpow_one])
  have c2 : (n : ℝ) < 1 := (Real.rpow_lt_rpow_left_iff q1).1 (by rwa [Real.rpow_one])
  have n0 : n = 0 := by
    have d1 : -n < 1 := by exact_mod_cast c1
    have d2 : n < 1 := by exact_mod_cast c2
    omega
  rw [nα, n0]; simp
section core
variable {K K₁ K₂ : Fld} [NumberField K] [NumberField K₁] [NumberField K₂]
theorem over_M [IsCMField k] (I : In) (hP : TemperedIffHalfIntegral) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (bk : Base k) {h : k ≤ M} (H : Lw h)
    (b : CF M) (ub : b.f.Unitary) (tb : CMBaseChange.IsTemperedAlmostEverywhere₃ {b}) : HalfIntegralInfinityType {b} ∧ ∀ w, HalfIntegralSupportExponents {b} w := by
  obtain ⟨A, dA⟩ := H b ub
  have T : CMBaseChange.IsTemperedAlmostEverywhere₃ A := tempered_ae_of_isWeakInduction I dA.u tb dA.w
  have tc : IsTotallyComplex k := CMBaseChange.isTotallyComplex_of_isCMField_le (le_refl k)
  have key : ∀ ρ ∈ A, HalfIntegralInfinityType {ρ} ∧ ∀ v, HalfIntegralSupportExponents {ρ} v := fun ρ hρ => by
    have uρ := dA.u ρ hρ
    have ts : ∀ᶠ v in cofinite, TensorProductLocalParameters.TpS ρ v := (tempered_ae_of_mem hρ T).mono fun v h => h
    obtain ⟨-, a, c⟩ := hP k ρ uρ
    exact ⟨(a tc).1 (i k bk ρ uρ ts), fun v => (c v).1 (f k bk ρ uρ ts v)⟩
  exact ⟨dA.i (halfIntegralInfinityType_iff_forall_mem.2 fun ρ h => (key ρ h).1), fun w => dA.f w (exponentCondition_iff.2 fun ρ h => (key ρ h).2 _)⟩
theorem tempered_fields_of_cyclic_steps [IsCMField k] (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (bk : Base k)
    {s₁ σ₁ η₁ s₂ σ₂ η₂} (C₁ : CycExt K K₁ 2 s₁ σ₁ η₁) (C₂ : CycExt K₁ K₂ 2 s₂ σ₂ η₂) (tc₁ : IsTotallyComplex K₁)
    (t₂ : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw K₂ M) (t : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw k M) : TemperedAtInfinityOfSupercuspidal K ∧ TemperedAtInfinityOfSupercuspidal K₁ ∧ TemperedAtInfinityOfSupercuspidal K₂ := by
  have H := primeCyclicTower_induction_over_CM_base hI hB hA hC hL t bk (tw_le t)
  have TM := temperedAtInfinityOfSupercuspidal_of_induction hB bk H
  have tc₂ : IsTotallyComplex K₂ := isTotallyComplex_of_subfield C₂.le tc₁
  obtain ⟨T₂, -⟩ := temperedDescentAndLifting_of_primeCyclicTower hI hT hA hC hL t₂ tc₂ (tw_le t₂) TM
  have T₁ : TemperedAtInfinityOfSupercuspidal K₁ := hT K₁ K₂ 2 s₂ σ₂ η₂ C₂ Nat.prime_two (Or.inl tc₁) T₂
  exact ⟨hT K K₁ 2 s₁ σ₁ η₁ C₁ Nat.prime_two (Or.inr ⟨rfl, tc₁⟩) T₁, T₁, T₂⟩
theorem main [IsCMField k] (I : In) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx)
    (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (bk : Base k) {s₁ σ₁ η₁ s₂ σ₂ η₂} (C₁ : CycExt K K₁ 2 s₁ σ₁ η₁)
    (C₂ : CycExt K₁ K₂ 2 s₂ σ₂ η₂) (tc₁ : IsTotallyComplex K₁) (t₂ : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw K₂ M) (t : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw k M)
    (π : CF K) (uπ : π.f.Unitary) (tπ : CMBaseChange.IsTemperedAlmostEverywhere₃ {π}) : ∀ w, SplitIn C₁.le w → HalfIntegralSupportExponents {π} w := by
  have H := primeCyclicTower_induction_over_CM_base hI hB hA hC hL t bk (tw_le t)
  have TM := temperedAtInfinityOfSupercuspidal_of_induction hB bk H
  have tc₂ : IsTotallyComplex K₂ := isTotallyComplex_of_subfield C₂.le tc₁
  obtain ⟨T₂, L⟩ := temperedDescentAndLifting_of_primeCyclicTower hI hT hA hC hL t₂ tc₂ (tw_le t₂) TM
  have R₂ : ∀ a : CF K₂, a.f.Unitary → CMBaseChange.IsTemperedAlmostEverywhere₃ {a} → ∀ u, HalfIntegralSupportExponents {a} u := fun a ua ta u => by
    obtain ⟨A', uA', wA', iA', fA'⟩ := L a ua
    have tA : CMBaseChange.IsTemperedAlmostEverywhere₃ A' := tempered_ae_of_weakBaseChange I ta wA'
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty (tw_le t₂) u
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact fA' w (exponentCondition_iff.2 fun m hm => (over_M I hP f i bk H m (uA' m hm) (tempered_ae_of_mem hm tA)).2 w)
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
  have t₁ : CMBaseChange.IsTemperedAlmostEverywhere₃ A₁ := tempered_ae_of_weakBaseChange I tπ w₁
  have tA₂ : CMBaseChange.IsTemperedAlmostEverywhere₃ A₂ := tempered_ae_of_weakBaseChange I t₁ w₂
  have z₂ : ∀ m ∈ A₂, ∀ u, HalfIntegralSupportExponents {m} u := fun m hm => R₂ m (u₂ m hm) (tempered_ae_of_mem hm tA₂)
  have z₁F : ∀ u, HalfIntegralSupportExponents A₁ u := fun u => by
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₂.le u
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact (hL K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 tc₁ AI₂ BC₂ A₁ A₂ u₁ u₂ w₂ w).2 (exponentCondition_iff.2 fun m hm => z₂ m hm w)
  intro w sp
  obtain ⟨w', hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₁.le w
  obtain ⟨-, e, he⟩ := ((AutomorphicTensorProduct.places K K₁ 2 s₁ σ₁ η₁ C₁ p2 w).2.2.2.2.2.1 w' (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2.2.2 sp
  exact halfIntegralSupportExponents_descent x₁ he (z₁F w')
end core
end AlmostEverywhereTempered
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction hiding Tw
theorem temperedOverAdmissible_of_descent_of_induction (hF : FieldX) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) :
    TemperedOverAdmissible := by
  rintro K _ ⟨F, L, _, tr, le₁, le₂, sol⟩
  haveI := tr
  obtain ⟨k, K₁, K₂, M, _, _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, bk, tc, t₂, t, -, -, -⟩ := hF F K L le₁ le₂ sol ∅
  exact (AlmostEverywhereTempered.tempered_fields_of_cyclic_steps hI hT hB hA hC hL bk C₁ C₂ tc t₂ t).1
theorem aCo (tm : TemperedOverAdmissible) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hT : TwF) : ComplexCyclicInductionAndBaseChange := by
  intro k k' _ _ d s σ η C hd adm g
  have adm' : Adm k' := (hT.1 1 k k' (PrimeCyclicTowerLe.step 0 k k k' d s σ η C (PrimeCyclicTowerLe.refl 0 k) hd)).2.2.2.2.2 inferInstance adm
  have AI : AllAutomorphicInduction C.le := hA k k' d s σ η C hd g (tm k adm)
  have BC : AllUnitaryCuspFormsHaveBaseChange C.le := hC k k' d s σ η C hd g (tm k' adm') AI
  exact ⟨AI, BC, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd AI BC⟩
theorem tpAll (hF : FieldX) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction) (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx)
    (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (I : AutomorphicTensorProduct.In) (hW : TwF) : TemperedAtSphericalPlaces₂ := by
  rintro K _ X ⟨F, L, _, tr, le₁, le₂, sol⟩ uX tX v sX
  haveI := tr
  have one : ∀ π ∈ X, CMBaseChange.Tp {π} v := fun π hπ => by
    obtain ⟨k, K₁, K₂, M, _, _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, bk, tc, t₂, t, -, sp₁, -⟩ :=
      hF F K L le₁ le₂ sol {und le₁ v}
    refine AlmostEverywhereTempered.tempered_of_spherical_of_halfIntegral_exponents I (uX π hπ) (fun ρ hρ => by rw [Multiset.mem_singleton.1 hρ]; exact sX π hπ) ?_
    exact AlmostEverywhereTempered.main I hP hI hT hB hA hC hL f i bk C₁ C₂ tc t₂ t π (uX π hπ) (AlmostEverywhereTempered.tempered_ae_of_mem hπ tX) v
      (sp₁ v (Finset.mem_singleton_self _))
  refine ⟨sX, fun α hα => ?_⟩
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 hα
  exact (one π hπ).2 α (by simpa [satI] using m)
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.TemperedWeakLiftSoluble
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction hiding Tw
open UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents (Lw InducedWithExponentControl temperedAtInfinityOfSupercuspidal_of_induction primeCyclicTower_induction_over_CM_base temperedDescentAndLifting_of_primeCyclicTower tw_le isTotallyComplex_of_subfield unit_one halfIntegralInfinityType_iff_forall_mem exponentCondition_iff halfIntegralInfinityType_of_baseChange halfIntegralSupportExponents_descent exists_weakBaseChange_isobaric₂ rk_le)
open SolubleTowers.AlmostEverywhereTempered (tempered_ae_of_mem tempered_ae_of_weakBaseChange over_M)
section core
variable {k M K K₁ K₂ : Fld} [NumberField k] [NumberField M] [NumberField K] [NumberField K₁] [NumberField K₂]
theorem main [IsCMField k] (I : In) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction)
    (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (bk : Base k) {s₁ σ₁ η₁ s₂ σ₂ η₂} (C₁ : CycExt K K₁ 2 s₁ σ₁ η₁)
    (C₂ : CycExt K₁ K₂ 2 s₂ σ₂ η₂) (tc₁ : IsTotallyComplex K₁) (t₂ : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw K₂ M) (t : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw k M)
    (π : CF K) (uπ : π.f.Unitary) (tπ : CMBaseChange.IsTemperedAlmostEverywhere₃ {π}) : HalfIntegralInfinityType {π} ∧ ∀ w, SplitIn C₁.le w → HalfIntegralSupportExponents {π} w := by
  have H := primeCyclicTower_induction_over_CM_base hI hB hA hC hL t bk (tw_le t)
  have TM := temperedAtInfinityOfSupercuspidal_of_induction hB bk H
  have tc₂ : IsTotallyComplex K₂ := isTotallyComplex_of_subfield C₂.le tc₁
  obtain ⟨T₂, L⟩ := temperedDescentAndLifting_of_primeCyclicTower hI hT hA hC hL t₂ tc₂ (tw_le t₂) TM
  have R₂ : ∀ a : CF K₂, a.f.Unitary → CMBaseChange.IsTemperedAlmostEverywhere₃ {a} → HalfIntegralInfinityType {a} ∧ ∀ u, HalfIntegralSupportExponents {a} u := fun a ua ta => by
    obtain ⟨A', uA', wA', iA', fA'⟩ := L a ua
    have tA : CMBaseChange.IsTemperedAlmostEverywhere₃ A' := tempered_ae_of_weakBaseChange I ta wA'
    have mem : ∀ m ∈ A', HalfIntegralInfinityType {m} ∧ ∀ w, HalfIntegralSupportExponents {m} w := fun m hm =>
      over_M I hP f i bk H m (uA' m hm) (tempered_ae_of_mem hm tA)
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
  have t₁ : CMBaseChange.IsTemperedAlmostEverywhere₃ A₁ := tempered_ae_of_weakBaseChange I tπ w₁
  have tA₂ : CMBaseChange.IsTemperedAlmostEverywhere₃ A₂ := tempered_ae_of_weakBaseChange I t₁ w₂
  have z₂ : ∀ m ∈ A₂, HalfIntegralInfinityType {m} ∧ ∀ u, HalfIntegralSupportExponents {m} u := fun m hm => R₂ m (u₂ m hm) (tempered_ae_of_mem hm tA₂)
  have z₁I : HalfIntegralInfinityType A₁ := halfIntegralInfinityType_of_baseChange hI C₂ p2 g₂ u₁ u₂ w₂ (halfIntegralInfinityType_iff_forall_mem.2 fun m hm => (z₂ m hm).1)
  have z₁F : ∀ u, HalfIntegralSupportExponents A₁ u := fun u => by
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₂.le u
    rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]
    exact (hL K₁ K₂ 2 s₂ σ₂ η₂ C₂ p2 tc₁ AI₂ BC₂ A₁ A₂ u₁ u₂ w₂ w).2 (exponentCondition_iff.2 fun m hm => (z₂ m hm).2 w)
  refine ⟨halfIntegralInfinityType_of_baseChange hI C₁ p2 g₁ (unit_one uπ) u₁ w₁ z₁I, fun w sp => ?_⟩
  obtain ⟨w', hw⟩ := BaseChangeAndInduction.placesOver_nonempty C₁.le w
  obtain ⟨-, e, he⟩ := ((AutomorphicTensorProduct.places K K₁ 2 s₁ σ₁ η₁ C₁ p2 w).2.2.2.2.2.1 w' (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2.2.2 sp
  exact halfIntegralSupportExponents_descent x₁ he (z₁F w')
end core
theorem core (I : In) (hF : FieldX) (hP : TemperedIffHalfIntegral) (hI : WeakBaseChangeInfinitesimalCharacter) (hT : TemperedCyclicDescent) (hB : TemperedFromInduction) (hA : AIo) (hC : BaseChangeOfAutomorphicInduction)
    (hL : UnitaryConverseTheorem.SolubleBaseChangeInduction.LocEx) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) (K : Fld) [NumberField K] (ad : SolubleTowers.Adm K)
    (π : CF K) (uπ : π.f.Unitary) (tπ : CMBaseChange.IsTemperedAlmostEverywhere₃ {π}) : HalfIntegralInfinityType {π} ∧ ∀ w, HalfIntegralSupportExponents {π} w := by
  obtain ⟨F, L, _, tr, le₁, le₂, sol⟩ := ad
  have := tr
  have get : ∀ B : Finset (AutomorphicTensorProduct.Pl F), HalfIntegralInfinityType {π} ∧ ∀ w, und le₁ w ∈ B → HalfIntegralSupportExponents {π} w := fun B => by
    obtain ⟨k, K₁, K₂, M, _, _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, bk, tc, t₂, t, gal, sp₁, -⟩ :=
      hF F K L le₁ le₂ sol B
    have := main I hP hI hT hB hA hC hL f i bk C₁ C₂ tc t₂ t π uπ tπ
    exact ⟨this.1, fun w hw => this.2 w (sp₁ w hw)⟩
  exact ⟨(get ∅).1, fun w => (get {und le₁ w}).2 w (Finset.mem_singleton_self _)⟩
theorem sol (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (T : TemperedIffHalfIntegral) {K : Fld} [NumberField K] (π : UC K)
    (H : HalfIntegralInfinityType {TotallyRealFunctoriality.ofUnitaryCusp π} ∧ ∀ w, HalfIntegralSupportExponents {TotallyRealFunctoriality.ofUnitaryCusp π} w) : TotallyRealAndCMFunctoriality.Tempered π := by
  have u : (TotallyRealFunctoriality.ofUnitaryCusp π).f.Unitary := π.2.2
  obtain ⟨hi, hf⟩ := H
  obtain ⟨a, -, f⟩ := T K (TotallyRealFunctoriality.ofUnitaryCusp π) u
  have A := a.2 hi
  exact ⟨fun v => ((hs S).2 K (TotallyRealFunctoriality.ofUnitaryCusp π) v u).2.1.1 ((f v).2 (hf v)),
    fun w a ha => A.1 w _ ((LocalHarmonicAnalysis.parR_iff (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha,
    fun w a ha => A.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha⟩
end CyclicBaseChange.TemperedWeakLiftSoluble
end
end
