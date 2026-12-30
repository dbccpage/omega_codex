import Gln.Functoriality.AdmissibleClasses.IteratedClass.SolubleImage
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactCyclicLifts
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.D.SolubleImageMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
section
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.t3s
open SolubleTowers.N.ExactTensorProducts (rs rf rt weilSystem_eq_localChar_of_isMaximal weilSystem_eq_zero_of_not_isMaximal)
variable {k K : Fld} [NumberField k] [NumberField K]
variable (I : AutomorphicTensorProduct.In) (h : SupercuspidalCorrespondenceExists) (hR : SpanningFamilyReciprocity)
include I h hR
theorem gen (b : SpF k) {P : Ideal Zb} (hP : P.IsMaximal) {X : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real X (RR F)) :
    wI (PolarisedDeformation.pt k P hP) X = RR F P := by
  have m : ((sP X P hP, RR F P) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ Fam k P hP := ⟨X, F, R, rfl⟩
  have r := hR (PolarisedDeformation.pt k P hP) (psi _) (Fam k P hP) (M.pg I k P hP) (b P hP) _ (Sp.base _ m)
  exact (isobaricChar_eq_sum_bind_support h (PolarisedDeformation.pt k P hP) X).trans r.2.symm
theorem localParameter_weakTensor_eq_mul (t : TPw k) (b : SpF k) {P : Ideal Zb} (hP : P.IsMaximal) {Z Ag C : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real Ag (RR F))
    (W : IsWeakTensorProduct₂ Ag Z C) : wI (PolarisedDeformation.pt k P hP) C = RR F P * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (b P hP) (ic C)
    ((gen I h hR b hP R) ▸ iso.isWeilChar_mul_of_properties galA (ic Ag) (ic Z)) fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨D, uD, WD⟩ := t Ag A' R.1 R'.1 (sat_norm I R)
  obtain ⟨F'', eF⟩ := pg.ex_mul M.mm F F'
  have RD := real_of_wTen R R' uD WD eF
  have gD' := gen I h hR b hP RD
  have gA := gen I h hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI C v) (satI A' v) = tens (satI Z v) (satI D v) := by
    filter_upwards [W, WD] with v a c
    rw [a, c, ← tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gD', eF P hP, gA] at key
  convert key using 2 <;> ring
theorem local_parameter_mul_of_weak_tensor (t : TPw k) (b : SpF k) {P : Ideal Zb} (hP : P.IsMaximal) {X Z Bf : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z Bf) :
    wI (PolarisedDeformation.pt k P hP) Bf = wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (b P hP) (ic Bf) (iso.isWeilChar_mul_of_properties galA (ic X) (ic Z))
    fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨C, -, WC⟩ := t A' Z R'.1 uZ (sat_norm I R')
  have gC := localParameter_weakTensor_eq_mul I h hR t b hP R' WC
  have gA := gen I h hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI Bf v) (satI A' v) = tens (satI X v) (satI C v) := by
    filter_upwards [W, WC] with v a c
    rw [a, c, tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gC, gA] at key
  convert key using 2 <;> ring
open CharacterInduction
theorem testElement (b : SpF k) (v : AutomorphicTensorProduct.Pl k) :
    SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := by
  have t : SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} :=
    fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair galA (M.pg I k _ _) (b _ _) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (gen I h hR b _ R).symm.trans (wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem automorphic_induction_at_place_of_weak (b : SpF k) (b' : SpF K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A') (v : AutomorphicTensorProduct.Pl k)
    {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction l A' A) : AIv l A' A v := by
  refine localInduction_of_baseChange_restriction ⟨h, I, galA, M.gb⟩ (testElement I h hR b v) ?_ uA' uA W
  rintro _ ⟨T, F, R, rfl⟩
  obtain ⟨T', u', b₁⟩ := bc T R.1
  obtain ⟨F', e⟩ := tg.res_F M.mr l F
  refine ⟨T, T', R.1, u', b₁, rfl, fun w m => (baseChangeAtPlace_iff h rt m (ptV K w).max (pt_v w) T T').1 ?_⟩
  rw [BaseChangeAtPlace, gen I h hR b' _ (realises_restrict_of_weakBaseChange l b₁ u' R e), gen I h hR b _ R, e]
theorem xbc (b : SpF k) (b' : SpF K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A')
    (ai : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ C, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction l B C) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC l A A') : IsExactBaseChange₂ K A A' := by
  refine ⟨uA', funext fun P => ?_⟩
  by_cases hP : P.IsMaximal
  · have m : (PolarisedDeformation.pt K P hP).v ∈ ov l (PolarisedDeformation.pt k P hP).v := AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP l)
    have q := (baseChangeAtPlace_iff h rt m hP rfl A A').2 (localBaseChange_of_induction ⟨h, I, galA, M.gb⟩ m (testElement I h hR b' _)
      (by rintro _ ⟨T, F, R, rfl⟩; exact ⟨T, R.1, rfl⟩) (fun B uB => by
        obtain ⟨C, uC, wC⟩ := ai B uB
        exact ⟨C, uC, wC, automorphic_induction_at_place_of_weak I h hR b b' l bc _ uB uC wC⟩) uA uA' W)
    rw [CharacterSystemRestriction, weilSystem_eq_localChar_of_isMaximal A hP, weilSystem_eq_localChar_of_isMaximal A' hP]
    exact q
  · rw [CharacterSystemRestriction, weilSystem_eq_zero_of_not_isMaximal A hP, weilSystem_eq_zero_of_not_isMaximal A' hP, tg.restrictChar_zero]
theorem t3 (t : TPw k) (b : SpF k) {X Y B : Isob k} (uY : AutomorphicTensorProduct.Unit Y) (W : IsWeakTensorProduct₂ X Y B) : wS B = wS X * wS Y := by
  refine funext fun P => ?_
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, weilSystem_eq_localChar_of_isMaximal B hP, weilSystem_eq_localChar_of_isMaximal X hP, weilSystem_eq_localChar_of_isMaximal Y hP]
    exact local_parameter_mul_of_weak_tensor I h hR t b hP uY W
  · rw [Pi.mul_apply, weilSystem_eq_zero_of_not_isMaximal B hP, weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
end
end AdmissibleClasses.D.SolubleImageMatching
namespace AdmissibleClasses.D
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N SolubleImageMatching
theorem tP2 : Q.ExactLiftsOfWeakTensor := by
  intro ac up tp ar
  have I := SolubleTowers.M.I
  have Z := SolubleTowers.M.Z
  have hR := recSp Z
  have sp : ∀ (k : Fld) [NumberField k], Q.IsIterationField k → SpF k := fun k _ g => span I SolubleTowers.art SolubleTowers.xH SolubleTowers.GlobalizingLocalExtensions.globL fun n ρ => ar k n ρ g
  refine ⟨sp, fun k _ g => xv I Z hR (sp k g), fun k _ g X Y B uX uY W => t3 I Z hR (tp k g) (sp k g) uY W,
    fun k _ g X Y uX uY tX => ?_, ?_⟩
  · obtain ⟨B, uB, W⟩ := tp k g X Y uX uY tX
    exact ⟨B, uB, t3 I Z hR (tp k g) (sp k g) uY W⟩
  · intro k k' _ _ d s σ η C hd b A A' uA uA'
    have b' : Q.IsIterationField k' := up k k' 1 b (PrimeCyclicTowerLe.step 0 k k k' d s σ η C (.refl 0 k) hd)
    obtain ⟨ai, bc, -⟩ := ac k k' d s σ η C hd trivial
    have x : ∀ {A : Isob k} {A' : Isob k'}, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → IsExactBaseChange₂ k' A A' := fun u u' w =>
      xbc I Z hR (sp k b) (sp k' b') C.le (At.exists_unitary_weakBaseChange I C.le bc) (fun B uB => by
        obtain ⟨X, a, c, -⟩ := InductionAlongTowers.hasAutomorphicInduction_of_unitary C.le ai B uB
        exact ⟨X, a, c⟩) u u' w
    refine ⟨x uA uA', fun w => ⟨uA, ?_⟩⟩
    obtain ⟨hb, ht⟩ := ((I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').2.1).1 w
    exact ExactTensorProducts.characterSystem_eq_induced_of_twist_eq SolubleTowers.M.ws C hd (x uA (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d uA') hb).2 ht
end AdmissibleClasses.D
