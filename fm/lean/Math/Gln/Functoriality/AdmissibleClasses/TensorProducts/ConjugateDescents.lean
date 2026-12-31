import Gln.Functoriality.AdmissibleClasses.IteratedClass.Towers
import Gln.Functoriality.AdmissibleClasses.TensorProducts.CyclicSteps
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.T
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe)
open SolubleTowers SolubleTowers.N SolubleTowers.UnitaryNormalization BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
variable {K M : Fld} [NumberField K] [NumberField M]
theorem baseChange_of_isobaric_sums (h : K ≤ M) (bc : BCx K M) (A : Isob K) : ∃ A' : Isob M, wS A' = CharacterSystemRestriction M (wS A) ∧ WBC h A A' ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w) := by
  have I := SolubleTowers.M.I
  have W := SolubleTowers.M.ws
  choose B xB' using fun ρ : CF K => bc {U ρ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
  have wB := fun ρ => (xB' ρ).2
  have xB := fun ρ => (SolubleTowers.M.xw K M h {U ρ} (B ρ)).2.1 (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ) (xB' ρ)
  have sB := fun ρ => exact_base_change_spherical_of_supercuspidal I SolubleTowers.M.Z K M h {U ρ} (B ρ) (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ) (xB' ρ)
  refine ⟨sumTwistedBaseChange B A, wS_cqA_eq_ResS W h B A (fun ρ _ => wB ρ), TotallyRealFunctoriality.T3.weakBaseChange_sumTwistedBaseChange I h (fun ρ _ => xB ρ), fun w hw => ?_⟩
  have X : ∀ ρ ∈ A, SphI (B ρ) w ∧ satI (B ρ) w = (satI {U ρ} (und h w)).map (· ^ fd h w) := fun ρ m =>
    sB ρ w (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m))
  refine ⟨fun π m => ?_, ?_⟩
  · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := AutomorphicTensorProduct.exists_of_mem_sumTwistedBaseChange m
    exact AutomorphicTensorProduct.Sl.sph_abs _ ((X ρ mρ).1 ξ mξ)
  · rw [sumTwistedBaseChange, AutomorphicTensorProduct.isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun ρ m => ?_
    have := NonUnitaryCyclicLifts.bc1 I h (U ρ) (yy ρ) w (X ρ m).1 (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m)) (X ρ m).2
    rwa [absTwist_unitaryPart, AutomorphicTensorProduct.isobaric_satake_singleton] at this
theorem baseChange_members_conjugate (I : AutomorphicTensorProduct.In) (W : WsA) (xw : ExactLiftsAreWeakLifts) (h : K ≤ M) (st : GalOver K M) (tr : Q.Tr K M) {z : CF K}
    (uz : AutomorphicTensorProduct.Unit ({z} : Isob K)) {B : Isob M} (uB : AutomorphicTensorProduct.Unit B) (w : WBC h {z} B) {b b' : CF M} (m : b ∈ B) (m' : b' ∈ B) :
    ∃ (s : G) (σ : M ≃+* M), s ∈ Gal K ∧ (∀ a : M, (σ a : Qb) = s a) ∧ ({b'} : Isob M) = cjI σ {b} := by
  have ub : AutomorphicTensorProduct.Unit ({b} : Isob M) := fun π e => by rw [Multiset.mem_singleton.1 e]; exact uB b m
  obtain ⟨C, xa⟩ := tr.1 {b} ub
  have wa := (xw K M h C {b}).1 ub xa
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem (mem_weakInduction_of_mem_baseChange I h uz ub uB xa.1 w wa m)
  have uC' : AutomorphicTensorProduct.Unit C' := fun π e => xa.1 π (Multiset.mem_cons_of_mem e)
  obtain ⟨D, xd⟩ := tr.2 _ xa.1
  have wd := (xw K M h _ D).2.1 xa.1 xd
  obtain ⟨D', xd'⟩ := tr.2 _ uC'
  have wd' := (xw K M h C' D').2.1 uC' xd'
  have ws : WBC h (z ::ₘ C') (B + D') := by
    rw [← Multiset.singleton_add]
    exact ((I.wops K M h {z} C' B D').2 w).1 wd'
  have eD : D = B + D' := I.smo M _ _ xd.1 (SystemsFieldPairs.unit_add uB xd'.1) (by
    filter_upwards [wd, ws] with x p q
    rw [p, q])
  obtain ⟨E, e1, e2⟩ := conj_sum W st b
  have eE : D = E := SystemsFieldPairs.isobaric_eq_of_weilSystem_eq I W (xd.2.trans (by rw [xa.2, e1]))
  have : b' ∈ E := by
    rw [← eE, eD]
    exact Multiset.mem_add.2 (Or.inl m')
  exact e2 b' this
theorem baseChange_conjugate_and_finite_descents (h : K ≤ M) (st : GalOver K M) (tr : Q.Tr K M) :
    (∀ (z : CF K) (Y : Isob M), WBC h {z} Y → ∀ y ∈ Y, ∀ y' ∈ Y, ∃ (s : G) (σ : M ≃+* M), s ∈ Gal K ∧ (∀ a : M, (σ a : Qb) = s a) ∧
      ({y} : Isob M) = cjI σ {y'}) ∧ ∀ Y : Isob M, {X : Isob K | WBC h X Y}.Finite := by
  have I := SolubleTowers.M.I
  have W := SolubleTowers.M.ws
  have xw := SolubleTowers.M.xw
  have L : ∀ ρ : CF K, ∃ B : Isob M, AutomorphicTensorProduct.Unit B ∧ WBC h {U ρ} B := fun ρ =>
    let ⟨B, x⟩ := tr.2 {U ρ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ); ⟨B, x.1, (xw K M h {U ρ} B).2.1 (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ) x⟩
  choose Bρ uB wB using L
  have cq : ∀ (X : Isob K) (Y : Isob M), WBC h X Y → Y = sumTwistedBaseChange Bρ X := fun X Y w => AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I M _ _ (by
    filter_upwards [w, AutomorphicTensorProduct.wbc_sumTwistedBaseChange I h wB X] with x p q
    rw [p, q])
  refine ⟨fun z Y w y my y' my' => ?_, fun Y => ?_⟩
  · have e : Y = twA (yy z) (Bρ z) := by
      rw [cq {z} Y w]; simp [sumTwistedBaseChange]
    subst e
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 my
    obtain ⟨b', mb', rfl⟩ := Multiset.mem_map.1 my'
    obtain ⟨s, σ, hs, hσ, e⟩ := baseChange_members_conjugate I W xw h st tr (NonUnitaryCyclicLifts.unitary_unitaryNormalization z) (uB z) (wB z) mb' mb
    refine ⟨s, σ, hs, hσ, ?_⟩
    have e' : b = cf (b'.f.cj σ) b'.2 := by simpa [BaseChangeAndInduction.cjI] using e
    rw [BaseChangeAndInduction.cjI, Multiset.map_singleton, e']
    exact congrArg (fun c => ({cf c b'.2} : Isob M)) (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.cusp_conj_twAbs _ _ _).symm
  · have L' : ∀ ξ : CF M, ∃ C : Isob K, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction h {U ξ} C := fun ξ =>
      let ⟨C, x⟩ := tr.1 {U ξ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ); ⟨C, x.1, (xw K M h C {U ξ}).1 (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ) x⟩
    choose Cξ uC wC using L'
    let S : Isob K := Y.bind fun y => twA (yy y) (Cξ y)
    have mS : ∀ X : Isob K, WBC h X Y → ∀ z ∈ X, z ∈ S := fun X w z mz => by
      have e := cq X Y w
      have rk : rank (Bρ z) = rank ({U z} : Isob K) := BaseChangeAndInduction.rank_eq_of_weakBaseChange I.glob (wB z)
      have ne : Bρ z ≠ 0 := fun e0 => by
        rw [e0] at rk
        have p : 0 < (U z).rk := (U z).2
        simp [rank] at rk
        omega
      obtain ⟨b, mb⟩ := Multiset.exists_mem_of_ne_zero ne
      have ub : b.f.Unitary := uB z b mb
      have my : twF (yy z) b ∈ Y := by
        rw [e]
        exact Multiset.mem_bind.2 ⟨z, mz, Multiset.mem_map_of_mem _ mb⟩
      have c1 : U (twF (yy z) b) = b := U_twF _ _ ub
      have c2 : yy (twF (yy z) b) = yy z := exponent_absTwist_unitary _ _ ub
      have wc := wC (twF (yy z) b)
      rw [c1] at wc
      have uc := uC (twF (yy z) b)
      have ub1 : AutomorphicTensorProduct.Unit ({b} : Isob M) := fun π e => by rw [Multiset.mem_singleton.1 e]; exact ub
      have mc : U z ∈ Cξ (twF (yy z) b) := mem_weakInduction_of_mem_baseChange I h (NonUnitaryCyclicLifts.unitary_unitaryNormalization z) ub1 (uB z) uc (wB z) wc mb
      refine Multiset.mem_bind.2 ⟨_, my, ?_⟩
      rw [c2, ← absTwist_unitaryPart z]
      rw [absTwist_unitaryPart z]
      have := Multiset.mem_map_of_mem (twF (yy z)) mc
      rwa [absTwist_unitaryPart] at this
    let T : Isob K := rank Y • S
    refine (Multiset.powerset T).toFinset.finite_toSet.subset fun X w => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
    refine Multiset.le_iff_count.2 fun x => ?_
    by_cases mx : x ∈ X
    · have c1 : 1 ≤ S.count x := Multiset.one_le_count_iff_mem.2 (mS X w x mx)
      have c2 : X.count x ≤ rank Y := by
        have r : rank Y = rank X := BaseChangeAndInduction.rank_eq_of_weakBaseChange I.glob w
        rw [r]
        exact (Multiset.count_le_card _ _).trans (card_le_rank X)
      simp only [T, Multiset.count_nsmul]
      nlinarith
    · rw [Multiset.count_eq_zero_of_notMem mx]
      exact Nat.zero_le _
end AdmissibleClasses.T
