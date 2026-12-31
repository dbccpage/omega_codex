import Gln.Functoriality.AdmissibleClasses.IteratedClass.Defs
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
variable {k K : Fld} [NumberField k] [NumberField K]
theorem liftingStep_refl (h : k ≤ k) {N : ℕ} (N0 : 0 < N) : Q.IsPrimitiveLiftingStep h N := by
  refine ⟨⟨h, N0, PUnit, inferInstance, 1, fun g => ⟨fun _ => g.2, fun _ => rfl⟩, fun g => ⟨rfl, .inl rfl⟩⟩,
    fun B u => ⟨B, u, TotallyRealFunctoriality.isWeakInduction_iff_eulerPoly.2 (.of_forall fun v => ?_)⟩, fun A u => ⟨A, u, fun w _ s => ?_⟩⟩
  · rw [show ov h v = {v} from BaseChangeAndInduction.LocalBaseChange₃.placesOver_refl₄ v, Finset.prod_singleton, show fd h v = 1 from BaseChangeAndInduction.LocalBaseChange₃.fd_refl v, Polynomial.expand_one]
  · have e : und h w = w := BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅ w
    rw [e] at s ⊢
    have : fd h w = 1 := BaseChangeAndInduction.LocalBaseChange₃.fd_refl w
    simp [s, this]
theorem liftingStep_of_cyclic_prime (I : In) (hA : Q.ACa) {d s σ η} (C : CycExt k K d s σ η) (hd : d.Prime) : Q.IsPrimitiveLiftingStep C.le d := by
  haveI : Fact d.Prime := ⟨hd⟩
  obtain ⟨ai, bc, -⟩ := hA k K d s σ η C hd trivial
  obtain ⟨ξ, hξ, -⟩ := C.hom
  refine ⟨⟨C.le, hd.pos, _, _, ξ, hξ, fun g => ⟨SolubleTowers.ImaginaryQuadraticFields.mz _, ?_⟩⟩, fun B u => ?_, fun A u => ?_⟩
  · by_cases e : ξ g = 1
    · exact .inl e
    · exact .inr (by rw [orderOf_eq_prime (SolubleTowers.ImaginaryQuadraticFields.mz _) e]; exact hd)
  · obtain ⟨A, uA, w, -⟩ := TotallyRealFunctoriality.hasAutomorphicInduction_of_unitary₂ ai B u
    exact ⟨A, uA, w⟩
  · obtain ⟨A', u', W⟩ := UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.exists_weakBaseChange_isobaric₂ bc A u
    exact ⟨A', u', fun w _ s => (SolubleTowers.wXb I k K d _ σ η C hd A A' w u u' W).1 s⟩
theorem cyclicStepReduction_holds (I : In) : Q.CyclicStepReduction := by
  intro hA k K _ _ d s σ η C hd
  refine ⟨C.le, fun X k' K' _ _ h _ e e' => ?_⟩
  have hk : k ≤ k' := e ▸ le_sup_left
  have eK : K' = k' ⊔ K := by
    rw [e, e']
    exact le_antisymm (sup_le le_sup_right (le_sup_right.trans le_sup_left))
      (sup_le (sup_le (C.le.trans le_sup_left) le_sup_right) le_sup_left)
  rcases SolubleTowers.cmp k K d s σ η C hd k' K' hk eK with c | ⟨t, τ, -, D⟩
  · obtain rfl : K' = k' := eK.trans (sup_eq_left.2 c)
    exact liftingStep_refl h hd.pos
  · exact liftingStep_of_cyclic_prime I hA D hd
theorem baseChange_tower_aux (I : In) (h : Q.ACa) (hI : Q.InfAForAllFields) {n : ℕ} {k K : Fld} (t : PrimeCyclicTowerLe n k K) :
    ∀ [NumberField k] [NumberField K] (hle : k ≤ K) (A : Isob k),
    ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl hle))) ∧
      ∀ w, SphI A (und hle w) → SphI A' w ∧ satI A' w = (satI A (und hle w)).map (· ^ fd hle w) := by
  have hN := SolubleTowers.nonunitary_sums_cyclic_lifts I (SolubleTowers.wXa I) (SolubleTowers.wXb I)
  induction t with
  | refl n k =>
    intro _ _ hle A
    have e : ∀ w, und hle w = w := fun w => BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅ w
    refine ⟨A, rfl, fun u => ⟨u, le_rfl, fun φ => ?_⟩, fun w s => ?_⟩
    · congr 1
    · rw [e] at s ⊢
      have : fd hle w = 1 := BaseChangeAndInduction.LocalBaseChange₃.fd_refl w
      simp [s, this]
  | step n k₀ k' k'' d s σ η C t hp ih =>
    intro _ _ hle A
    have h1 := SolubleTowers.NonUnitaryCyclicLifts.twLe t
    obtain ⟨A1, r1, u1, e1⟩ := ih h1 A
    obtain ⟨-, bc, -⟩ := h k' k'' d s σ η C hp trivial
    obtain ⟨A2, r2, u2, e2⟩ := SolubleTowers.NonUnitaryCyclicLifts.one hN C hp bc A1
    refine ⟨A2, r2.trans r1, fun uA => ?_, fun w hw => ?_⟩
    · obtain ⟨uA1, c1, i1⟩ := u1 uA
      obtain ⟨uA2, c2⟩ := u2 uA1
      have W : WBC C.le A1 A2 := by
        filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := C.le) (sph_ev I A1)] with w s using (e2 w s).2
      refine ⟨uA2, c1.trans c2, fun φ => ?_⟩
      rw [(hI k' k'' d s σ η C hp trivial A1 A2 uA1 uA2).1 W φ, i1]
      rfl
    · have sp := (AutomorphicTensorProduct.splitF k₀ k' k'' h1 C.le).1 w
      have hw' : SphI A (und h1 (und C.le w)) := sp.1 ▸ hw
      obtain ⟨a, b⟩ := e1 _ hw'
      obtain ⟨c, d'⟩ := e2 w a
      refine ⟨c, ?_⟩
      have s1 : und hle w = und h1 (und C.le w) := sp.1
      have s2 : fd hle w = fd h1 (und C.le w) * fd C.le w := sp.2
      rw [d', b, Multiset.map_map, s1, s2]
      exact Multiset.map_congr rfl fun x _ => (pow_mul x _ _).symm
theorem towerBaseChangeReduction_holds (I : In) : Q.TowerBaseChangeReduction := fun h hI n k K _ _ hle t A => baseChange_tower_aux I h hI t hle A
theorem exact_base_change_spherical_of_supercuspidal (I : In) (Z : SupercuspidalCorrespondenceExists) : Q.ExactBaseChangeSpherical := fun k K _ _ h A A' u x w s => SolubleTowers.MixedArtinSystems.spherical_and_satake_baseChange I Z h u x.1 x.2 w s
end AdmissibleClasses.T
