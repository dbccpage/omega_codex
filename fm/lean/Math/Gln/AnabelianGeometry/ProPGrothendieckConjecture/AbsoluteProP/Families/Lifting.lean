import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open IntermediateField

theorem exists_continuous_factor_of_ker_le₃ {G E F : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group E] [TopologicalSpace E] [T2Space E] [Group F] [TopologicalSpace F]
    (j : G →* E) (r : G →* F) (jc : Continuous j) (js : Function.Surjective j) (rc : Continuous r) (h : j.ker ≤ r.ker) : ∃ q : E →* F, Continuous q ∧ ∀ s, q (j s) = r s := by
  have k := j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv js) ⟨r, h⟩
  exact ⟨_, (jc.isClosedMap.isQuotientMap jc js).continuous_iff.2 (rc.congr fun s => (k s).symm), k⟩

theorem family_lifting_holds : HyperbolicCurveGaloisComparison := by
  rintro p _ K Ω E _ _ _ _ _ _ L _ _ _ _ j - ⟨⟨C, ⟨-, -, hb, ha, -⟩, hk⟩, jc, js, -⟩ e
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsAlgClosure L Ω := ⟨inferInstance, ha⟩
  have : IsGalois L Ω := {}
  have : ProPGrothendieck.MeasureValuedCocycles.Pf (Ω ≃ₐ[L] Ω) := {}
  let _ : Algebra K (Qb p) := e.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] K (Qb p) := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  have : Algebra.IsAlgebraic K (Qb p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  let ι : Qb p →ₐ[K] Ω := IsAlgClosed.lift
  have i1 : ∀ c, ι (e c) = algebraMap K Ω c := ι.commutes
  have i2 : ∀ x, x ∈ Set.range ι.toRingHom ↔ IsAlgebraic K x := fun x => by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨z, rfl⟩
      exact (Algebra.IsAlgebraic.isAlgebraic z).algHom ι
    · let _ : Algebra (Qb p) Ω := ι.toRingHom.toAlgebra
      have : IsScalarTower K (Qb p) Ω := IsScalarTower.of_algebraMap_eq fun c => (i1 c).symm
      exact minpoly.mem_range_of_degree_eq_one (Qb p) x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (h.tower_top (Qb p)).isIntegral))
  obtain ⟨r, rc, hr⟩ := ProPGrothendieck.CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := L) ι.toRingHom fun c => ⟨algebraMap K L (algebraMap _ K c), by
    rw [← e.commutes]
    exact (i1 _).symm⟩
  have rk : ∀ s, r s = 1 ↔ s ∈ Ge L := fun s => ⟨fun h => (_root_.mem_fixingSubgroup_iff _).2 fun y m => by
    obtain ⟨z, rfl⟩ := (i2 y).2 m
    exact (hr s z).symm.trans (by rw [h]; rfl), fun h => AlgEquiv.ext fun z => ι.toRingHom.injective ((hr s z).trans ((_root_.mem_fixingSubgroup_iff _).1 h _ ((i2 _).1 ⟨z, rfl⟩)))⟩
  obtain ⟨q, qc, hq⟩ := exists_continuous_factor_of_ker_le₃ j r jc js rc fun s h => (rk s).2 (Subgroup.map_subtype_le _ (hk.le h))
  refine ⟨js.compactSpace jc, ?_, ?_, ι.toRingHom, q, qc, i2, i1, fun s z => by rw [hq, hr], ?_, le_antisymm ?_ fun g hg => ?_⟩
  · obtain ⟨F, _, _, _, φ, -, φk⟩ := ProPGrothendieck.CuspidalExtension.exists_profinite_quotient_ker_eq j.ker inferInstance (isClosed_eq jc continuous_const)
    obtain ⟨f, fc, hf⟩ := exists_continuous_factor_of_ker_le₃ j φ.toMonoidHom jc js φ.continuous φk.ge
    exact ⟨isTotallyDisconnected_of_image fc.continuousOn ((injective_iff_map_eq_one f).2 (js.forall.2 fun s h => φk.le ((hf s).symm.trans h)))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  · have : FiniteDimensional ℚ_[p] e.fieldRange := (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional
    exact e.fieldRange.fixingSubgroup_isOpen
  · refine Subgroup.ext (js.forall.2 fun s => ⟨fun h => ⟨s, (rk s).1 ((hq s).symm.trans h), rfl⟩, ?_⟩)
    rintro ⟨t, ht, h⟩
    rw [← h]
    exact (hq t).trans ((rk t).2 ht)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨s, rfl⟩ := js y
    refine (_root_.mem_fixingSubgroup_iff _).2 ?_
    rintro _ ⟨c, rfl⟩
    rw [hq]
    exact ι.toRingHom.injective ((hr s _).trans ((congrArg s (i1 c)).trans ((s.commutes (algebraMap K L c)).trans (i1 c).symm)))
  · have := js.compactSpace jc
    have h := InfiniteGalois.fixingSubgroup_fixedField (k := ℚ_[p]) (K := Qb p) ⟨q.range, (isCompact_range qc).isClosed⟩
    refine h.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => (_root_.mem_fixingSubgroup_iff _).1 hg z ?_)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (ι.toRingHom z)).2 fun s => by
      rw [← hr, ← hq, (mem_fixedField_iff _ _).1 hz _ ⟨j s, rfl⟩]
    have : y ∈ algebraicClosure K L := mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 ((i2 _).1 ⟨z, hy.symm⟩))
    obtain ⟨c, rfl⟩ := mem_bot.1 (hb.le this)
    exact ⟨c, ι.toRingHom.injective ((i1 c).trans hy)⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
