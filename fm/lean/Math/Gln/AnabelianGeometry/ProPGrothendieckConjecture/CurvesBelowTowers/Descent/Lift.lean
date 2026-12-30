import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck
open IntermediateField
theorem exists_algEquiv_lift_of_algebraicClosure {F K k : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Field k] [IsAlgClosed k] [Algebra F K] [Algebra K k] [Algebra F k]
    [IsScalarTower F K k] [Algebra.IsAlgebraic K k] (h : ∀ y : K, IsAlgebraic F y → ∃ z, algebraMap F K z = y) (c : Finset k) :
    ∃ c0 : Finset (algebraicClosure F k), ∀ σ0 : algebraicClosure F k ≃ₐ[F] algebraicClosure F k, (∀ x ∈ c0, σ0 x = x) →
      ∃ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) ∧ ∀ x : algebraicClosure F k, σ (x : k) = (σ0 x : k) := by
  classical
  have : IsAlgClosure K k := ⟨inferInstance, inferInstance⟩
  have : IsGalois F (algebraicClosure F k) := by
    have : IsAlgClosure F (algebraicClosure F k) := algebraicClosure.isAlgClosure F k
    exact IsAlgClosure.isGalois _ _
  have : IsGalois K k := IsAlgClosure.isGalois _ _
  generalize algebraicClosure F k = A at *
  let r := restrictRestrictAlgEquivMapHom F A K k
  have hr : ∀ φ (x : A), (r φ x : k) = φ x := fun φ x => by
    simp [r, restrictRestrictAlgEquivMapHom, AlgEquiv.restrictNormalHom_apply]
  have hc : Continuous r := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨E, hE, hU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
    let b := Module.finBasis F E
    have : ∀ᶠ s : k ≃ₐ[K] k in nhds 1, ∀ i, s (b i).1.1 = (b i).1.1 :=
      Filter.eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := K) (b i).1.1).mem_nhds (one_mem _)
    refine this.mono fun s hs => hU ?_
    have e : (r s).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
      b.ext fun i => Subtype.ext ((hr s (b i).1).trans (hs i))
    intro x
    exact LinearMap.congr_fun e x
  have hs : Function.Surjective r := by
    let H : ClosedSubgroup (A ≃ₐ[F] A) := ⟨r.range, (isCompact_range hc).isClosed⟩
    have e : fixedField H.1 = ⊥ := by
      refine eq_bot_iff.2 fun x hx => ?_
      obtain ⟨y, hy⟩ : x.1 ∈ (⊥ : IntermediateField K k) := by
        refine (InfiniteGalois.mem_bot_iff_fixed _).2 fun φ => ?_
        rw [← hr φ x]
        exact congrArg Subtype.val ((mem_fixedField_iff _ _).1 hx _ ⟨φ, rfl⟩)
      have hy' : algebraMap K k y = x.1 := hy
      obtain ⟨z, rfl⟩ := h y (by
        rw [← isAlgebraic_algebraMap_iff (algebraMap K k).injective, hy', ← isAlgebraic_iff]
        exact Algebra.IsAlgebraic.isAlgebraic x)
      exact ⟨z, Subtype.ext ((IsScalarTower.algebraMap_apply F K k z).trans hy')⟩
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [e, fixingSubgroup_bot] at this
    exact MonoidHom.range_eq_top.1 this.symm
  let U : Subgroup (k ≃ₐ[K] k) := ⨅ x ∈ c, MulAction.stabilizer _ x
  have hU : IsOpen (U : Set (k ≃ₐ[K] k)) := by
    simp only [U, Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral (K := K) x
  have : Finite ((k ≃ₐ[K] k) ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.map r).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (U.index_map_dvd hs)⟩
  have hV : IsOpen (U.map r : Set (A ≃ₐ[F] A)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    ((U.isClosed_of_isOpen hU).isCompact.image hc).isClosed
  obtain ⟨E, hE, hEV⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (hV.mem_nhds (one_mem _))
  let b := Module.finBasis F E
  refine ⟨Finset.univ.image fun i => (b i).1, fun σ0 h0 => ?_⟩
  have e : σ0.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => h0 _ (by simp)
  obtain ⟨σ, hσ, rfl⟩ := hEV (show σ0 ∈ E.fixingSubgroup from fun x => LinearMap.congr_fun e x)
  refine ⟨σ, fun x hx => ?_, fun x => (hr σ x).symm⟩
  simp only [U, SetLike.mem_coe, Subgroup.mem_iInf] at hσ
  exact hσ x hx
theorem countableConstantsDescent_holds : CurvesBelowTowersStatements.CountableConstantsDescent := by
  intro p _ k _ _ _ K _ _ _ A hA
  have : CharZero K := (algebraMap K k).charZero
  let P : Set K := ⋃ a ∈ A, Set.range (minpoly K a).coeff
  have hP : P.Countable := hA.biUnion fun a _ => Set.countable_range _
  let F0 := Subfield.closure P
  let K0 : Subfield K := (algebraicClosure F0 K).toSubfield
  have h1 : Cardinal.mk F0 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max P).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2 hP) le_rfl)
  have h2 : Countable K0 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max F0 (algebraicClosure F0 K)).trans (max_le h1 le_rfl))
  have h3 : ∀ y : K, IsAlgebraic K0 y → ∃ z, algebraMap K0 K z = y := fun y hy => by
    have hy' : IsAlgebraic (algebraicClosure F0 K) y := hy
    exact ⟨⟨y, mem_algebraicClosure_iff.2 (hy'.restrictScalars F0)⟩, rfl⟩
  have : IsAlgClosure K0 (algebraicClosure K0 k) := algebraicClosure.isAlgClosure K0 k
  refine ⟨K0, (algebraicClosure K0 k).toSubfield, IsAlgClosure.isAlgClosed K0 (K := algebraicClosure K0 k),
    inferInstanceAs (Algebra K0 (algebraicClosure K0 k)), inferInstanceAs (Algebra.IsAlgebraic K0 (algebraicClosure K0 k)), h2,
    fun a ha => ?_, exists_algEquiv_lift_of_algebraicClosure h3⟩
  refine mem_algebraicClosure_iff.2 ?_
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap K0 K) (p := minpoly K a)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, (algebraicClosure F0 K).algebraMap_mem
      ⟨_, Subfield.subset_closure (Set.mem_biUnion ha ⟨n, rfl⟩)⟩⟩, rfl⟩) (minpoly.monic hi)
  exact ⟨q, hm.ne_zero, by rw [← Polynomial.aeval_map_algebraMap K, hq, minpoly.aeval]⟩
end ProPGrothendieck
