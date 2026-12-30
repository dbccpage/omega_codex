import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateOnInvariants

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Classical
open scoped IntermediateField.algebraAdjoinAdjoin
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω}
theorem map_mem_coordinateIntegralClosure_of_semilinear (s : Ω →+* Ω) (σ : k → k) (h : ∀ i, s (t i) = t i) (hc : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) :
    ∀ a ∈ CoordinateIntegralClosure k t, s a ∈ CoordinateIntegralClosure k t := fun a ha => by
  have st : ∀ z ∈ Algebra.adjoin k (Set.range t), s z ∈ Algebra.adjoin k (Set.range t) := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; rw [h]; exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c => rw [hc]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  have ha : IsIntegral (Algebra.adjoin k (Set.range t)) a := ha
  exact ha.map_of_comp_eq (s.restrict _ _ st) s (RingHom.ext fun _ => rfl)
theorem point_apply_eq_of_mem_adjoin (x y : RationalPoints₂ k t) (h : tx x = tx y) (a : CoordinateIntegralClosure k t) (ha : a.1 ∈ Algebra.adjoin k (Set.range t)) : x a = y a := by
  have le : ∀ z ∈ Algebra.adjoin k (Set.range t), z ∈ CoordinateIntegralClosure k t := fun z m =>
    isIntegral_algebraMap (x := (⟨z, m⟩ : Algebra.adjoin k (Set.range t)))
  have : ∀ z (m : z ∈ Algebra.adjoin k (Set.range t)), x ⟨z, le z m⟩ = y ⟨z, le z m⟩ := fun z m => by
    induction m using Algebra.adjoin_induction with
    | mem z m => obtain ⟨i, rfl⟩ := m; exact congrFun h i
    | algebraMap c => exact (x.commutes c).trans (y.commutes c).symm
    | add u v m n a b => exact (map_add x ⟨u, le u m⟩ ⟨v, le v n⟩).trans ((congrArg₂ _ a b).trans (map_add y ⟨u, le u m⟩ ⟨v, le v n⟩).symm)
    | mul u v m n a b => exact (map_mul x ⟨u, le u m⟩ ⟨v, le v n⟩).trans ((congrArg₂ _ a b).trans (map_mul y ⟨u, le u m⟩ ⟨v, le v n⟩).symm)
  exact this a.1 ha
end
theorem pts_move : ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ i, s (t i) = t i) → (∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) →
    (∀ a ∈ CoordinateIntegralClosure k t, s a ∈ CoordinateIntegralClosure k t) ∧ ∀ x : RationalPoints₂ k t, ∃! y, MovesPointTo₃ s σ x y := by
  intro k _ _ _ _ d Ω _ _ _ t _ s σ h hc
  have hc' : ∀ c, s.symm (algebraMap k Ω c) = algebraMap k Ω (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply]
  have m := map_mem_coordinateIntegralClosure_of_semilinear (t := t) (s.symm : Ω →+* Ω) σ.symm (fun i => s.symm_apply_eq.2 (h i).symm) hc'
  refine ⟨map_mem_coordinateIntegralClosure_of_semilinear (s : Ω →+* Ω) σ h hc, fun x => ?_⟩
  let r : CoordinateIntegralClosure k t →+* CoordinateIntegralClosure k t := (s.symm : Ω →+* Ω).restrict _ _ m
  let y : RationalPoints₂ k t := ⟨(σ : k →+* k).comp ((x : CoordinateIntegralClosure k t →+* k).comp r), fun c => by
    have : r (algebraMap k _ c) = algebraMap k _ (σ.symm c) := Subtype.ext (hc' c)
    change σ (x (r (algebraMap k _ c))) = c
    rw [this, x.commutes]; exact σ.apply_symm_apply c⟩
  refine ⟨y, fun a b e => ?_, fun z hz => AlgHom.ext fun b => hz (r b) b (s.apply_symm_apply b.1).symm⟩
  have : r b = a := Subtype.ext (s.symm_apply_eq.2 e)
  change σ (x (r b)) = _
  rw [this]
theorem pts_conj : ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ x y : RationalPoints₂ k t, tx x = tx y → ∃ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) ∧ MovesPointTo₃ s id x y := by
  intro k _ _ _ _ d Ω _ _ _ t ht x y h
  let K := IntermediateField.adjoin k (Set.range t)
  have : Algebra.IsAlgebraic K Ω := ht.isAlgebraic_field
  have : CharZero K := algebraRat.charZero K
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois K Ω := inferInstance
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range t)) := IsIntegrallyClosed.of_equiv ht.1.aevalEquiv.toRingEquiv
  have f : ∀ (s : Ω ≃ₐ[K] Ω) i, s (t i) = t i := fun s i => s.commutes ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  obtain ⟨s, hs⟩ := ProPGrothendieck.SurfaceActionLimitTower.A.homs_conjugate_of_agree_on_invariants (K := K) (CoordinateIntegralClosure k t).toSubring
    (fun s => map_mem_coordinateIntegralClosure_of_semilinear (s : Ω →+* Ω) id (f s) fun c => (s.restrictScalars k).commutes c) (y : CoordinateIntegralClosure k t →+* k) (x : CoordinateIntegralClosure k t →+* k) fun a ha => by
      obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a.1).2 ha
      have i : IsIntegral (Algebra.adjoin k (Set.range t)) a.1 := a.2
      rw [← hz, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective] at i
      obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 i
      refine point_apply_eq_of_mem_adjoin x y h a ?_
      rw [← hz, ← hw]; exact w.2
  refine ⟨s.restrictScalars k, f s, fun a b e => ?_⟩
  exact (congrArg y (Subtype.ext e)).trans (hs a).symm
end ProPGrothendieck.SurfaceActionLimitTower.M
