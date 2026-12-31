import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]

theorem isOpen_setOf_fixes_of_finite {T : Set E} (hT : T.Finite) : IsOpen {s : E ≃ₐ[F] E | ∀ x ∈ T, s x = x} := by
  have := hT.to_subtype
  have : FiniteDimensional F (adjoin F T) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  convert (adjoin F T).fixingSubgroup_isOpen using 1
  exact Set.ext fun s => (mem_fixingSubgroup_adjoin_iff T s).symm

theorem isClosed_setOf_fixes (T : Set E) : IsClosed {s : E ≃ₐ[F] E | ∀ x ∈ T, s x = x} := by
  convert InfiniteGalois.fixingSubgroup_isClosed (adjoin F T) using 1
  exact Set.ext fun s => (mem_fixingSubgroup_adjoin_iff T s).symm

theorem exists_finite_mem_subgroup_iff_fixes {T : Set E} (hT : T.Finite) (U : Subgroup (E ≃ₐ[F] E)) (hU : ∀ s : E ≃ₐ[F] E, (∀ x ∈ T, s x = x) → s ∈ U) :
    ∃ T' : Set E, T'.Finite ∧ ∀ s, s ∈ U ↔ ∀ x ∈ T', s x = x := by
  have ho : IsOpen (U : Set (E ≃ₐ[F] E)) :=
    U.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((isOpen_setOf_fixes_of_finite hT).mem_nhds fun _ _ => rfl) hU)
  have e : (fixedField U).fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen ho⟩
  have : FiniteDimensional F (fixedField U) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact ho)
  obtain ⟨T', h⟩ : (fixedField U).FG := essFiniteType_iff.1 inferInstance
  exact ⟨T', T'.finite_toSet, fun s => by rw [← mem_fixingSubgroup_adjoin_iff, h, e]⟩

theorem exists_algEquiv_extending_algHom {L : Type} [Field L] [Algebra F L] (i φ : L →ₐ[F] E) : ∃ s : E ≃ₐ[F] E, ∀ x, s (i x) = φ x := by
  let : Algebra L E := i.toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact ⟨.ofBijective (φ.liftNormal E) (AlgHom.normal_bijective F E E _), fun x => φ.liftNormal_commutes E x⟩

theorem exists_index_agree_with_fixing_iUnion (A : ℕ → Set E) (hA : Monotone A) {S : Set E} (hS : S.Finite) :
    ∃ j, ∀ s : E ≃ₐ[F] E, (∀ x ∈ A j, s x = x) → ∃ u : E ≃ₐ[F] E, (∀ i, ∀ x ∈ A i, u x = x) ∧ ∀ x ∈ S, s x = u x := by
  let O : Set (E ≃ₐ[F] E) := {s | ∃ u : E ≃ₐ[F] E, (∀ i, ∀ x ∈ A i, u x = x) ∧ ∀ x ∈ S, s x = u x}
  have hO : IsOpen O := by
    have : O = ⋃ u ∈ {u : E ≃ₐ[F] E | ∀ i, ∀ x ∈ A i, u x = x}, (fun s => u⁻¹ * s) ⁻¹' {s : E ≃ₐ[F] E | ∀ x ∈ S, s x = x} := by
      ext s
      simp only [O, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop, AlgEquiv.mul_apply]
      exact exists_congr fun u => and_congr_right fun _ => forall₂_congr fun x _ => (u.symm_apply_eq).symm
    rw [this]
    exact isOpen_biUnion fun u _ => (isOpen_setOf_fixes_of_finite hS).preimage (continuous_const_mul _)
  obtain ⟨j, hj⟩ := hO.isClosed_compl.isCompact.elim_directed_family_closed (fun j => {s : E ≃ₐ[F] E | ∀ x ∈ A j, s x = x})
    (fun j => isClosed_setOf_fixes _) (by
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro s ⟨h1, h2⟩
      exact h1 ⟨s, Set.mem_iInter.1 h2, fun _ _ => rfl⟩)
    (directed_of_isDirected_le fun i j hij s hs x hx => hs x (hA hij hx))
  exact ⟨j, fun s hs => by_contra fun h => (Set.eq_empty_iff_forall_notMem.1 hj.inter_eq) s ⟨h, hs⟩⟩
end

variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t)
include ev hp ht

theorem exists_finite_eq_Fx_union {A T : Set X.Ω} (hA : t ∈ A) (hT : T.Finite) {U : Subgroup X.Au} (h1 : X.PointwiseFixingSubgroup (A ∪ T) ≤ U) (h2 : U ≤ X.PointwiseFixingSubgroup A) :
    ∃ T' : Set X.Ω, T'.Finite ∧ U = X.PointwiseFixingSubgroup (A ∪ T') ∧ ∀ s ∈ U, ∀ x ∈ T', s x = x := by
  have := isGalois_intermediateField_of_mem ev hp ht (subset_adjoin ℚ_[p] A hA)
  rw [Fx_union_eq_inf, ← Fx_adjoin_eq A] at h1
  rw [← Fx_adjoin_eq A] at h2
  obtain ⟨T', h, e⟩ := exists_finite_mem_subgroup_iff_fixes hT (U.comap ((Subgroup.subtype _).comp (galEquivFixingSubgroup (adjoin ℚ_[p] A)).toMonoidHom))
    fun s hs => h1 ⟨(galEquivFixingSubgroup _ s).2, mem_pointwiseFixer_iff.2 hs⟩
  have e' : ∀ s ∈ X.PointwiseFixingSubgroup (adjoin ℚ_[p] A), s ∈ U ↔ ∀ x ∈ T', s x = x := fun s hs => e ((galEquivFixingSubgroup _).symm ⟨s, hs⟩)
  refine ⟨T', h, ?_, fun s hs => (e' s (h2 hs)).1 hs⟩
  rw [Fx_union_eq_inf, ← Fx_adjoin_eq A]
  exact le_antisymm (fun s hs => ⟨h2 hs, mem_pointwiseFixer_iff.2 ((e' s (h2 hs)).1 hs)⟩) fun s hs => (e' s hs.1).2 (mem_pointwiseFixer_iff.1 hs.2)

theorem exists_mem_Fx_extending_algHom {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) {L : Type} [Field L] [Algebra F L] (i φ : L →ₐ[F] X.Ω) :
    ∃ s ∈ X.PointwiseFixingSubgroup F, ∀ x, s (i x) = φ x := by
  have := isGalois_intermediateField_of_mem ev hp ht h
  obtain ⟨s, hs⟩ := exists_algEquiv_extending_algHom i φ
  exact ⟨_, (galEquivFixingSubgroup F s).2, hs⟩

theorem exists_mem_Fx_extending_algEquiv {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) (L : IntermediateField F X.Ω) (φ : L ≃ₐ[F] L) :
    ∃ s ∈ X.PointwiseFixingSubgroup F, ∀ x : L, s x = φ x := exists_mem_Fx_extending_algHom ev hp ht h L.val (L.val.comp φ)

theorem exists_mem_Fx_extending_ringHom {F L : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) (hL : F ≤ L) (φ : L →+* X.Ω) (hφ : ∀ x : L, x.1 ∈ F → φ x = x) :
    ∃ s ∈ X.PointwiseFixingSubgroup F, ∀ x : L, s x = φ x := by
  let : Algebra F L := (inclusion hL).toAlgebra
  exact exists_mem_Fx_extending_algHom ev hp ht h (L := L) ⟨L.val.toRingHom, fun _ => rfl⟩ ⟨φ, fun x => hφ ⟨x, hL x.2⟩ x.2⟩

theorem exists_mem_Fx_apply_eq_of_aeval_minpoly {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) {x y : X.Ω} (hy : aeval y (minpoly F x) = 0) : ∃ s ∈ X.PointwiseFixingSubgroup F, s x = y := by
  have := isGalois_intermediateField_of_mem ev hp ht h
  obtain ⟨s, hs⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) hy
  exact ⟨_, (galEquivFixingSubgroup F s).2, hs⟩

theorem eventually_exists_mem_Fx_iUnion_agree (A : ℕ → Set X.Ω) (hA : Monotone A) (h : t ∈ A 0) {S : Set X.Ω} (hS : S.Finite) :
    ∀ᶠ j in atTop, ∀ s ∈ X.PointwiseFixingSubgroup (A j), ∃ u ∈ X.PointwiseFixingSubgroup (⋃ i, A i), ∀ x ∈ S, s x = u x := by
  have := isGalois_intermediateField_of_mem ev hp ht (mem_adjoin_simple_self ℚ_[p] t)
  obtain ⟨j, hj⟩ := exists_index_agree_with_fixing_iUnion (F := ℚ_[p]⟮t⟯) A hA hS
  refine eventually_atTop.2 ⟨j, fun k hk s hs => ?_⟩
  have h0 : s ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮t⟯ := by
    rw [Fx_adjoin_eq, mem_Fx_singleton_iff]; exact mem_pointwiseFixer_iff.1 hs t (hA (Nat.zero_le k) h)
  obtain ⟨u, h1, h2⟩ := hj ((galEquivFixingSubgroup _).symm ⟨s, h0⟩) fun x hx => mem_pointwiseFixer_iff.1 hs x (hA hk hx)
  exact ⟨(galEquivFixingSubgroup _ u).1, mem_pointwiseFixer_iff.2 fun x hx => (Set.mem_iUnion.1 hx).elim fun i hi => h1 i x hi, h2⟩

theorem eventually_exists_mem_Fx_iUnion_inv_mul_mem (A : ℕ → Set X.Ω) (hA : Monotone A) (h : t ∈ A 0) {S : Set X.Ω} (hS : S.Finite) :
    ∀ᶠ j in atTop, ∀ s ∈ X.PointwiseFixingSubgroup (A j), ∃ u ∈ X.PointwiseFixingSubgroup (⋃ i, A i), u⁻¹ * s ∈ X.PointwiseFixingSubgroup S :=
  (eventually_exists_mem_Fx_iUnion_agree ev hp ht A hA h hS).mono fun _ hj s hs => (hj s hs).imp fun u hu => ⟨hu.1, mem_pointwiseFixer_iff.2 fun x hx =>
    u.symm_apply_eq.2 (hu.2 x hx)⟩

theorem finiteDimensional_adjoin_of_finite {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) {S : Set X.Ω} (hS : S.Finite) : FiniteDimensional F (adjoin F S) := by
  have := isAlgebraic_intermediateField_of_mem ev hp ht h
  have := hS.to_subtype
  exact finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem isGalois_adjoin_of_Fx_stable {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) {S : Set X.Ω} (hS : ∀ s ∈ X.PointwiseFixingSubgroup F, ∀ x ∈ S, s x ∈ S) : IsGalois F (adjoin F S) := by
  have := isGalois_intermediateField_of_mem ev hp ht h
  refine (InfiniteGalois.normal_iff_isGalois _).1 ⟨fun s hs g => (mem_fixingSubgroup_adjoin_iff _ _).2 fun x hx => ?_⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_fixingSubgroup_adjoin_iff _ _).1 hs (g⁻¹ x) (hS _ (galEquivFixingSubgroup F g⁻¹).2 x hx), ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]
end ProPGrothendieck.SenTheoryCharts
