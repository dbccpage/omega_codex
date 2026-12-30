import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p) {t : X.Ω} (ht : Transcendental (Qb p) t)
include ev hp ht

theorem exists_finite_eq_Fx_union_atEveryPrime {A T : Set X.Ω} (hA : t ∈ A) (hT : T.Finite) {U : Subgroup X.Au} (h1 : X.PointwiseFixingSubgroup (A ∪ T) ≤ U) (h2 : U ≤ X.PointwiseFixingSubgroup A) :
    ∃ T' : Set X.Ω, T'.Finite ∧ U = X.PointwiseFixingSubgroup (A ∪ T') ∧ ∀ s ∈ U, ∀ x ∈ T', s x = x := by
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp ht (subset_adjoin ℚ_[p] A hA)
  rw [Fx_union_eq_inf, ← Fx_adjoin_eq A] at h1
  rw [← Fx_adjoin_eq A] at h2
  obtain ⟨T', h, e⟩ := exists_finite_mem_subgroup_iff_fixes hT (U.comap ((Subgroup.subtype _).comp (galEquivFixingSubgroup (adjoin ℚ_[p] A)).toMonoidHom))
    fun s hs => h1 ⟨(galEquivFixingSubgroup _ s).2, mem_pointwiseFixer_iff.2 hs⟩
  have e' : ∀ s ∈ X.PointwiseFixingSubgroup (adjoin ℚ_[p] A), s ∈ U ↔ ∀ x ∈ T', s x = x := fun s hs => e ((galEquivFixingSubgroup _).symm ⟨s, hs⟩)
  refine ⟨T', h, ?_, fun s hs => (e' s (h2 hs)).1 hs⟩
  rw [Fx_union_eq_inf, ← Fx_adjoin_eq A]
  exact le_antisymm (fun s hs => ⟨h2 hs, mem_pointwiseFixer_iff.2 ((e' s (h2 hs)).1 hs)⟩) fun s hs => (e' s hs.1).2 (mem_pointwiseFixer_iff.1 hs.2)

theorem exists_mem_Fx_apply_eq_of_aeval_minpoly_atEveryPrime {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) {x y : X.Ω} (hy : aeval y (minpoly F x) = 0) : ∃ s ∈ X.PointwiseFixingSubgroup F, s x = y := by
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp ht h
  obtain ⟨s, hs⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) hy
  exact ⟨_, (galEquivFixingSubgroup F s).2, hs⟩

theorem eventually_exists_mem_Fx_iUnion_agree_atEveryPrime (A : ℕ → Set X.Ω) (hA : Monotone A) (h : t ∈ A 0) {S : Set X.Ω} (hS : S.Finite) :
    ∀ᶠ j in atTop, ∀ s ∈ X.PointwiseFixingSubgroup (A j), ∃ u ∈ X.PointwiseFixingSubgroup (⋃ i, A i), ∀ x ∈ S, s x = u x := by
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp ht (mem_adjoin_simple_self ℚ_[p] t)
  obtain ⟨j, hj⟩ := exists_index_agree_with_fixing_iUnion (F := ℚ_[p]⟮t⟯) A hA hS
  refine eventually_atTop.2 ⟨j, fun k hk s hs => ?_⟩
  have h0 : s ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮t⟯ := by
    rw [Fx_adjoin_eq, mem_Fx_singleton_iff]; exact mem_pointwiseFixer_iff.1 hs t (hA (Nat.zero_le k) h)
  obtain ⟨u, h1, h2⟩ := hj ((galEquivFixingSubgroup _).symm ⟨s, h0⟩) fun x hx => mem_pointwiseFixer_iff.1 hs x (hA hk hx)
  exact ⟨(galEquivFixingSubgroup _ u).1, mem_pointwiseFixer_iff.2 fun x hx => (Set.mem_iUnion.1 hx).elim fun i hi => h1 i x hi, h2⟩

theorem finiteDimensional_adjoin_of_finite_atEveryPrime {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) {S : Set X.Ω} (hS : S.Finite) : FiniteDimensional F (adjoin F S) := by
  have := isAlgebraic_intermediateField_of_mem_atEveryPrime ev hp ht h
  have := hS.to_subtype
  exact finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem isGalois_adjoin_of_Fx_stable_atEveryPrime {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) {S : Set X.Ω} (hS : ∀ s ∈ X.PointwiseFixingSubgroup F, ∀ x ∈ S, s x ∈ S) : IsGalois F (adjoin F S) := by
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp ht h
  refine (InfiniteGalois.normal_iff_isGalois _).1 ⟨fun s hs g => (mem_fixingSubgroup_adjoin_iff _ _).2 fun x hx => ?_⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_fixingSubgroup_adjoin_iff _ _).1 hs (g⁻¹ x) (hS _ (galEquivFixingSubgroup F g⁻¹).2 x hx), ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]

end ProPGrothendieck.SenTheoryCharts
