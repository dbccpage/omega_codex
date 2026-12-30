import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

section
variable (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p) {t : X.Ω} (ht : Transcendental (Qb p) t)
include ev hp ht

theorem isAlgebraic_intermediateField_of_mem_atEveryPrime {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) : Algebra.IsAlgebraic F X.Ω := by
  have h0 := ((ev p X hp).2 t ht).1
  have hle : ℚ_[p]⟮t⟯ ≤ F := adjoin_simple_le_iff.2 h
  let : Algebra ℚ_[p]⟮t⟯ F := (inclusion hle).toAlgebra
  have : IsScalarTower ℚ_[p]⟮t⟯ F X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := ℚ_[p]⟮t⟯) F

theorem isGalois_intermediateField_of_mem_atEveryPrime {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) : IsGalois F X.Ω := by
  have := isAlgebraic_intermediateField_of_mem_atEveryPrime ev hp ht h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  exact isGalois_of_isAlgClosed_charZero F X.Ω

theorem forall_Fx_apply_eq_iff_mem_field_atEveryPrime {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) (f : X.Ω) : (∀ s ∈ X.PointwiseFixingSubgroup F, s f = f) ↔ f ∈ F := by
  refine ⟨fun H => ?_, fun hf s hs => mem_pointwiseFixer_iff.1 hs f hf⟩
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp ht h
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) f).2 fun s => H _ (galEquivFixingSubgroup F s).2
  exact y.2

theorem forall_Fx_apply_eq_iff_mem_adjoin_atEveryPrime {S : Set X.Ω} (h : t ∈ S) (f : X.Ω) : (∀ s ∈ X.PointwiseFixingSubgroup S, s f = f) ↔ f ∈ adjoin ℚ_[p] S := by
  rw [← Fx_adjoin_eq, forall_Fx_apply_eq_iff_mem_field_atEveryPrime ev hp ht (subset_adjoin _ _ h)]

theorem finite_orbit_Fx_singleton_atEveryPrime (f : X.Ω) : {g | ∃ s ∈ X.PointwiseFixingSubgroup {t}, s f = g}.Finite := by
  have h := mem_adjoin_simple_self ℚ_[p] t
  have := isAlgebraic_intermediateField_of_mem_atEveryPrime ev hp ht h
  refine ((minpoly ℚ_[p]⟮t⟯ f).rootSet_finite X.Ω).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [← Fx_adjoin_eq] at hs
  rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  have := aeval_algHom_apply ((galEquivFixingSubgroup _).symm ⟨s, hs⟩) f (minpoly ℚ_[p]⟮t⟯ f)
  rw [minpoly.aeval, map_zero] at this
  exact this

theorem exists_finite_superset_stable_Fx_singleton_atEveryPrime {S : Set X.Ω} (hS : S.Finite) : ∃ T ⊇ S, T.Finite ∧ (∀ s ∈ X.PointwiseFixingSubgroup {t}, ∀ x ∈ T, s x ∈ T) ∧ ∀ y ∈ T, ∃ s ∈ X.PointwiseFixingSubgroup {t}, ∃ x ∈ S, s x = y := by
  refine ⟨⋃ x ∈ S, {g | ∃ s ∈ X.PointwiseFixingSubgroup {t}, s x = g}, fun x hx => Set.mem_biUnion hx ⟨1, one_mem _, rfl⟩,
    hS.biUnion fun x _ => finite_orbit_Fx_singleton_atEveryPrime ev hp ht x, fun s hs y hy => ?_, fun y hy => ?_⟩ <;>
  obtain ⟨x, hx, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hy
  exacts [Set.mem_biUnion hx ⟨s * u, mul_mem hs hu, rfl⟩, ⟨u, hu, x, hx, rfl⟩]

theorem finiteIndex_Fx_subgroupOf_atEveryPrime {J : Subgroup X.Au} (hJ : J ≤ X.PointwiseFixingSubgroup {t}) {S : Set X.Ω} (hS : S.Finite) : ((X.PointwiseFixingSubgroup S).subgroupOf J).FiniteIndex := by
  have : (X.PointwiseFixingSubgroup S).subgroupOf J = ⨅ x : S, MulAction.stabilizer J x.1 := by
    ext s; simp only [Subgroup.mem_subgroupOf, mem_pointwiseFixer_iff, Subgroup.mem_iInf, Subtype.forall]; rfl
  rw [this]
  have := hS.to_subtype
  refine Subgroup.finiteIndex_iInf fun x => ?_
  have : Finite (MulAction.orbit J x.1) := ((finite_orbit_Fx_singleton_atEveryPrime ev hp ht x.1).subset (by rintro _ ⟨s, rfl⟩; exact ⟨s, hJ s.2, rfl⟩)).to_subtype
  have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer J x.1)
  exact Subgroup.finiteIndex_of_finite_quotient

end

end ProPGrothendieck.SenTheoryCharts
