import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (L : IntermediateField (Qb p) X.Ω) {n : ℕ}
def algEquivMulEquivFixing : (X.Ω ≃ₐ[L] X.Ω) ≃* X.PointwiseFixingSubgroup (L : Set X.Ω) where
  toFun γ := ⟨{ γ.toRingEquiv with commutes' := fun a => (by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]; exact γ.commutes (algebraMap (Qb p) L _)) }, mem_Fx_iff_forall_apply_eq.2 fun z hz => γ.commutes ⟨z, hz⟩⟩
  invFun s := { s.1.toRingEquiv with commutes' := fun z => mem_Fx_iff_forall_apply_eq.1 s.2 z z.2 }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem algEquivMulEquivFixing_apply (γ : X.Ω ≃ₐ[L] X.Ω) (z : X.Ω) : (algEquivMulEquivFixing X L γ).1 z = γ z := rfl
theorem algEquivMulEquivFixing_symm_apply (s : X.PointwiseFixingSubgroup (L : Set X.Ω)) (z : X.Ω) : (algEquivMulEquivFixing X L).symm s z = s.1 z := rfl
variable {X L}
theorem exists_mem_transcendental_of_gn (hL : IsFunctionFieldOfGenus (Qb p) L n) : ∃ t ∈ L, Transcendental (Qb p) t := by
  obtain ⟨_, _, _, -⟩ := hL
  refine ⟨_, (algebraMap (RatFunc (Qb p)) L RatFunc.X).2, ?_⟩
  exact (transcendental_algebraMap_iff (algebraMap L X.Ω).injective).2
    ((transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) L).injective).2 RatFunc.transcendental_X)
theorem isAlgebraic_of_mem_of_transcendental {t : X.Ω} (m : t ∈ L) (ht : Transcendental (Qb p) t) : Algebra.IsAlgebraic L X.Ω :=
  have := isAlgebraic_adjoin_transcendental ht
  isAlgebraic_intermediateField_of_algebraMap_mem (A := (Qb p)⟮t⟯) L fun a => adjoin_simple_le_iff.2 m a.2
theorem isAlgebraic_of_gn (hL : IsFunctionFieldOfGenus (Qb p) L n) : Algebra.IsAlgebraic L X.Ω := by
  obtain ⟨t, m, ht⟩ := exists_mem_transcendental_of_gn hL
  exact isAlgebraic_of_mem_of_transcendental m ht
theorem isGalois_of_isAlgebraic_ambient [Algebra.IsAlgebraic L X.Ω] : IsGalois L X.Ω :=
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  isGalois_of_isAlgClosed_charZero L X.Ω
theorem isOpen_preimage_algEquivMulEquivFixing_iff [Algebra.IsAlgebraic L X.Ω] (N : Subgroup (X.PointwiseFixingSubgroup (L : Set X.Ω))) :
    IsOpen (algEquivMulEquivFixing X L ⁻¹' N) ↔ ∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N := by
  have := isGalois_of_isAlgebraic_ambient (L := L)
  constructor
  · intro h
    obtain ⟨E, d, h⟩ := (krullTopology_mem_nhds_one_iff L X.Ω _).1 (h.mem_nhds (show algEquivMulEquivFixing X L 1 ∈ N by rw [map_one]; exact N.one_mem))
    obtain ⟨T, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
    exact ⟨T, T.finite_toSet, fun s hs => h (a := (algEquivMulEquivFixing X L).symm s) ((mem_fixingSubgroup_adjoin_iff _ _).2 (mem_Fx_iff_forall_apply_eq.1 hs))⟩
  · rintro ⟨S, f, h⟩
    exact (N.comap (algEquivMulEquivFixing X L).toMonoidHom).isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset ((isOpen_setOf_fixes_of_finite f).mem_nhds fun _ _ => rfl) fun γ k => h (mem_Fx_iff_forall_apply_eq.2 k))
theorem pl_iff_exists_place_comap_eq₂ [Algebra.IsAlgebraic L X.Ω] (V : X.ValuationRings) : IsPlaceTrivialOnConstants ℚ_[p] V ↔ ∃ b : Place (Qb p) L, V.comap (algebraMap L _) = b.1 := by
  rw [Pl_iff_ne_top_and_c_mem]
  constructor
  · rintro ⟨a, c⟩
    exact ⟨⟨V.comap (algebraMap L X.Ω), c, fun e => a (valuationSubring_eq_top_of_isAlgebraic (A := L) V fun z => (show z ∈ V.comap (algebraMap L X.Ω) from e ▸ trivial))⟩, rfl⟩
  · rintro ⟨b, e⟩
    exact ⟨fun a => b.2.2 (by rw [← e, a]; rfl), fun a => (show algebraMap (Qb p) L a ∈ V.comap (algebraMap L X.Ω) from e ▸ b.2.1 a)⟩
theorem comap_eq_comap_iff_exists_smul_eq [Algebra.IsAlgebraic L X.Ω] (V V' : X.ValuationRings) : V'.comap (algebraMap L _) = V.comap (algebraMap L _) ↔ ∃ s ∈ X.PointwiseFixingSubgroup L, s • V = V' := by
  have := isGalois_of_isAlgebraic_ambient (L := L)
  constructor
  · intro e
    obtain ⟨g, h⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ V V' e.symm
    exact ⟨_, (algEquivMulEquivFixing X L g).2, smul_valuationSubring_eq_iff₂.2 h⟩
  · rintro ⟨s, m, rfl⟩
    ext z
    change (z : X.Ω) ∈ s • V ↔ (z : X.Ω) ∈ V
    conv_lhs => rw [← mem_Fx_iff_forall_apply_eq.1 m z z.2]
    exact apply_mem_smul_valuationSubring_iff
end ProPGrothendieck.SurfaceActionWeightCriterion
