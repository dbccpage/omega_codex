import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.PrimitiveElementStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra (RatFunc (Qb p)) Ω] [IsScalarTower (RatFunc (Qb p)) M Ω]

theorem exists_closed_subgroup_stabilising_injective [IsGalois M Ω] [IsAlgClosed Ω] [IsGalois (padicRatFuncSubfield p) Ω] [Algebra (Qb p) Ω] [IsScalarTower (Qb p) M Ω]
    (V : Place (Qb p) M) (O : ValuationSubring Ω) (hO : O.comap (algebraMap M Ω) = V.1)
    (r : (Ω ≃ₐ[padicRatFuncSubfield p] Ω) →* padicAbsGaloisGroup p) (hrc : ∀ T c, T (constantInClosure p Ω c) = constantInClosure p Ω (r T c))
    (hrg : ∀ T g, T (algebraMap (RatFunc (Qb p)) Ω g) = algebraMap (RatFunc (Qb p)) Ω (ratFuncConstantMap (r T) g)) :
    ∃ D A' : Subgroup (Ω ≃ₐ[padicRatFuncSubfield p] Ω), IsClosed (D : Set (Ω ≃ₐ[padicRatFuncSubfield p] Ω)) ∧
      IsOpen (A' : Set (Ω ≃ₐ[padicRatFuncSubfield p] Ω)) ∧ A'.map r ≤ D.map r ∧ (∀ T ∈ D, ∀ z, z ∈ O ↔ T z ∈ O) ∧
      ∀ T ∈ D, r T = 1 → T = 1 := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨q, hq, hq'⟩ := exists_compatible_factorial_roots (algebraMap M Ω t)
  obtain ⟨Z, hZ, hpin⟩ := preserves_place_of_fixes_finite_set Ω V
  set y := algebraMap M Ω (functionFieldPowerBasis (Qb p) M).gen with hy
  have hj : ∀ δ : Ω ≃ₐ[M] Ω, r (geometricGaloisInclusion₂ p δ) = 1 := fun δ => AlgEquiv.ext fun c => constantInClosure_injective p Ω (by
    rw [← hrc]
    show δ (constantInClosure p Ω c) = constantInClosure p Ω c
    rw [constantInClosure, IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M Ω, δ.commutes])
  refine ⟨valuationRingStabiliser O ⊓ fixingSubgroup _ (insert y (Set.range q)),
    fixingSubgroup _ (insert y (insert (algebraMap M Ω t) Z)),
    (isClosed_stabilisesValuationRing O).inter (isClosed_fixingSubgroup_set _), isOpen_fixingSubgroup_of_finite_set ((hZ.insert _).insert _), ?_, fun T hT => hT.1, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    have hT' : ∀ z ∈ insert y (insert (algebraMap M Ω t) Z), T z = z := (mem_fixingSubgroup_iff _).1 hT
    have hTt : T (algebraMap M Ω t) = algebraMap M Ω t :=
      hT' _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨h1, h2⟩ := hpin (T : Ω →+* Ω) (r T) (hrg T)
      (fun z hz => hT' z (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)))
    obtain ⟨δ1, hδ1⟩ := valuationSubring_conj_of_isGalois (L := M) O (O.comap (T : Ω →+* Ω)) (fun x => by
      obtain ⟨x', hx⟩ := h1 x
      rw [ValuationSubring.mem_comap, hx, ← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, hO]
      exact h2 x x' hx)
    obtain ⟨δ2, hδ2, hδq⟩ := exists_stabilises_map_compatible_roots_eq hO ht (x := q) (w := fun n => T (δ1 (q n))) hq
      (fun n => by rw [← map_pow, ← map_pow, hq, δ1.commutes, hTt]) hq'
      (fun n => by rw [← map_pow, ← map_pow, hq'])
    refine ⟨geometricGaloisInclusion₂ p δ2 * T * geometricGaloisInclusion₂ p δ1, ⟨fun z => (hδ1 z).trans (hδ2 (T (δ1 z))),
      (mem_fixingSubgroup_iff _).2 ?_⟩, by rw [map_mul, map_mul, hj, hj, one_mul, mul_one]⟩
    rintro z (rfl | ⟨n, rfl⟩)
    · show δ2 (T (δ1 y)) = y
      rw [hy, δ1.commutes, hT' _ (Set.mem_insert _ _), δ2.commutes]
    · exact hδq n
  · intro T hT h1
    have hT' : ∀ z ∈ insert y (Set.range q), T z = z := (mem_fixingSubgroup_iff _).1 hT.2
    have hM : (T : Ω →+* Ω).comp (algebraMap M Ω) = algebraMap M Ω := by
      apply powerBasis_ringHom_ext (functionFieldPowerBasis (Qb p) M)
      · intro g
        rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
        have := hrg T g
        rw [h1, ratFuncConstantMap_one] at this
        exact this
      · exact hT' _ (Set.mem_insert _ _)
    let δ : Ω ≃ₐ[M] Ω := AlgEquiv.ofRingEquiv (f := T.toRingEquiv) fun z => RingHom.congr_fun hM z
    exact AlgEquiv.ext fun z => apply_eq_of_fixes_uniformiser_roots hO ht hq (δ := δ) hT.1
      (fun n => hT' _ (Set.mem_insert_of_mem _ ⟨n, rfl⟩)) z

end
end AbsoluteGrothendieck.CurveSurfaceGroup
