import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointTransitivity

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower.M
theorem residue_map_eq_map_residue {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω} {π : Ω → k} (h : NodalCurveReduction.IsResidueMap₂ V π)
    (hc : ∀ a, algebraMap k Ω a ∈ V ∧ π (algebraMap k Ω a) = a) (σ : k ≃+* k) (s : RingAut Ω) (e : ∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a))
    (v : ∀ z, s z ∈ V ↔ z ∈ V) {y : Ω} (hy : y ∈ V) : π (s y) = σ (π y) := by
  have q : ∀ z ∈ V, ∀ a, π z = a ↔ (z + algebraMap k Ω (-a) = 0 ∨ (z + algebraMap k Ω (-a))⁻¹ ∉ V) := fun z hz a => by
    rw [← ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff, ← h.ker _ (add_mem hz (hc _).1), h.add _ hz _ (hc _).1, (hc _).2, add_neg_eq_zero]
  rw [q _ ((v _).2 hy), ← map_neg, ← e, ← map_add, ← map_inv₀, v, map_eq_zero_iff _ s.injective, ← q _ hy]
theorem exists_ringAut_fixing_finset_point_equivariant {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω} (hb : IsTranscendenceBasis k t)
    (S : Subalgebra k Ω) (hS : ∀ y, y ∈ S ↔ IsIntegral (Algebra.adjoin k (Set.range t)) y) (x : S →ₐ[k] k) (C : Finset Ω) : ∃ c : Finset k, ∀ σ : k ≃+* k, (∀ a ∈ c, σ a = a) →
    ∃ s : RingAut Ω, (∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) ∧ (∀ z ∈ C, s z = z) ∧ ∀ y z : S, z.1 = s y.1 → x z = σ (x y) := by
  obtain ⟨V, π, hr, hv, hc⟩ := oneFibre_LX_holds k Ω d t S.toSubring x.toRingHom hb.1 hb.isAlgebraic_field hS
    fun y a e => (congrArg x (show y = algebraMap k S a from Subtype.ext e)).trans (x.commutes a)
  have hv : ∀ y : S, y.1 ∈ V ∧ π y.1 = x y := hv
  refine (hc C).imp fun c hc σ hσ => (hc σ hσ).imp fun s ⟨s1, _, s2, s3⟩ => ⟨s1, s2, fun y z e => ?_⟩
  rw [← (hv y).2, ← (hv z).2, e]
  exact residue_map_eq_map_residue hr (fun a => ⟨(hv (algebraMap k S a)).1, (hv (algebraMap k S a)).2.trans (x.commutes a)⟩) σ s s1 s3 (hv y).1
theorem isTranscendenceBasis_of_isIntegral_adjoin {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω] {d : ℕ} {t : Fin d → Ω} (hb : IsTranscendenceBasis k t)
    (dn : ∀ {z : Ω}, IsIntegral (Algebra.adjoin k (Set.range t)) z → IsIntegral (Algebra.adjoin K (Set.range t)) z) : IsTranscendenceBasis K t := by
  refine (hb.1.restrictScalars (algebraMap K _).injective).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => ?_⟩
  obtain ⟨y, hy, hz⟩ := (hb.isAlgebraic.isAlgebraic z).exists_integral_multiple
  have h1 : IsIntegral (Algebra.adjoin K (Set.range t)) (y.1 * z) := dn hz
  have h2 : IsIntegral (Algebra.adjoin K (Set.range t)) y.1 := dn (isIntegral_algebraMap (x := y))
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero fun e => hy (Subtype.ext e)) h2.isAlgebraic h1.isAlgebraic
theorem exists_algHom_restrict_subalgebra {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω] (T : Subalgebra K Ω) (S : Subalgebra k Ω)
    (up : ∀ {z}, z ∈ T → z ∈ S) (x : S →ₐ[k] k) : ∃ x' : T →ₐ[K] k, ∀ z : T, x' z = x ⟨z, up z.2⟩ :=
  ⟨(x.restrictScalars K).comp {
      toFun := fun z => ⟨z.1, up z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => Subtype.ext rfl }, fun _ => rfl⟩
theorem exists_algEquiv_adjoin_of_fixes₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : Set Ω) (s : RingAut Ω) (h : ∀ a, s (algebraMap K Ω a) = algebraMap K Ω a) (e : ∀ z ∈ A, s z = z) :
    ∃ s' : Ω ≃ₐ[adjoin K A] Ω, ∀ z, s' z = s z :=
  ⟨AlgEquiv.ofRingEquiv (f := s) fun z => (exists_finset_fixing_of_mem_adjoin _ z.2).elim fun _ H => H s.toRingHom (fun a _ => h a) e, fun _ => rfl⟩
theorem exists_ringAut_preserving_ideal_point_equivariant (K k Ω : Type) [Field K] [CharZero K] [Field k] [IsAlgClosed k] [Field Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω] [Algebra.IsAlgebraic K k] [IsAlgClosed Ω]
    (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] (m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)) (hm : m.IsMaximal) :
    ∃ (d : ℕ) (t : Fin d → Ω) (x : CoordinateIntegralClosure K t →ₐ[K] k) (c : Finset k), IsTranscendenceBasis K t ∧ (∀ l, t l ∈ adjoin K (A : Set Ω)) ∧
    (∀ z, z ∈ CoordinateIntegralClosure K t ↔ z ∈ integralClosure (Algebra.adjoin K (A : Set Ω)) Ω) ∧ ∀ σ : k ≃ₐ[K] k, (∀ a ∈ c, σ a = a) →
      ∃ s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω, (∀ y z, z.1 = s y.1 → (z ∈ m ↔ y ∈ m)) ∧ (∀ a, algebraMap k Ω (σ a) = s (algebraMap k Ω a)) ∧ ∀ y z : CoordinateIntegralClosure K t, z.1 = s y → x z = σ (x y) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have tw : ∀ c : K, algebraMap K Ω (algebraMap K K c) = algebraMap k Ω (algebraMap K k c) := IsScalarTower.algebraMap_apply K k Ω
  obtain ⟨d, t, ht, hb, hA, hx⟩ := m_no K K k Ω A tw
  obtain ⟨x, hx⟩ := (hx m).1 hm
  have dn : ∀ {z : Ω}, IsIntegral (Algebra.adjoin k (Set.range t)) z → IsIntegral (Algebra.adjoin K (Set.range t)) z :=
    fun hz => isIntegral_adjoin_of_base_change (k₀ := K) (K := k) (k := K) (fun c => (tw c).symm) _ hz
  have up : ∀ {z : Ω}, z ∈ CoordinateIntegralClosure K t → z ∈ CoordinateIntegralClosure k t := fun hz => isIntegral_adjoin_of_base_change (k₀ := K) (K := K) (k := k) tw _ hz
  obtain ⟨c, hc⟩ := exists_ringAut_fixing_finset_point_equivariant hb (CoordinateIntegralClosure k t) (fun _ => Iff.rfl) x A
  obtain ⟨x', hx'⟩ := exists_algHom_restrict_subalgebra (CoordinateIntegralClosure K t) (CoordinateIntegralClosure k t) up x
  refine ⟨d, t, x', c, isTranscendenceBasis_of_isIntegral_adjoin hb dn, fun l => algebra_adjoin_le_adjoin _ _ (ht l), fun z => ⟨fun h => (hA z).1 (up h), fun h => dn ((hA z).2 h)⟩, fun σ hσ => ?_⟩
  obtain ⟨s, s1, s2, key⟩ := hc σ.toRingEquiv hσ
  obtain ⟨s', hs⟩ := exists_algEquiv_adjoin_of_fixes₂ (K := K) A s (fun a => by rw [IsScalarTower.algebraMap_apply K k Ω]; exact (s1 _).trans (congrArg _ (σ.commutes a))) s2
  refine ⟨s', fun y z e => ?_, fun a => ((hs _).trans (s1 a)).symm, fun y z e => ?_⟩
  · rw [hx y ⟨_, (hA _).2 y.2⟩ rfl, hx z ⟨_, (hA _).2 z.2⟩ rfl, key ⟨_, (hA _).2 y.2⟩ ⟨_, (hA _).2 z.2⟩ (e.trans (hs _)), map_eq_zero_iff _ σ.toRingEquiv.injective]
  · rw [hx', hx']; exact key _ _ (e.trans (hs _))
theorem oneFibre_NO_holds : CoordinatesAndPoints := by
  intro K Ω _ _ _ _ _ A _ m hm
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  exact exists_ringAut_preserving_ideal_point_equivariant K (algebraicClosure K Ω) Ω A m hm
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
