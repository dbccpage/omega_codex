import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Polynomial
open scoped Classical
theorem exists_finset_algEquiv_inverting {C F : Type} [Field C] [Field F] [Algebra C F] [IsAlgClosed F] [Algebra.IsAlgebraic C F] [CharZero C] (J : Finset F) :
    ∃ J' : Finset C, ∀ b : RingAut F, (∀ z ∈ J', b (algebraMap C F z) = algebraMap C F z) → ∃ v : F ≃ₐ[C] F, ∀ z ∈ J, v (b z) = z := by
  have : FiniteDimensional C (adjoin C (J : Set F)) := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : IsAlgClosure C F := ⟨‹_›, ‹_›⟩
  obtain ⟨a, ha⟩ := Field.exists_primitive_element C (adjoin C (J : Set F))
  have q : ∀ z : J, ∃ f : C[X], aeval (a : F) f = z := fun z => by
    have m : (⟨z.1, subset_adjoin C _ z.2⟩ : adjoin C (J : Set F)) ∈ C⟮a⟯.toSubalgebra := ha ▸ trivial
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), Algebra.adjoin_singleton_eq_range_aeval] at m
    obtain ⟨f, e⟩ := m
    exact ⟨f, (aeval_algebraMap_apply F a f).trans (congrArg Subtype.val e)⟩
  choose f e using q
  refine ⟨(minpoly C (a : F)).coeffs ∪ Finset.univ.biUnion fun z => (f z).coeffs, fun b h => ?_⟩
  have k : ∀ g : C[X], (∀ z ∈ g.coeffs, b (algebraMap C F z) = algebraMap C F z) → b (aeval (a : F) g) = aeval (b a) g := fun g o => by
    rw [aeval_def, aeval_def, eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum, Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun n m => ?_
    rw [map_mul, map_pow, o _ (coeff_mem_coeffs (mem_support_iff.1 m))]
  obtain ⟨v, hv⟩ := minpoly.exists_algEquiv_of_root (K := C) (Algebra.IsAlgebraic.isAlgebraic (a : F)) (x := b a) (by
    rw [← k _ fun z m => h z (Finset.mem_union_left _ m), minpoly.aeval, map_zero])
  refine ⟨v, fun z m => ?_⟩
  rw [← show aeval (a : F) (f ⟨z, m⟩) = z from e _, k _ fun y o => h y (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, o⟩)), ← aeval_algHom_apply, hv]
theorem trdeg_eq_of_isAlgebraic_intermediate {K F : Type} [Field K] [Field F] [Algebra K F] (C : IntermediateField K F) [Algebra.IsAlgebraic C F] : Algebra.trdeg K C = Algebra.trdeg K F := by
  rw [← trdeg_add_eq K C (A := F), trdeg_eq_zero (R := C), add_zero]
theorem cv_sup_adjoin_finset {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] {C : IntermediateField K F} (h : Cv C ∅) (J : Finset F) : Cv (C ⊔ adjoin K (J : Set F)) ∅ := by
  have := h.2.2.2.1
  have : Algebra.IsAlgebraic (C ⊔ adjoin K (J : Set F) :) F :=
    ⟨fun z => (this.1 z).tower_top_of_subalgebra_le (A := C.toSubalgebra) (B := (C ⊔ adjoin K (J : Set F)).toSubalgebra) (le_sup_left : C ≤ _)⟩
  obtain ⟨S, e⟩ := h.1
  refine ⟨⟨S ∪ J, by rw [Finset.coe_union, adjoin_union, e]⟩, by rw [trdeg_eq_of_isAlgebraic_intermediate, ← trdeg_eq_of_isAlgebraic_intermediate C, h.2.1], eq_bot_of_isAlgClosed_of_isAlgebraic _, this, Set.finite_empty⟩
theorem bijective_algebraMap_of_trdeg_one {A B F : Type} [Field A] [Field B] [Field F] [Algebra A B] [Algebra B F] [Algebra A F] [IsScalarTower A B F] [IsAlgClosed A]
    (h : Algebra.trdeg A F = 1) (k : Algebra.trdeg B F = 1) : Function.Bijective (algebraMap A B) := by
  have e := trdeg_add_eq A B (A := F)
  rw [h, k] at e
  have : Algebra.IsAlgebraic A B := trdeg_eq_zero_iff.1 (Cardinal.add_one_inj.1 (e.trans (zero_add 1).symm))
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral
theorem exists_constantPreserving_of_map_algebraMap {K F : Type} [Field K] [Field F] [i : Algebra K F] [IsAlgClosed K] (h : Algebra.trdeg K F = 1) (b : RingAut F) (g : K → K)
    (e : ∀ c, b (algebraMap K F c) = algebraMap K F (g c)) : ∃ a : ConstantPreservingAutomorphisms K F, a.1.1 = b ∧ a.1.2 = g := by
  have n := (algebraMap K F).injective
  let G : K →+* K := ⟨⟨⟨g, n (by simp [← e])⟩, fun x y => n (by simp [← e])⟩, n (by simp [← e]), fun x y => n (by simp [← e])⟩
  let j : Algebra K F := ((algebraMap K F).comp G).toAlgebra
  have t : @Algebra.trdeg K F _ _ j = 1 := (@AlgEquiv.trdeg_eq K F _ _ i F _ j (@AlgEquiv.ofRingEquiv K F F _ _ _ i j b e)).symm.trans h
  have s : Function.Bijective G := @bijective_algebraMap_of_trdeg_one K K F _ _ _ G.toAlgebra i j (@IsScalarTower.of_algebraMap_eq' K K F _ _ _ G.toAlgebra i j rfl) _ t h
  exact ⟨⟨(b, RingEquiv.ofBijective G s), e⟩, rfl, rfl⟩
theorem liftingStatement_holds : CurveAutomorphismExtensionFacts := by
  intro p _ F _ _ _ C h
  have := h.2.2.2.1
  refine ⟨fun J => ?_, cv_sup_adjoin_finset h, fun b g _ => exists_constantPreserving_of_map_algebraMap ((trdeg_eq_of_isAlgebraic_intermediate C).symm.trans h.2.1) b g⟩
  have : CharZero C := algebraRat.charZero C
  obtain ⟨J', o⟩ := exists_finset_algEquiv_inverting (C := C) J
  exact ⟨J', fun b k => (o b k).elim fun v e => ⟨⟨v, algEquiv_mem_geometricGroup_of_isAlgClosed C _⟩, e⟩⟩
end ProPGrothendieck.AbsoluteGenusZero.N
