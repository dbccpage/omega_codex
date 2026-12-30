import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open IntermediateField Polynomial

attribute [local instance] Polynomial.algebra in
theorem mem_adjoin_of_isAlgebraic_of_transcendental_key (k E N : Type) [Field k] [IsAlgClosed k] [Field E] [Field N] [Algebra k E] [Algebra E N] [Algebra k N]
    [IsScalarTower k E N] {u z : N} (hu : Transcendental E u) (hz : z ∈ E⟮u⟯) (ha : IsAlgebraic k⟮u⟯ z) : z ∈ k⟮u⟯ := by
  rw [isAlgebraic_adjoin_iff] at ha
  obtain ⟨d, hd, hi⟩ := ha.exists_integral_multiple
  have hdk : (d : N) ∈ k⟮u⟯ := algebra_adjoin_le_adjoin k {u} d.2
  have hd0 : (d : N) ≠ 0 := fun h => hd (Subtype.ext h)
  have hle : k⟮u⟯ ≤ E⟮u⟯.restrictScalars k := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E u)
  have hw : (d : N) * z ∈ E⟮u⟯ := mul_mem (hle hdk) hz
  change IsIntegral _ ((d : N) * z) at hi
  suffices h : (d : N) * z ∈ k⟮u⟯ by
    have := mul_mem (inv_mem hdk) h
    rwa [inv_mul_cancel_left₀ hd0] at this
  generalize (d : N) * z = w at hi hw
  let : Algebra k[X] N := (aeval (R := k) u).toRingHom.toAlgebra
  let : Algebra E[X] N := (aeval (R := E) u).toRingHom.toAlgebra
  have : IsScalarTower k[X] E[X] N := IsScalarTower.of_algebraMap_eq fun p => (aeval_map_algebraMap E u p).symm
  have hinj : Function.Injective (algebraMap E[X] N) := transcendental_iff_injective.1 hu
  have : FaithfulSMul E[X] N := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have h1 : IsIntegral k[X] w := by
    obtain ⟨p, hp, hpw⟩ := hi
    have hl : p.map (algebraMap _ N) ∈ lifts (algebraMap k[X] N) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      obtain ⟨q, hq⟩ := (Algebra.adjoin_singleton_eq_range_aeval k u).le (p.coeff n).2
      exact ⟨q, by rw [coeff_map]; exact hq⟩
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl (hp.map _)
    exact ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, ← eval₂_eq_eval_map, hpw]⟩
  let : Algebra (FractionRing E[X]) N := FractionRing.liftAlgebra _ _
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff E w).1 hw
  have h2 : w = algebraMap (FractionRing E[X]) N (algebraMap E[X] _ r / algebraMap E[X] _ s) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; exact hrs
  have h3 : IsIntegral E[X] w := h1.tower_top
  rw [h2, CompatibilityTheory.isIntegral_algebraMap_iff (RingHom.injective _)] at h3
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hQ, ← IsScalarTower.algebraMap_apply] at h2
  rw [h2, CompatibilityTheory.isIntegral_algebraMap_iff hinj, isIntegral_iff_isIntegral_coeff] at h1
  have hl : Q ∈ lifts (algebraMap k E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact (h1 n).mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)
  obtain ⟨q, rfl⟩ := (mem_lifts _).1 hl
  rw [h2]
  change aeval u (q.map (algebraMap k E)) ∈ _
  rw [aeval_map_algebraMap]
  exact algebra_adjoin_le_adjoin k {u} (aeval_mem_adjoin_singleton k u)

section
variable {k N : Type} [Field k] [Field N] [Algebra k N] {x y : N} {c c' : k}

theorem mem_and_mem_of_add_smul_mem (S : IntermediateField k N) (h : c ≠ c') (h1 : x + c • y ∈ S) (h2 : x + c' • y ∈ S) : x ∈ S ∧ y ∈ S := by
  have hy : y ∈ S := by
    have := S.smul_mem (x := (c - c')⁻¹) (sub_mem h1 h2)
    rwa [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h), one_smul] at this
  refine ⟨?_, hy⟩
  simpa using sub_mem h1 (S.smul_mem (x := c) hy)

theorem transcendental_add_smul_of_algebraicIndependent (hxy : AlgebraicIndependent k ![x, y]) (h : c ≠ c') : Transcendental k⟮x + c' • y⟯ (x + c • y) := by
  intro ha
  obtain ⟨hx, hy⟩ := mem_and_mem_of_add_smul_mem ((algebraicClosure k⟮x + c' • y⟯ N).restrictScalars k) h (mem_algebraicClosure_iff.2 ha)
    ((algebraicClosure k⟮x + c' • y⟯ N).algebraMap_mem ⟨_, mem_adjoin_simple_self k _⟩)
  rw [mem_restrictScalars, mem_algebraicClosure_iff, isAlgebraic_adjoin_iff] at hx hy
  have hI : (AlgebraicIndependent.matroid k N).Indep (Set.range ![x, y]) := hxy.to_subtype_range
  have hs : Set.range ![x, y] ⊆ (AlgebraicIndependent.matroid k N).closure {x + c' • y} := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hx, hy]
  have h1 := hI.encard_le_eRk_of_subset hs
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := hxy.injective.encard_range.ge.trans (h1.trans (Matroid.eRk_le_encard _ _))
  simp at h2

theorem mem_adjoin_add_smul_of_mem_adjoin (E : Type) [Field E] [Algebra k E] [Algebra E N] [IsScalarTower k E N] (h : c ≠ c') {T : Set N}
    (hT : ∀ w ∈ T, ∃ e, algebraMap E N e = w) (hv : x + c' • y ∈ T) {z : N} (hz : z ∈ adjoin k⟮x, y⟯ T) : z ∈ E⟮x + c • y⟯ := by
  have hS : T ⊆ E⟮x + c • y⟯.restrictScalars k := fun w hw => by
    obtain ⟨e, rfl⟩ := hT w hw
    exact E⟮x + c • y⟯.algebraMap_mem e
  obtain ⟨hx, hy⟩ := mem_and_mem_of_add_smul_mem (E⟮x + c • y⟯.restrictScalars k) h (mem_adjoin_simple_self E _) (hS hv)
  have hK : k⟮x, y⟯ ≤ E⟮x + c • y⟯.restrictScalars k := adjoin_le_iff.2 (by rintro _ (rfl | rfl); exacts [hx, hy])
  have h2 : adjoin k⟮x, y⟯ T ≤ extendScalars hK := adjoin_le_iff.2 hS
  exact h2 hz
end

theorem zl : PencilMembersRelativelyClosed := by
  intro k N _ _ _ _ _ x y hfg hxy
  have : Algebra.EssFiniteType k N := fg_top_iff.1 hfg
  have : Algebra.EssFiniteType k⟮x, y⟯ N := .of_comp k _ N
  have := finite_of_isAlgebraic_of_essFiniteType k⟮x, y⟯ (algebraicClosure k⟮x, y⟯ N) N
  have := Field.finite_intermediateField_of_exists_primitive_element k⟮x, y⟯ (algebraicClosure k⟮x, y⟯ N)
    (Field.exists_primitive_element _ _)
  let G : k → IntermediateField k⟮x, y⟯ N := fun c => adjoin k⟮x, y⟯ (algebraicClosure k⟮x + c • y⟯ N : Set N)
  refine Set.Finite.of_finite_image (f := G) ?_ ?_
  · refine (Set.finite_range (IntermediateField.lift (F := algebraicClosure k⟮x, y⟯ N))).subset ?_
    rintro _ ⟨c, -, rfl⟩
    have hle : G c ≤ algebraicClosure k⟮x, y⟯ N := by
      refine adjoin_le_iff.2 fun z hz => ?_
      have h0 : k⟮x + c • y⟯ ≤ k⟮x, y⟯ := adjoin_simple_le_iff.2
        (add_mem (subset_adjoin _ _ (by simp)) (IntermediateField.smul_mem _ (subset_adjoin _ _ (by simp))))
      exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 hz).tower_top_of_subalgebra_le h0)
    exact ⟨_, lift_restrict hle⟩
  · intro c hc c' _ hG
    by_contra h
    refine hc (eq_bot_iff.2 fun z hz => ?_)
    have : IsScalarTower k (algebraicClosure k⟮x + c' • y⟯ N) N := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h1 : z ∈ G c' := hG ▸ subset_adjoin _ _ hz
    have h2 := mem_adjoin_add_smul_of_mem_adjoin (algebraicClosure k⟮x + c' • y⟯ N) h (fun w hw => ⟨⟨w, hw⟩, rfl⟩)
      ((algebraicClosure k⟮x + c' • y⟯ N).algebraMap_mem ⟨_, mem_adjoin_simple_self k _⟩) h1
    have h3 := mem_adjoin_of_isAlgebraic_of_transcendental_key k (algebraicClosure k⟮x + c' • y⟯ N) N (transcendental_add_smul_of_algebraicIndependent hxy h).algebraicClosure h2
      (mem_algebraicClosure_iff.1 hz)
    exact mem_bot.2 ⟨⟨z, h3⟩, rfl⟩

def ZL' : Prop :=
  ∀ (k N : Type) [Field k] [Field N] [Algebra k N] [IsAlgClosed k] [CharZero k],
    (⊤ : IntermediateField k N).FG → ∀ x y : N, AlgebraicIndependent k ![x, y] →
      {c : k | ¬ ∀ z : N, IsAlgebraic (IntermediateField.adjoin k {x + c • y}) z →
        z ∈ IntermediateField.adjoin k {x + c • y}}.Finite

example : ZL' ↔ PencilMembersRelativelyClosed := by
  have e : ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (L : IntermediateField k N),
      (∀ z : N, IsAlgebraic L z → z ∈ L) ↔ algebraicClosure L N = ⊥ := by
    intro k N _ _ _ L
    rw [eq_bot_iff]
    refine forall_congr' fun z => imp_congr mem_algebraicClosure_iff.symm ?_
    rw [mem_bot]
    exact ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩
  constructor
  · intro h k N _ _ _ _ _ x y h1 h2
    simpa only [e] using h k N h1 x y h2
  · intro h k N _ _ _ _ _ h1 x y h2
    simpa only [e] using h k N x y h1 h2

end ProPGrothendieck.HigherDimensionalSources
