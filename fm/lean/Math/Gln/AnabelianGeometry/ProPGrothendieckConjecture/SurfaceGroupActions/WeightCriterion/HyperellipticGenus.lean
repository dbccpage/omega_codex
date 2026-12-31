import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
open Polynomial
theorem algebraicClosure_adjoin_sqrt_eq_bot {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {x y : Ω} (hx : Transcendental k x) [Algebra.IsAlgebraic k⟮x⟯ Ω]
    [Algebra.IsAlgebraic (algebraicClosure k Ω)⟮x⟯ Ω] (h2 : y ^ 2 ∈ k⟮x⟯) (h1 : y ∉ (algebraicClosure k Ω)⟮x⟯) : algebraicClosure k (adjoin k (insert y {x})) = ⊥ := by
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := isGalois_curveField_algClosure k⟮x⟯
  have := isGalois_curveField_algClosure (algebraicClosure k Ω)⟮x⟯
  have pm : ∀ t : Ω ≃+* Ω, (∀ c, t (algebraMap k Ω c) = algebraMap k Ω c) → t x = x → t y = y ∨ t y = -y := fun t a b =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow]; exact ringEquiv_fixes_adjoin_of_fixes_generators t {x} a (by simpa using b) _ h2)
  obtain ⟨s, hs⟩ : ∃ s : Ω ≃ₐ[(algebraicClosure k Ω)⟮x⟯] Ω, s y ≠ y := by
    by_contra h
    push Not at h
    obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2 h
    exact h1 z.2
  have sc : ∀ c, IsAlgebraic k c → s c = c := fun c hc => s.commutes (algebraMap (algebraicClosure k Ω) _ ⟨c, mem_algebraicClosure_iff.2 hc⟩)
  have sx : s x = x := s.commutes ⟨x, mem_adjoin_simple_self _ x⟩
  have sy : s y = -y := (pm s.toRingEquiv (fun c => sc _ (isAlgebraic_algebraMap c)) sx).resolve_left hs
  refine bot_unique fun c hc => ?_
  have ca : IsAlgebraic k (c : Ω) := IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hc)
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k⟮x⟯) (c : Ω)).2 fun t => by
    have tc : ∀ c, t (algebraMap k Ω c) = algebraMap k Ω c := (t.restrictScalars k).commutes
    have tx : t x = x := t.commutes ⟨x, mem_adjoin_simple_self _ x⟩
    rcases pm t.toRingEquiv tc tx with (h : t y = y) | (h : t y = -y)
    · exact ringEquiv_fixes_adjoin_of_fixes_generators t.toRingEquiv _ tc (by simp [h, tx]) _ c.2
    · rw [← sc (t c) (ca.algHom (t.restrictScalars k).toAlgHom)]
      exact ringEquiv_fixes_adjoin_of_fixes_generators (t.toRingEquiv.trans s.toRingEquiv) _ (fun c => by simp [tc, sc _ (isAlgebraic_algebraMap c)]) (by simp [h, tx, sx, sy]) _ c.2
  have : z ∈ algebraicClosure k k⟮x⟯ := mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 (show IsAlgebraic k (algebraMap _ Ω z) from hz ▸ ca))
  rw [algebraicClosure_adjoin_transcendental_eq_bot hx] at this
  obtain ⟨a, rfl⟩ := mem_bot.1 this
  exact mem_bot.2 ⟨a, Subtype.ext hz⟩

theorem notMem_adjoin_and_gn_of_sq_eq_pow_sub_one {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {x y : Ω} (hx : Transcendental k x) {r : ℕ}
    (hy : y ^ 2 = x ^ (2 * r + 1) - 1) : y ∉ k⟮x⟯ ∧ IsFunctionFieldOfGenus k (adjoin k (insert y {x})) r := by
  have hd : (X ^ (2 * r + 1) - C 1 : k[X]).natDegree = 2 * r + 1 := natDegree_X_pow_sub_C
  have hsep : (X ^ (2 * r + 1) - C 1 : k[X]).Separable := separable_X_pow_sub_C 1 (Nat.cast_ne_zero.2 (by omega)) one_ne_zero
  let φ := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (RatFunc k) Ω := ((algebraMap k⟮x⟯ Ω).comp φ.toRingEquiv.toRingHom).toAlgebra
  have l : IsScalarTower k (RatFunc k) Ω := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap k⟮x⟯ Ω (φ _)
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have e : y ^ 2 = algebraMap (RatFunc k) Ω (algebraMap k[X] (RatFunc k) (X ^ (2 * r + 1) - C 1)) := by
    change _ = algebraMap k⟮x⟯ Ω (φ _)
    rw [RatFunc.algEquivOfTranscendental_algebraMap, hy]
    simp
  constructor
  · intro h
    obtain ⟨f, hf⟩ := φ.surjective ⟨y, h⟩
    refine FunctionFieldAdelesRiemannRoch.in_no_sqrt hd f ((algebraMap (RatFunc k) Ω).injective ?_)
    rw [← e, map_pow]
    exact congrArg (fun z : k⟮x⟯ => (z : Ω) ^ 2) hf
  · have E : (RatFunc k)⟮y⟯.restrictScalars k = adjoin k (insert y {x}) := by
      rw [restrictScalars_adjoin_of_algEquiv φ rfl, adjoin_adjoin_left, Set.union_comm]; rfl
    have : FiniteDimensional (RatFunc k) (RatFunc k)⟮y⟯ := adjoin.finiteDimensional (IsIntegral.of_pow two_pos (e ▸ isIntegral_algebraMap))
    rw [← E]
    have G : IsFunctionFieldOfGenus k (RatFunc k)⟮y⟯ r := ⟨_, this, inferInstance, FunctionFieldAdelesRiemannRoch.in_main (y := AdjoinSimple.gen _ y) hsep hd (Subtype.ext e)
      (lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl))⟩
    exact G

theorem curveWithInvolutionExists_holds : CurveWithInvolutionExists := by
  intro k _ _ r
  let Ω := AlgebraicClosure (RatFunc k)
  have : Algebra.IsAlgebraic k[X] (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors k[X])
  have h1 : Algebra.trdeg k Ω = 1 := by
    rw [← trdeg_add_eq k (RatFunc k) (A := Ω), ← trdeg_add_eq k k[X] (A := RatFunc k), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero]
  have h2 : Algebra.trdeg (algebraicClosure k Ω) Ω = 1 := by rwa [← trdeg_add_eq k (algebraicClosure k Ω) (A := Ω), trdeg_eq_zero, zero_add] at h1
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (h2 ▸ one_ne_zero : Algebra.trdeg (algebraicClosure k Ω) Ω ≠ 0)).transcendental
  have hx' : Transcendental k x := fun h => hx (h.tower_top _)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ (2 * r + 1) - 1) two_pos
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨g1, g2⟩ := notMem_adjoin_and_gn_of_sq_eq_pow_sub_one hx hy
  have m := mem_adjoin_simple_self k x
  have y2 : y ^ 2 ∈ k⟮x⟯ := hy ▸ sub_mem (pow_mem m _) (one_mem _)
  have hle : k⟮x⟯ ≤ adjoin k (insert y {x}) := adjoin.mono _ _ _ (Set.subset_insert _ _)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ m hx').2
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ (mem_adjoin_simple_self _ x) hx).2
  have hL : Cv (adjoin k (insert y {x})) ∅ := ⟨fg_adjoin_of_finite (by simp), (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ (hle m) hx').1, algebraicClosure_adjoin_sqrt_eq_bot hx' y2 g1, (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ (hle m) hx').2, Set.finite_empty⟩
  refine ⟨Ω, _, _, inferInstance, _, _, hle, relfinrank_adjoin_insert_sqrt_eq_two _ y2 fun h => g1 ?_, Cv_of_le_of_trdeg_eq_one hL hle (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ m hx').1, hL, ?_⟩
  · rw [← constantExtension_adjoin_eq_adjoin_algebraicClosure]; exact subset_adjoin _ _ h
  · intro _ _
    rw [constantExtension_adjoin_eq_adjoin_algebraicClosure]; exact g2
end ProPGrothendieck.SurfaceActionWeightCriterion
