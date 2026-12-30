import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacyCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem exists_canonical_generator_cg {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω} {n : ℕ} (hL : IsFunctionFieldOfGenus (Qb p) L n) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : ∃ s, IsCanonicalInertiaGenerator X L V s := by
  have := isAlgebraic_of_gn hL
  have := isGalois_of_isAlgebraic_ambient (L := L)
  obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) V).1 v
  obtain ⟨_, _, _, -⟩ := hL
  obtain ⟨γ, h1, h2⟩ := CurveSurfaceGroup.exists_canonicalGenerator p (ε := X.ζ) X.ep e
  have q : (V.valuation.comap (algebraMap L X.Ω)).IsEquiv b.1.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation, ← e]
    ext z
    exact V.valuation_le_one_iff _
  refine ⟨_, (algEquivMulEquivFixing X L γ).2, smul_valuationSubring_eq_iff₂.2 fun f => (h1.2 f).symm, fun u m r hu hr => ?_⟩
  by_cases u0 : u = 0
  · rw [u0] at hr
    rw [eq_zero_of_pow_eq_zero hr]; simp
  · exact h2 ⟨u, hu.1⟩ m r ⟨fun h => u0 (congrArg Subtype.val h), q.lt_one_iff_lt_one.1 hu.2.1, fun a ha => (q _ _).1 (hu.2.2 a a.2 (q.lt_one_iff_lt_one.2 ha))⟩ hr
theorem apply_mul_flag_eq_of_vertex_invariant {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) {A : Type} [TopologicalSpace A] [T2Space A] (b : Fin S.k × Bool)
    {φ : Q → A} (h1 : Continuous φ) (h2 : ∀ f, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)), φ (f * S.π (S.vx b) s) = φ f) (f : Q) (a : Multiplicative ℤ_[p]) : φ (f * S.y b a) = φ f := by
  obtain ⟨m0, m1, -, -, m2⟩ := S.marking₂ b
  obtain ⟨s, hs⟩ := exists_canonical_generator_cg (S.curveCondition (S.vx b)).2 m0.1
  have k (n : ℕ) : φ (f * S.y b (.ofAdd ((n : ℤ_[p]) * (S.u (S.vx b) : ℤ_[p])))) = φ f := by
    induction n with
    | zero => simp
    | succ n h => rw [Nat.cast_succ, add_mul, one_mul, ofAdd_add, map_mul, ← mul_assoc, ← m2 s hs, h2 _ s hs.1, h]
  have c : Continuous fun z : ℤ_[p] => φ (f * S.y b (.ofAdd (z * (S.u (S.vx b) : ℤ_[p])))) :=
    h1.comp (continuous_const.mul (m1.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const))))
  have := PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => φ (f * S.y b (.ofAdd (z * (S.u (S.vx b) : ℤ_[p])))) = φ f)
    (a.toAdd * ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ)) (isClosed_eq c continuous_const) k
  simpa using this
end ProPGrothendieck.SurfaceActionWeightCriterion
