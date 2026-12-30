import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.PoleExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenusZeroBijective.Examples

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SeriesGrowthTranscendence
theorem openTargetSubPadicExample_holds : OpenTargetSubPadicExample := by
  intro p hq hp H
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, x, hx⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have := charZero_ambientField (X := X)
  have c0 := cv_adjoin_puncturePlaces hx x
  have cv : ProPGrothendieck.Cv (Qb p)⟮x⟯ ∅ := ⟨c0.1, c0.2.1, c0.2.2.1, c0.2.2.2.1, Set.finite_empty⟩
  have ti := exists_inertia_moving_prime_pow_root (x := x) (y := x) hx
  rw [Set.pair_eq_singleton] at ti
  have m := mem_adjoin_simple_self (Qb p) x
  obtain ⟨Q, _, _, _, _, k, G⟩ := exists_isProPCurveGroup (curve_polesOfSet_of_finite (S := insertInvSubNat x 7) cv (((Set.finite_Iio 7).image _).insert _))
  choose V s n v1 v2 v3 v4 using fun a : ℕ => ti a
  have v5 : ∀ a : ℕ, (x - X.c a)⁻¹ ∉ V a := fun a => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (v2 a)).resolve_left (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero hx a).1 0).2
  obtain ⟨E, N, D, k', sp, cw, k1, k2, k3, al, eL, kh⟩ := exists_cuspidal_model_over_finite_extension G
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have pl : ∀ a, ProPGrothendieck.IsPlaceTrivialOnConstants E (V a) := fun a => ⟨(v1 a).1, fun z o => (v1 a).2 z ((al z).2 o)⟩
  have cs : ∀ D', k'.ker = ProPGrothendieck.MaxProPUnramifiedKernel N D' p → ∀ a < 7, (V a).comap (algebraMap N X.Ω) ∈ D' := fun D' e a o => by_contra fun t => by
    obtain ⟨l, -, b⟩ := exists_kummer_class_roots_sub_const G hx m o
    obtain ⟨r, d⟩ := IsAlgClosed.exists_pow_nat_eq (x - X.c a) (NeZero.pos (p ^ n a))
    obtain ⟨w, w1, w2⟩ := kh (s a)
    refine v4 a r d (b _ 1 ?_ _ r d)
    rw [← w2, e.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ (pl a) t w fun z y => (w1 z).symm ▸ v3 a z y), map_one]
  have fx : ∀ u ∈ ProPGrothendieck.Ge N, ∀ z ∈ (Qb p)⟮x⟯, u z = z := fun u o z y =>
    (eL.ge.trans (adjoin_le_iff.2 fun y n => u.commutes ⟨y, n⟩ : _ ≤ (RingHom.eqLocusField u.toRingEquiv.toRingHom (.id X.Ω)).toIntermediateField
      fun a : Qb p => (mem_Ge_iff_fixes_algebraic N _).1 o _ ((al _).1 (isAlgebraic_algebraMap a)))) y
  exact H p E X.Ω Q Q N N D D k' k' muE hp sp cw cw k1 k2 k3 k1 k2 k3
    ⟨0, 7, Fin.elim0, fun i => V i, linearIndependent_empty_type (ι := Fin 0), (·.elim0), fun i => ⟨pl i, cs D k3 i i.2, fun j u o e => Fin.ext (nat_eq_of_valuation_lt_one_of_inv_notMem (v1 i) (v2 i) fun t => v5 j (e.le
      ((congrArg (· ∈ V i) (fx u o _ (insertInvSubNat_subset m 7 (.inr ⟨j, j.2, rfl⟩)))).mpr t)))⟩, .inl ⟨by omega, le_rfl⟩⟩
    (fun _ _ => mu_mu rfl) continuous_metabelianPolynomialFunctions (fun l _ o => Subtype.ext (funext o)) rfl (fun e => cs ∅ e 0 (by omega)) (identity_unipotent_invariant k2)
end ProPGrothendieck.HyperbolicCurves
