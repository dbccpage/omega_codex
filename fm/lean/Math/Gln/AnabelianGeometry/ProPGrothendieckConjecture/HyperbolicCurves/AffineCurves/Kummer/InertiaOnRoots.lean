import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem exists_inertia_moves_root_at_zero {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {x r : X.Ω} {V : X.ValuationRings} (h : Transcendental (Qb p) x) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (l : V.valuation x < 1) (e : r ^ p ^ 1 = x) :
    ∃ g : X.Au, g x = x ∧ (∀ c, g (X.c c) = X.c c) ∧ g • V = V ∧ g r ≠ r := by
  have := isAlgebraic_adjoin_transcendental h
  have := charZero_ambientField (X := X)
  obtain ⟨s, i, o⟩ := (((kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p _ X.Ω _ _ _ rfl (transcendental_adjoinSimple_gen h) ep_rootsOfUnity).2.2 0 isAlgebraic_zero).2 V (Pl_Qb_iff_Pl_padic.2 v) (by simpa using l)).2.1 1
  refine ⟨restrictScalarsAut₂ s, s.1.commutes (AdjoinSimple.gen _ x), geometric_fixes_const s, smul_valuationSubring_eq_iff₂.2 fun z => ((SurfaceActionLimitTower.GeometricIsomorphismCriterion.inertia_iff_decomposition v _).1 i z).symm, fun n => ?_⟩
  have := (o 1 r (by simpa using e)).symm.trans n
  rw [((rootsOfUnity_holds p X.Ω).2 _ ep_rootsOfUnity).1, mul_eq_right₀ fun z => (transcendental_sub_const_and_ne_zero h 0).2 (by rw [← e, z, zero_pow (NeZero.ne _)]), map_eq_one_iff _ X.c.injective] at this
  exact (X.ep 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt) this
theorem inertia_on_roots_holds : ProPGrothendieck.HyperbolicCurves.MC' := by
  intro p hq hp H
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have ht := hw.pow hq.out.pos
  have := isAlgebraic_adjoin_transcendental ht
  have m := mem_adjoin_simple_self (Qb p) (w ^ p)
  have et : w ^ p ^ 1 = w ^ p := by rw [pow_one]
  obtain ⟨Q, _, _, _, _, k, G⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces ht (w ^ p))
  obtain ⟨_, _, t, B, π, mp, id'⟩ := existsUnramifiedContinuousMap_holds p X hp _ _ Q k G
  have fx : ∀ u : Ge (Qb p)⟮w ^ p⟯, restrictScalarsAut₂ u ∈ X.PointwiseFixingSubgroup (Qb p)⟮w ^ p⟯ := fun u => mem_Fx_iff_forall_apply_eq.2 fun z hz => u.1.commutes ⟨z, hz⟩
  have pk : ∀ u, π (restrictScalarsAut₂ u) = k u := fun u => by
    obtain ⟨u', a, b⟩ := id' _ (fx u)
    rw [← b, show u' = u from Subtype.ext (AlgEquiv.ext fun z => (a z).symm)]
  refine H p X hp Q ⟨t, B, _, π, mp⟩ rfl ⟨_, _, k, G, rfl, id'⟩ ?_ (w ^ p) ⟨ht, fun s hs => mem_Fx_iff_forall_apply_eq.1 hs.1 _ m, fun V v => or_iff_not_imp_right.2 fun n => ⟨v, ?_⟩⟩
  · obtain ⟨u, v, r, r1, r2⟩ := exists_not_commute_on_root_sub_one hw
    refine ⟨_, fx v, _, fx u, fun o => r2 ?_⟩
    simp only [pk, ← map_mul] at o
    exact (v * u).1.symm_apply_eq.1 (proP_kernel_fixes_iterated_root ht m et r1 (n := (v * u)⁻¹ * (u * v)) (G.2.2.2.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, o, inv_mul_cancel])))
  obtain ⟨g, g1, g2, g3, g4⟩ : ∃ g : X.Au, g (w ^ p) = w ^ p ∧ (∀ c, g (X.c c) = X.c c) ∧ g • V = V ∧ g w ≠ w := by
    rcases lt_or_gt_of_ne n with l | l
    · exact exists_inertia_moves_root_at_zero ht v l et
    · obtain ⟨g, a, b, c, d⟩ := exists_inertia_moves_root_at_zero (x := (w ^ p)⁻¹) (r := w⁻¹) (fun a => ht (IsAlgebraic.inv_iff.1 a)) v (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l) (by rw [inv_pow, et])
      exact ⟨g, inv_injective ((map_inv₀ g _).symm.trans a), b, c, fun e => d (by rw [map_inv₀, e])⟩
  obtain ⟨u, hu⟩ := exists_galois_adjoin_of_fixes_constants g g1 g2
  obtain rfl : restrictScalarsAut₂ u = g := AlgEquiv.ext hu
  exact ⟨_, fx u, g3, fun e => g4 (maxProPUnramifiedKernel_fixes_tripod_root ht m (.inl et) (G.2.2.2.le ((pk u).symm.trans e)))⟩
end ProPGrothendieck.HyperbolicCurves
