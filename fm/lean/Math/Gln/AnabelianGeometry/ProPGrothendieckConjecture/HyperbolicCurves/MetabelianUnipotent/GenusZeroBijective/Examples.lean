import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.GenusZeroBijective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CompleteCurvesBijective.TwistExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.GenusZeroExamples

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_cuspidal_model_over_finite_extension {L : IntermediateField (Qb p) X.Ω} {C} {Q : Type} [Group Q] [TopologicalSpace Q] {h : Ge L →* Q} (G : IsProPCurveGroup p C h) :
    ∃ (A : IntermediateField ℚ_[p] X.Ω) (M : IntermediateField A X.Ω) (D : _) (k : Ge M →* Q), ProPGrothendieck.IsSubPadic p A ∧ ProPGrothendieck.Cv M D ∧ Continuous k ∧ Function.Surjective k ∧ k.ker = MaxProPUnramifiedKernel M D p ∧
      (∀ x : X.Ω, IsAlgebraic (Qb p) x ↔ IsAlgebraic A x) ∧ adjoin (Qb p) (M : Set X.Ω) = L ∧ ∀ u : Ge L, ∃ v : Ge M, (∀ x, v.1 x = u.1 x) ∧ k v = h u := by
  have cv := G.1
  have := cv.2.2.2.1
  obtain ⟨A, M, D, fin, cw, eL, dc⟩ := exists_model_over_finite_extension ℚ_[p] cv.1 cv.2.1 cv.2.2.2.2
  have := cw.2.2.2.1
  have := charZero_ambientField (X := X)
  have al : ∀ x : X.Ω, IsAlgebraic (Qb p) x ↔ IsAlgebraic A x := fun x => ⟨fun o => (o.restrictScalars ℚ_[p]).tower_top A, fun o => (o.restrictScalars ℚ_[p]).tower_top _⟩
  have pl : ∀ V : ValuationSubring X.Ω, IsPlaceTrivialOnConstants (Qb p) V ↔ IsPlaceTrivialOnConstants A V := fun V => by simp only [IsPlaceTrivialOnConstants, al]
  let i : M →+* L := (algebraMap M X.Ω).codRestrict L fun x => eL.le (subset_adjoin _ _ x.2)
  have fx : ∀ s : X.Ω ≃ₐ[M] X.Ω, (∀ a, s (algebraMap (Qb p) X.Ω a) = algebraMap _ X.Ω a) → ∀ x ∈ L, s x = x := fun s o x m =>
    (eL.ge.trans (adjoin_le_iff.2 fun y n => s.commutes ⟨y, n⟩ : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id X.Ω)).toIntermediateField o)) m
  obtain ⟨ρ, r1, r2, r0, -, r4⟩ := klR (L := M) (C := D) al i fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (fx s.1 fun a => (mem_Ge_iff_fixes_algebraic M _).1 s.2 _ ((al _).1 (isAlgebraic_algebraMap a)))
  have := compactSpace_Ge M
  have := compactSpace_Ge L
  have nu : ∀ t, ρ t ∈ MaxProPUnramifiedKernel M D p ↔ t ∈ MaxProPUnramifiedKernel L C p := fun t => by
    have r3 : ρ ⁻¹' klJ M D = klJ L C := Set.ext fun t => exists_congr fun V => by
      simp only [← pl, r0]
      exact and_congr_right fun v => and_congr_left' (dc V v).not
    rw [klP, klP]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  let e := MulEquiv.ofBijective ρ ⟨r2, r5⟩
  have ke : ∀ u, h.comp e.symm.toMonoidHom (ρ u) = h u := fun u => congrArg h (e.symm_apply_apply u)
  exact ⟨A, M, D, h.comp e.symm.toMonoidHom, vs_holds₂ p ℚ_[p] A (fg_top_iff.2 inferInstance) subPadic_self, cw,
    G.2.1.comp (r1.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)), G.2.2.1.comp e.symm.surjective,
    Subgroup.ext (r5.forall.2 fun t => by rw [nu, MonoidHom.mem_ker, ke, ← G.2.2.2, MonoidHom.mem_ker]), al, eL, fun u => ⟨ρ u, r0 u, ke u⟩⟩
theorem genusZeroBijectiveExamples_holds : GenusZeroBijectiveExamples := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, y, hy⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have := isAlgebraic_adjoin_transcendental hy
  have := charZero_ambientField (X := X)
  obtain ⟨Q, _, _, _, _, k, G⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces hy (prodSubSixConstants y))
  obtain ⟨L, li, la, lk⟩ := exists_linearIndependent_kummer_classes hy G
  obtain ⟨E, N, D, k', sp, cv, k1, k2, k3, al, eL, kh⟩ := exists_cuspidal_model_over_finite_extension G
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have ln : ∃ t, adjoin E {t} ⊔ algebraicClosure E X.Ω = N ⊔ algebraicClosure E X.Ω :=
    ⟨y, toSubfield_injective (by rw [adjoin_sup_algebraicClosure_toSubfield E al, ← eL, ← adjoin_sup_algebraicClosure_toSubfield E al, adjoin_self])⟩
  refine ⟨fun H => H p E X.Ω Q Q N N D D k' k' muE hp sp cv cv k1 k2 k3 k1 k2 k3 ln ⟨L, li, la⟩ (fun _ _ => mu_mu rfl) continuous_metabelianPolynomialFunctions (fun l _ o => Subtype.ext (funext o))
    (fun m c a => ⟨⟨m, mu_ad c a⟩, a, fun _ => rfl⟩) rfl (identity_unipotent_invariant k2), fun H => ?_⟩
  have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (by exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq Nat.prime_two).2 hp))
  obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u2.unit
  obtain ⟨g, gt, rfl⟩ := exists_apply_eq_self_and_res_eq hy σ
  have A : ∀ g : X.Au, g y = y → ∃ (φ : Q →* Q) (Γ : Ge (Qb p)⟮y⟯ →* Ge (Qb p)⟮y⟯), Continuous φ ∧ (∀ u, φ (k u) = k (Γ u)) ∧ ∀ u x, u.1 (g x) = g ((Γ u).1 x) := fun g gt => by
    obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g (aut_mem_adjoin_of_fixes_generator g gt)
    obtain ⟨φ, c', e'⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G (k.comp Γ) (G.2.1.comp c) fun n o => G.2.2.2.ge (map_mem_maxProPUnramifiedKernel_puncturePlaces (prodSubSixConstants_mem_adjoin y) (prodSubSixConstants_mem_adjoin y) g (by simp [prodSubSixConstants, gt]) Γ c e o)
    exact ⟨φ, Γ, c', e', e⟩
  obtain ⟨α, Γ, c, e, f⟩ := A g gt
  obtain ⟨β, Δ, c', e', f'⟩ := A g⁻¹ (g.symm_apply_eq.2 gt.symm)
  have ab : ∀ x, α (β x) = x := G.2.2.1.forall.2 fun u => by
    rw [e', e]
    exact congrArg k (Subtype.ext (AlgEquiv.ext fun x => g.injective ((f ..).symm.trans (g.symm_apply_eq.1 ((f' ..).symm.trans (congrArg u.1 (g.symm_apply_apply x)))))))
  have ba : ∀ x, β (α x) = x := G.2.2.1.forall.2 fun u => by
    rw [e, e']
    exact congrArg k (Subtype.ext (AlgEquiv.ext fun x => (g.symm_apply_eq.1 (f' ..).symm).trans ((f ..).symm.trans (congrArg u.1 (g.apply_symm_apply x)))))
  obtain ⟨j, ⟨θ, a, b, d⟩, -⟩ := H p E X.Ω Q Q N N D D k' k' (fun x => muE (α x)) hp sp cv cv k1 k2 k3 k1 k2 k3 ln ⟨L, li, la⟩ (fun _ _ => mu_mu (map_mul α _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp c)
    (fun l _ o => Subtype.ext (funext fun x => (congrArg l.1 (ab x).symm).trans (o _))) (fun m c a =>
      have a' : ∀ x y, m (β (x * y)) = m (β x) + m (β y) := fun x y => by rw [map_mul, a]
      ⟨⟨_, mu_ad (c.comp c') a'⟩, a', fun x => congrArg m (ba x)⟩) rfl
  let η : X.Ω ≃ₐ[Qb p] X.Ω := .ofRingEquiv (f := θ.toRingEquiv) fun x => a _ ((al _).1 (isAlgebraic_algebraMap x))
  obtain ⟨Λ, -, n⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := (Qb p)⟮y⟯) (η.restrictScalars ℚ_[p]) fun x o => (eL.ge.trans (adjoin_le_iff.2 fun z o => eL.le (subset_adjoin _ _
    (show θ z ∈ N from (b ⟨z, o⟩).symm ▸ (j ⟨z, o⟩).2)) : _ ≤ (Qb p)⟮y⟯.comap η.toAlgHom)) o
  refine twist_apply_coordinate_ne hy g (η.restrictScalars ℚ_[p]) (fun a j o => ?_) η.commutes (fun u => ⟨_, _, f u, n u, fun i => lk i _ _ ?_⟩) gt
  · rw [← c_res_eq_apply_c, padicCyclotomicChar_bar j a o, hσ, u2.unit_spec, ← Nat.cast_two, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]
  obtain ⟨t, t1, t2⟩ := kh u
  obtain ⟨t', t3, t4⟩ := kh (Λ u)
  rw [← e, ← t2, ← t4]
  exact d t t' (fun x => by rw [t1, t3]; exact n u x) _ (la i)
end ProPGrothendieck.HyperbolicCurves
