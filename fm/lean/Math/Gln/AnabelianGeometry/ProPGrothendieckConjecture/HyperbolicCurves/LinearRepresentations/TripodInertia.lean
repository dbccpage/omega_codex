import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InnerAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower
theorem exists_tripod_inertia_moving_element (p : ℕ) [Fact p.Prime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (t : Ω) (C : Set (ValuationSubring (Qb p)⟮t⟯)) (V : ValuationSubring Ω) (s : ProPGrothendieck.Ge (Qb p)⟮t⟯),
    ProPGrothendieck.Cv _ C ∧ (∃ x y : ProPGrothendieck.Ge (Qb p)⟮t⟯, x * y * x⁻¹ * y⁻¹ ∉ NuS _ C {p}) ∧ ProPGrothendieck.IsPlaceTrivialOnConstants (Qb p) V ∧ V.comap (algebraMap _ Ω) ∉ C ∧ (∀ x ∈ V, V.valuation (s.1 x - x) < 1) ∧ ∃ r, s.1 r ≠ r := by
  have hq : p.Prime := Fact.out
  obtain ⟨X, t, ht⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have m := mem_adjoin_simple_self (Qb p) t
  obtain ⟨u, v, n⟩ := exists_commutator_notMem_nu_of_units ht m (fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).1) fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).2
  obtain ⟨V, s, pl, lt, i, hs⟩ := exists_inertia_map_root_eq_zeta_mul ht 2
  have le : NuS _ (puncturePlaces _ t) {p} ≤ ProPGrothendieck.MaxProPUnramifiedKernel (Qb p)⟮t⟯ (puncturePlaces _ t) p := sInf_le_sInf fun U ⟨a, b, ⟨k, d⟩, e⟩ => ⟨a, b, fun q w z =>
    (Nat.prime_dvd_prime_iff_eq w hq).1 (w.dvd_of_dvd_pow (d ▸ z)), e⟩
  have un : ∀ b : Qb p, b ≠ 0 → V.valuation (t - X.c 2 + X.c b) = 1 := fun b o => by
    have e : V.valuation (X.c b) = 1 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ ((map_ne_zero _).2 o)).2 ⟨pl.2 _ (isAlgebraic_algebraMap b), pl.2 _ (isAlgebraic_algebraMap b).inv⟩
    rw [V.valuation.map_add_eq_of_lt_right (e ▸ lt), e]
  have u1 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ (transcendental_sub_const_and_ne_zero ht 0).2).1 (by simpa using un 2 two_ne_zero)
  have u2 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ (transcendental_sub_const_and_ne_zero (transcendental_sub_one ht) 0).2).1 (by rw [← un 1 one_ne_zero, map_ofNat, map_one]; congr 1; ring)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t - X.c 2) (NeZero.pos (p ^ 1))
  refine ⟨X.Ω, _, _, inferInstance, t, puncturePlaces _ t, V, s, cv_adjoin_puncturePlaces ht t, ⟨u⁻¹, v⁻¹, fun o => n (by simpa [mul_assoc] using le o)⟩, pl, (comap_notMem_iff_isPlaceOffPunctures m pl).2 ⟨pl, ?_⟩, i, r, fun e => ?_⟩
  · rintro x (rfl | rfl | rfl)
    exacts [u1.1, u1.2, u2.2]
  · rw [hs 1 r hr, mul_eq_right₀ (fun z => (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero ht 2).1 0).2 (by rw [← hr, z, zero_pow (NeZero.ne _)])), map_eq_one_iff _ X.c.injective] at e
    exact (X.ep 1).1.ne_one (by simpa using hq.one_lt) e
theorem tripod_inertia_holds : ProPGrothendieck.HyperbolicCurves.MT' := by
  intro p hq p2 H
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨Ω, _, _, _, t, C, V, s, ⟨fg, td, -, _, fi⟩, na, pl, nc, i, r, hr⟩ := exists_tripod_inertia_moving_element p
  have g : IsGaloisOverSubPadic p (Qb p) := ⟨ℚ_[p], _, _, inferInstance, ℚ_[p], _, _, fg_top _ _, ⟨.id _⟩⟩
  obtain ⟨Ω', _, _, _, J, h⟩ := u0_of auxiliaryStatement_holds₃ trivialCentraliserInfiniteImageUp_holds tracesFixedStatement_holds p .univ (Qb p) Ω _ C p2 trivial g fg td fi na
  obtain ⟨M, D, u⟩ := h _ le_rfl
  obtain ⟨fg', -, na', -⟩ := u4_holds p .univ (Qb p) Ω _ C p2 trivial g fg td fi na (.inr rfl) Ω' _ J M D u
  obtain ⟨τ, a, b, c⟩ := u1_of auxiliaryStatement_holds₃ trivialCentraliserInfiniteImageUp_holds tracesFixedStatement_holds r1p_holds p .univ (Qb p) Ω _ C p2 trivial g fg td fi na (.inr rfl) Ω' _ J M D u V s pl nc i
  obtain ⟨-, hJ, e, td', al, fi', -⟩ := u
  have : CharZero (Qb p)⟮t⟯ := algebraRat.charZero _
  have f : ∀ x ∈ M, τ x = x := fun x o => by
    rw [e] at o
    induction o using adjoin_induction with
    | mem x e => obtain ⟨y, o, rfl⟩ := e; exact b y o
    | algebraMap x => exact (a x).trans (congrArg _ (s.1.commutes x))
    | add _ _ _ _ a b => rw [map_add, a, b]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
    | inv _ _ a => rw [map_inv₀, a]
  have cv : ProPGrothendieck.Cv M D := by
    rw [AbsoluteGenusZero.adjoin_image_adjoin (algebraMap (Qb p) (Qb p)⟮t⟯) J fun z => hJ _ (isAlgebraic_algebraMap z), Set.image_singleton] at e
    subst e
    refine ⟨fg', td', (FinitelyGeneratedFields.Cv_adjoin_of_transcendental (J t) fun o => ?_).2.2.1, al, fi'⟩
    have := isAlgebraic_adjoin_simple o.isIntegral
    exact zero_ne_one (trdeg_eq_zero.symm.trans td')
  let σ : Ω' ≃ₐ[M] Ω' := { τ with commutes' := fun x => f x x.2 }
  have := H p _ Ω' M D σ rfl ((auxiliaryStatement_holds₃ p (Qb p) _ g).2 ((fg_top_iff ..).2 ((essFiniteType_iff ..).2 fg))) cv na' ⟨1, one_mem _, fun w o => by
    obtain ⟨v, _, q, k, -⟩ := c ⟨w, o⟩
    refine ⟨_, k, ?_⟩
    have : v.1 * σ = σ * w := AlgEquiv.ext fun x => (q x).1
    simp [← this]⟩
  exact hr ((algebraMap Ω Ω').injective ((a r).symm.trans (this ⟨_, (Algebra.IsAlgebraic.isAlgebraic (R := (Qb p)⟮t⟯) r).algebraMap⟩)))
end ProPGrothendieck.HyperbolicCurves
