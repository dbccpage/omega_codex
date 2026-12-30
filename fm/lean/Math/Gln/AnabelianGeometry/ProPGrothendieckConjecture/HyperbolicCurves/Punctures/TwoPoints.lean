import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.HyperbolicTarget
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem exists_transcendental_padic : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
  obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
  have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
  rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
  simp
theorem not_forAllMapsToHyperbolicTarget_inertia (hp : p ≠ 2) : ¬ ForAllMapsToHyperbolicTarget fun q _ k z g => q = p → k → z → g := fun H => by
  obtain ⟨X, t, ht⟩ := exists_transcendental_padic (p := p)
  have := isAlgebraic_adjoin_transcendental ht
  have := charZero_ambientField (X := X)
  have m := mem_adjoin_simple_self (Qb p) t
  obtain ⟨Q, _, _, _, _, k, G'⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces ht t)
  have kk : ∀ a b, k a = k b → a⁻¹ * b ∈ MaxProPUnramifiedKernel _ (puncturePlaces _ t) p := fun a b e => G'.2.2.2.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])
  have na : ∃ x y : Q, x * y ≠ y * x := by
    obtain ⟨u, v, n⟩ := exists_commutator_notMem_nu_of_units ht m (fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).1) fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).2
    exact ⟨k v, k u, fun o => n (kk _ _ (by rwa [map_mul, map_mul]))⟩
  obtain ⟨_, _, pp⟩ := compact_totallyDisconnected_proP_of_qt _ (C := puncturePlaces _ t) ⟨G'.2.1, G'.2.2.1, G'.2.2.2.ge, G'.2.2.2 ▸ normal_map_Nu _ _ p⟩
  obtain ⟨T1, -, T⟩ := MarkedLine.kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p _ X.Ω _ _ _ rfl (transcendental_adjoinSimple_gen ht) ep_rootsOfUnity
  obtain ⟨l, l1, l2, l3⟩ := T1 t (transcendental_sub_const_and_ne_zero ht 0).2 fun s => s.1.commutes ⟨t, m⟩
  obtain ⟨⟨V, v, lt⟩, T⟩ := T 0 isAlgebraic_zero
  obtain ⟨-, su, T⟩ := T V v lt
  simp only [sub_zero, AdjoinSimple.coe_gen] at lt su T
  obtain ⟨s, i, z⟩ := su 1
  replace T := T Q (openSubgroup_index_eq_prime_pow_of_proP pp) k G'.2.1 s
  obtain ⟨E, E1, E2, -⟩ := T s 1 i i z z
  have he : ∀ (s : Ge (Qb p)⟮t⟯) a, FinitelyGeneratedFields.In V s.1 → MovesRootsByKummerValue p (fun m => X.c (X.ζ m)) a s.1 t → k s = E (.ofAdd a) := fun s' a i' z' => by
    obtain ⟨pw, -, b, -⟩ := padicPowers_holds₄ p Q (openSubgroup_index_eq_prime_pow_of_proP pp)
    exact ((b ..).1 (T s' a i i' z z')).trans ((b ..).1 ⟨E, E1, E2, rfl⟩).symm
  have W := weight_zero_vanish_on_inertia hp ht v k E E1 he su
  obtain ⟨L, L1, L2⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G' l l1 (maxProPUnramifiedKernel_le_ker_of_inertia_trivial l l1 fun V v o => l3 V v (valuation_eq_one_and_valuation_sub_one_eq_one ht ((comap_notMem_iff_isPlaceOffPunctures m v).1 o)).1)
  have L3 : L (E (.ofAdd 1)) = .ofAdd 1 := by rw [E2, L2, (l2 ..).1 z, ofAdd_toAdd]
  obtain ⟨j, ⟨θ, a, b⟩, -⟩ := H p X.Ω Q Q _ _ _ _ k k (E.comp L) hp G' G' (E1.comp L1) na rfl
    (fun O ψ o => (show pl p (E.comp L) O.toSubgroup ψ = 0 from funext fun u => W O (L u).toAdd u.2 o) ▸ zero_mem _)
    ⟨⊤, fun u => zC p (L u).toAdd, continuous_zC₃.comp (continuous_toAdd.comp (L1.comp continuous_subtype_val)), by simp, fun o => by
      have : zC p (L (E (L (E (.ofAdd 1))))).toAdd = 0 := W ((⊤ : OpenSubgroup Q).comap _ (E1.comp L1)) 1 trivial o
      simp [L3] at this⟩
  obtain ⟨Δ, -, d⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := (Qb p)⟮t⟯) (θ.restrictScalars ℚ_[p]) fun x o => (a ⟨x, o⟩).symm ▸ (j ⟨x, o⟩).2
  refine transcendental_sub_one ht ((isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 (isAlgebraic_of_forall_exists_fixed_root (y := t) fun u n => ?_))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t - 1) (NeZero.pos (p ^ n))
  obtain ⟨s', i', z'⟩ := su (L (k u)).toAdd
  refine ⟨θ r, by rw [← map_pow, hr]; rfl, (d u r).trans (congrArg θ ((s'.1.symm_apply_eq.1 (maxProPUnramifiedKernel_fixes_tripod_root ht m (.inr hr) (kk _ _ ((he _ _ i' z').trans (b u _ (d u)))))).trans
    (inertia_fixes_root_of_valuation_eq_one (m := n) v i' (hr ▸ s'.1.commutes ⟨t - 1, sub_mem m (one_mem _)⟩) ?_)))⟩
  rw [hr, V.valuation.map_sub_eq_of_lt_right (by rwa [map_one]), map_one]
theorem not_AD2_thrice_punctured_line (hp : p ≠ 2) : ¬ ForAllTowerPoints fun q i _ => q = p → ¬ i := fun H => by
  obtain ⟨X, t, ht⟩ := exists_transcendental_padic (p := p)
  have := isAlgebraic_adjoin_transcendental ht
  have := ((ev_holds₂ p X hp).2 t ht).1
  have hK := fun x : X.Ω => (isAlgebraic_padic_iff_mem_Cs (x := x)).trans isAlgebraic_Qb_iff_mem_Cs.symm
  have tr : Transcendental ℚ_[p] t := fun a => ht ((hK _).1 a)
  have cv := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t tr
  have fc : (threePointPlaces ℚ_[p] t).Finite := ((((Set.toFinite ({t, t⁻¹, (t - 1)⁻¹} : Set X.Ω)).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    (t := {x | x.1 ∈ tripodCoordinates t ∧ x ≠ 0}) fun _ h => h.1).biUnion fun x hx => (rationalPointDecomposition_holds _ _ _ ∅ ⊤ cv).2.2 x hx.2).subset fun W ⟨w, x, i, o⟩ =>
      Set.mem_biUnion (x := x) ⟨i, fun z => o (z ▸ zero_mem _)⟩ ⟨w, fun z => o ((W.valuation_le_one_iff _).1 z.le)⟩
  obtain ⟨ψ, s1, -, s3⟩ := exists_surjective_geometric_group_threePointPlaces hK (t := t)
  obtain ⟨u, v, n⟩ := s1.exists₂.1 (exists_commutator_notMem_nu_of_units ht (mem_adjoin_simple_self _ t) (fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).1) fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).2)
  obtain ⟨V, -, pl, -⟩ := exists_inertia_map_root_eq_zeta_mul ht 0
  have pl' : ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] V := ⟨pl.1, fun x o => pl.2 x ((hK x).1 o)⟩
  refine H p ℚ_[p] X.Ω _ _ V V ⊤ hp ⟨ℚ_[p], _, _, inferInstance, ℚ_[p], _, _, fg_top _ _, ⟨.id _⟩⟩ cv.1 cv.2.1 fc ⟨u⁻¹, v⁻¹, fun o => n (by simpa [mul_assoc] using s3 {p} rfl _ o)⟩ pl' pl'
    (fun s _ e => ⟨1, one_mem _, e⟩) rfl (thrice_punctured_line_infinite_image hp X t _ ⟨tr, fun W w => ⟨fun o => ?_, fun o => ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).2 ⟨⟨w.1, fun x o => w.2 x ((hK x).2 o)⟩, ?_⟩).2⟩⟩)
  · obtain ⟨a, b⟩ := valuation_eq_one_and_valuation_sub_one_eq_one ht ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).1 ⟨w, o⟩)
    rw [map_mul, Valuation.map_sub_swap, a, b, one_mul]
  · obtain ⟨a, b, c⟩ := mem_of_valuation_mul_one_sub_eq_one W o
    rintro x (rfl | rfl | rfl) <;> assumption
theorem not_AD2_two_points_closed_field (hp : p ≠ 2) : ¬ ForAllTowerPoints fun q _ g => q = p → g := fun H => by
  have hq : p.Prime := Fact.out
  obtain ⟨X, t, ht⟩ := exists_transcendental_padic (p := p)
  have al := isAlgebraic_adjoin_transcendental ht
  have m := mem_adjoin_simple_self (Qb p) t
  obtain ⟨u, v, n⟩ := exists_commutator_notMem_nu_of_units ht m (fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).1) fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).2
  obtain ⟨V, -, pl, lt, -⟩ := exists_inertia_map_root_eq_zeta_mul ht 2
  obtain ⟨W, -, pw, lw, -⟩ := exists_inertia_map_root_eq_zeta_mul ht 0
  have le : NuS _ (puncturePlaces _ t) {p} ≤ ProPGrothendieck.MaxProPUnramifiedKernel (Qb p)⟮t⟯ (puncturePlaces _ t) p := sInf_le_sInf fun U ⟨a, b, ⟨k, d⟩, e⟩ => ⟨a, b, fun q w z =>
    (Nat.prime_dvd_prime_iff_eq w hq).1 (w.dvd_of_dvd_pow (d ▸ z)), e⟩
  have un : ∀ b : Qb p, b ≠ 0 → V.valuation (t - X.c 2 + X.c b) = 1 := fun b o => by
    have e : V.valuation (X.c b) = 1 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ ((map_ne_zero _).2 o)).2 ⟨pl.2 _ (isAlgebraic_algebraMap b), pl.2 _ (isAlgebraic_algebraMap b).inv⟩
    rw [V.valuation.map_add_eq_of_lt_right (e ▸ lt), e]
  have u1 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ (transcendental_sub_const_and_ne_zero ht 0).2).1 (by simpa using un 2 two_ne_zero)
  have u2 := (valuation_eq_one_iff_mem_and_inv_mem₁₁ (transcendental_sub_const_and_ne_zero (transcendental_sub_one ht) 0).2).1 (by rw [← un 1 one_ne_zero, map_ofNat, map_one]; congr 1; ring)
  have ok : isPlaceOffPunctures t V := ⟨pl, by
    rintro x (rfl | rfl | rfl)
    exacts [u1.1, u1.2, u2.2]⟩
  have cv := cv_adjoin_puncturePlaces ht t
  obtain ⟨g, -, e⟩ := H p (Qb p) X.Ω _ _ V W ⊤ hp ⟨ℚ_[p], _, _, inferInstance, ℚ_[p], _, _, fg_top _ _, ⟨.id _⟩⟩ cv.1 cv.2.1 cv.2.2.2.2 ⟨u⁻¹, v⁻¹, fun o => n (by simpa [mul_assoc] using le o)⟩ pl pw
    (fun s _ e => ⟨(GeometricIsomorphismCriterion.geometricGroupEquiv₂ _ s)⁻¹, inv_mem (Subgroup.mem_sInf.2 fun U h => h.2.2.2 V pl ((comap_notMem_iff_isPlaceOffPunctures m pl).2 ok) _ ((mem_iff_map_mem_iff_valuation_sub_lt_one (k := Qb p) V s.toRingEquiv (geometric_fixes_const (GeometricIsomorphismCriterion.geometricGroupEquiv₂ _ s))
      (rational_residue_of_isAlgebraic _ X.Ω t al ⟨V, fun c => pl.2 _ (isAlgebraic_algebraMap c), pl.1⟩)).1 fun z => (e z).symm)), fun x => iff_of_eq (congrArg (· ∈ W) (s.symm_apply_apply x))⟩) rfl
  have f : ∀ x ∈ (Qb p)⟮t⟯, x ∈ V → x ∈ W := fun x o i => (show g.1 x = x from g.1.commutes ⟨x, o⟩) ▸ (e x).2 i
  rw [map_zero, sub_zero] at lw
  exact lw.ne ((valuation_eq_one_iff_mem_and_inv_mem₁₁ (transcendental_sub_const_and_ne_zero ht 0).2).2 ⟨f _ m u1.1, f _ (inv_mem m) u1.2⟩)
omit [Fact p.Prime] in
theorem two_points_counterexample_holds : ProPGrothendieck.HyperbolicCurves.MW' := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  refine ⟨fun H => (proPGroupMapExamples_holds p hq hp).1 ?_, not_forAllMapsToHyperbolicTarget_inertia hp, not_AD2_thrice_punctured_line hp, not_AD2_two_points_closed_field hp⟩
  intro q _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' C C' h h' φ a b c d e ⟨x, y, n⟩ g
  exact (H q Ω P Q M M' C C' h h' φ a b c d ⟨φ x, φ y, by simpa only [map_mul] using n⟩ e g).elim
end ProPGrothendieck.HyperbolicCurves
