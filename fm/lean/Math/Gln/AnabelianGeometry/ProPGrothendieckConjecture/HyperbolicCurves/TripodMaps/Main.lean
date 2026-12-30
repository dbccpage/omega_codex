import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.TateVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PuncturedLineGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t y : X.Ω} {V : X.ValuationRings} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
theorem aut_mem_adjoin_of_fixes_generator (g : X.Au) (h : g t = t) (x : X.Ω) (m : x ∈ (Qb p)⟮t⟯) : g x ∈ (Qb p)⟮t⟯ :=
  adjoin_induction (Qb p) (p := fun x _ => g x ∈ (Qb p)⟮t⟯) (by rintro _ rfl; rw [h]; exact mem_adjoin_simple_self _ _) (fun c => c_res_eq_apply_c g c ▸ _root_.algebraMap_mem _ _)
    (fun _ _ _ _ a b => by simpa using add_mem a b) (fun _ _ a => by simpa using inv_mem a) (fun _ _ _ _ a b => by simpa using mul_mem a b) m
theorem continuous_zC₃ : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ norm_zC₂).continuous
theorem weight_zero_vanish_on_inertia [IsTopologicalGroup Q] (hp : p ≠ 2) (h : Transcendental (Qb p) t) (v : IsPlaceTrivialOnConstants (Qb p) V) (k : Ge (Qb p)⟮t⟯ →* Q) (e : Multiplicative ℤ_[p] →* Q) (c : Continuous e)
    (he : ∀ (s : Ge (Qb p)⟮t⟯) a, FinitelyGeneratedFields.In V s.1 → MovesRootsByKummerValue p (fun m => X.c (X.ζ m)) a s.1 t → k s = e (.ofAdd a)) (su : ∀ a, ∃ s : Ge (Qb p)⟮t⟯, FinitelyGeneratedFields.In V s.1 ∧ MovesRootsByKummerValue p (fun m => X.c (X.ζ m)) a s.1 t)
    (O : OpenSubgroup Q) (a : ℤ_[p]) (ha : e (.ofAdd a) ∈ O) : HodgeTateWeightZeroPart p k O.toSubgroup ≤ LinearMap.ker (LinearMap.proj (⟨_, ha⟩ : O.toSubgroup)) := Submodule.span_le.2 fun ψ ⟨c1, ad, S, H⟩ => by
  have := isAlgebraic_adjoin_transcendental h
  have := charZero_ambientField (X := X)
  have n : ∀ n : ℕ, e (.ofAdd (a * n)) = e (.ofAdd a) ^ n := fun n => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul']
  have fc : Continuous fun b => e (.ofAdd (a * b)) := by fun_prop
  have m : ∀ b, e (.ofAdd (a * b)) ∈ O := fun b => PadicInt.denseRange_natCast.induction_on b (O.isClosed.preimage fc) fun j => n j ▸ pow_mem ha j
  have q : ∀ b, ψ ⟨_, m b⟩ = zC p b * ψ ⟨_, ha⟩ := fun b => PadicInt.denseRange_natCast.induction_on b (isClosed_eq (c1.comp (fc.subtype_mk _)) (continuous_zC₃.mul continuous_const)) fun j => by
    rw [show (⟨_, m j⟩ : O.toSubgroup) = ⟨_, ha⟩ ^ j from Subtype.ext (n j), map_natCast, ← nsmul_eq_mul]
    exact congrArg Multiplicative.toAdd (map_pow (MonoidHom.mk' (fun x => Multiplicative.ofAdd (ψ x)) ad) _ j)
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer (Pl_Qb_iff_Pl_padic.1 v) (S.finite_toSet.insert t)
  refine SurfaceActionWeightCriterion.eq_zero_of_smul_eq_cyclotomicChar_mul_via_tate hp U _ fun σ o => ?_
  obtain ⟨g, g1, g2, rfl⟩ := hU σ o
  obtain ⟨g0, g1⟩ := mem_Fx_insert_iff.1 g1
  obtain ⟨s, i, z⟩ := su a
  obtain ⟨Γ, -, f⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g⁻¹ (aut_mem_adjoin_of_fixes_generator g⁻¹ (g.symm_apply_eq.2 g0.symm))
  have f' : ∀ x, (Γ s).1 (g x) = g (s.1 x) := fun x => g.symm_apply_eq.1 ((f ..).symm.trans (congrArg s.1 (g.symm_apply_apply x)))
  refine (H g (mem_Fx_iff_forall_apply_eq.1 g1) (MulSemiringAction.toRingHom _ _ (X.res g)) (galoisExtendCompletion_continuous _)
    (fun x y e => (padicAbsGalois_smul_coe _ x).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c _ x).trans e)))) s (Γ s) ⟨_, ha⟩ ⟨_, m (X.χ g)⟩ f' (he _ _ i z)
      (he _ _ (g2 ▸ inertia_smul_of_intertwines g f' i) fun j => g.surjective.forall.2 fun r e => ?_)).symm.trans (q _)
  rw [f', z j r (g.injective (by rw [map_pow, e, g0])), map_mul, map_pow, apply_c_zeta_eq_pow_chi, (((rootsOfUnity_holds p X.Ω).2 _ ep_rootsOfUnity).2.1 ..).2, pow_right_comm]
variable [T2Space P] {h : Ge (Qb p)⟮y⟯ →* P} {k : Ge (Qb p)⟮t⟯ →* Q} (ht : Transcendental (Qb p) t) (G : IsProPCurveGroup p (puncturePlaces _ t) h) (G' : IsProPCurveGroup p (puncturePlaces _ t) k)
include ht G' in
omit [Group P] [TopologicalSpace P] [T2Space P] in
theorem ker_ne_nu_empty : k.ker ≠ MaxProPUnramifiedKernel _ ∅ p := fun e => by
  have := isAlgebraic_adjoin_transcendental ht
  obtain ⟨V, s, v, -, i, o⟩ := exists_inertia_map_root_eq_zeta_mul ht 0
  obtain ⟨r, f⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ 1))
  have := (o 1 r (by simpa using f)).symm.trans (maxProPUnramifiedKernel_fixes_tripod_root ht (mem_adjoin_simple_self _ _) (.inl f) ((G'.2.2.2.symm.trans e).ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v id s i)))
  rw [mul_eq_right₀ fun z => (transcendental_sub_const_and_ne_zero ht 0).2 (by rw [← f, z, zero_pow (NeZero.ne _)]), map_eq_one_iff _ X.c.injective] at this
  exact (X.ep 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt) this
include ht G G' in
theorem induced_tripod_map_and_inducing_curve_maps (g : X.Au) (gt : g t = t) (le : (Qb p)⟮t⟯ ≤ (Qb p)⟮y⟯) {N : ℕ} (hg : ∀ c j, c ^ p ^ j = 1 → g (X.c c) = X.c (c ^ N)) :
    ∃ (φ : P →* Q) (Γ : Ge (Qb p)⟮y⟯ →* Ge (Qb p)⟮t⟯), Continuous φ ∧ (∀ u, φ (h u) = k (Γ u)) ∧ (∀ u x, u.1 (g x) = g ((Γ u).1 x)) ∧
      ∀ (f : (Qb p)⟮t⟯ →ₐ[Qb p] (Qb p)⟮y⟯) (θ : X.Ω ≃ₐ[Qb p] X.Ω), (∀ z : (Qb p)⟮t⟯, θ z = f z) → (∀ u u', (∀ x, u.1 (θ x) = θ (u'.1 x)) → φ (h u) = k u') → θ t ^ N = t ∧ N ≠ 2 := by
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  have m := mem_adjoin_simple_self (Qb p) t
  obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g fun x o => le (aut_mem_adjoin_of_fixes_generator g gt x o)
  obtain ⟨φ, c', e'⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G (k.comp Γ) (G'.2.1.comp c) fun n o => G'.2.2.2.ge (map_mem_maxProPUnramifiedKernel_puncturePlaces (le m) m g gt Γ c e o)
  refine ⟨φ, Γ, c', e', e, fun f θ a b => ?_⟩
  obtain ⟨Δ, -, d⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := (Qb p)⟮y⟯) (θ.restrictScalars ℚ_[p]) fun x o => (a ⟨x, o⟩).symm ▸ (f ⟨x, o⟩).2
  exact map_pow_eq_self_and_ne_two ht m g (θ.restrictScalars ℚ_[p]) hg θ.commutes (fun u => ⟨_, _, e u, d u, G'.2.2.2.le (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← b u _ (d u), e', MonoidHom.comp_apply, inv_mul_cancel])⟩) gt
end
theorem proPGroupMapExamples_holds : ProPGroupMapExamples := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have hy := hw.pow hq.pos
  obtain ⟨t, et⟩ : ∃ t, (w ^ p) ^ p ^ 1 = t := ⟨_, rfl⟩
  have ht : Transcendental (Qb p) t := et ▸ hy.pow (NeZero.pos _)
  have := isAlgebraic_adjoin_transcendental ht
  have := charZero_ambientField (X := X)
  have m := mem_adjoin_simple_self (Qb p) t
  have le : (Qb p)⟮t⟯ ≤ (Qb p)⟮w ^ p⟯ := adjoin_simple_le_iff.2 (et ▸ pow_mem (mem_adjoin_simple_self _ _) _)
  obtain ⟨P, _, _, _, _, h, G⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces hy t)
  obtain ⟨Q, _, _, _, _, k, G'⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces ht t)
  have kk : ∀ a b, k a = k b → a⁻¹ * b ∈ MaxProPUnramifiedKernel _ (puncturePlaces _ t) p := fun a b e => G'.2.2.2.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])
  obtain ⟨φ, Γ, c, e, f, uq⟩ := induced_tripod_map_and_inducing_curve_maps ht G G' 1 rfl le (N := 1) (by simp)
  have na : ∃ x y, φ (x * y) ≠ φ (y * x) := by
    obtain ⟨u, v, r, r1, r2⟩ := exists_not_commute_on_root_sub_one hw
    refine ⟨h v, h u, fun o => r2 ?_⟩
    rw [← map_mul, ← map_mul, e, e] at o
    exact (f (u * v) r).trans (((Γ (v * u)).1.symm_apply_eq.1 (proP_kernel_fixes_iterated_root ht m (k := 2) (w := w) (by rw [← et, ← pow_mul, ← pow_succ']) r1 (kk _ _ o))).trans (f (v * u) r).symm)
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_⟩
  · obtain ⟨-, s, -, -, -, o⟩ := exists_inertia_map_root_eq_zeta_mul ht 0
    obtain ⟨q, b⟩ := H p X.Ω P Q _ _ _ _ h k φ hp G G' c rfl na ⟨inclusion le, ⟨1, fun _ => rfl, fun u u' o => (e u).trans (congrArg k (Subtype.ext (AlgEquiv.ext fun x => (f u x).symm.trans (o x))))⟩,
      fun j ⟨θ, a, b⟩ => AlgHom.ext fun z => Subtype.ext ((a z).symm.trans (apply_eq_self_of_mem_adjoin (s := θ.restrictScalars ℚ_[p]) (mem_Fx_insert_Cs_iff.2 ⟨by simpa using (uq j θ a b).1, θ.commutes⟩) z.2))⟩ (ker_ne_nu_empty ht G') (k s)
    obtain ⟨u, rfl⟩ := G.2.2.1 q
    have := (o 1 _ (by simpa using et)).symm.trans (((Γ u).1.symm_apply_eq.1 (maxProPUnramifiedKernel_fixes_tripod_root ht m (.inl et) (kk _ _ ((e u).symm.trans b)))).trans
      ((f u _).symm.trans (u.1.commutes (AdjoinSimple.gen _ _))))
    rw [AdjoinSimple.algebraMap_gen, mul_eq_right₀ (transcendental_sub_const_and_ne_zero hy 0).2, map_eq_one_iff _ X.c.injective] at this
    exact (X.ep 1).1.ne_one (by simpa using hq.one_lt) this
  · have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (by exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq Nat.prime_two).2 hp))
    obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u2.unit
    obtain ⟨g, gt, rfl⟩ := exists_apply_eq_self_and_res_eq ht σ
    obtain ⟨ψ, Δ, c', e', f', uq'⟩ := induced_tripod_map_and_inducing_curve_maps ht G' G' g gt le_rfl (N := 2) fun a j o => by
      rw [← c_res_eq_apply_c, padicCyclotomicChar_bar j a o, hσ, u2.unit_spec, ← Nat.cast_two, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]
    obtain ⟨Δ', -, f''⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g⁻¹ (aut_mem_adjoin_of_fixes_generator g⁻¹ (g.symm_apply_eq.2 gt.symm))
    have su : Function.Surjective ψ := G'.2.2.1.forall.2 fun u => ⟨_, (e' (Δ' u)).trans (congrArg k (Subtype.ext (AlgEquiv.ext fun x => g.injective ((f' ..).symm.trans
      (g.symm_apply_eq.1 ((f'' ..).symm.trans (congrArg u.1 (g.symm_apply_apply x))))))))⟩
    obtain ⟨x, y, n⟩ := na
    obtain ⟨x', hx⟩ := su (φ x)
    obtain ⟨y', hy⟩ := su (φ y)
    obtain ⟨j, ⟨θ, a, b⟩, -⟩ := H p X.Ω Q Q _ _ _ _ k k ψ hp G' G' c' rfl ⟨x', y', by simpa only [map_mul, hx, hy] using n⟩ su
    exact (uq' j θ a b).2 rfl
  obtain ⟨_, _, pp⟩ := compact_totallyDisconnected_proP_of_qt _ (C := puncturePlaces _ t) ⟨G'.2.1, G'.2.2.1, G'.2.2.2.ge, G'.2.2.2 ▸ normal_map_Nu _ _ p⟩
  obtain ⟨T1, -, T⟩ := kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p _ X.Ω _ _ _ rfl (transcendental_adjoinSimple_gen ht) ep_rootsOfUnity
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
  obtain ⟨j, ⟨θ, a, b⟩, -⟩ := H p X.Ω Q Q _ _ _ _ k k (E.comp L) hp G' G' (E1.comp L1) rfl
    (fun O ψ o => (show pl p (E.comp L) O.toSubgroup ψ = 0 from funext fun u => W O (L u).toAdd u.2 o) ▸ zero_mem _)
    ⟨⊤, fun u => zC p (L u).toAdd, continuous_zC₃.comp (continuous_toAdd.comp (L1.comp continuous_subtype_val)), by simp, fun o => by
      have : zC p (L (E (L (E (.ofAdd 1))))).toAdd = 0 := W ((⊤ : OpenSubgroup Q).comap _ (E1.comp L1)) 1 trivial o
      simp [L3] at this⟩ (ker_ne_nu_empty ht G')
  obtain ⟨Δ, -, d⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := (Qb p)⟮t⟯) (θ.restrictScalars ℚ_[p]) fun x o => (a ⟨x, o⟩).symm ▸ (j ⟨x, o⟩).2
  refine transcendental_sub_one ht ((isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 (isAlgebraic_of_forall_exists_fixed_root (y := t) fun u n => ?_))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t - 1) (NeZero.pos (p ^ n))
  obtain ⟨s', i', z'⟩ := su (L (k u)).toAdd
  refine ⟨θ r, by rw [← map_pow, hr]; rfl, (d u r).trans (congrArg θ ((s'.1.symm_apply_eq.1 (maxProPUnramifiedKernel_fixes_tripod_root ht m (.inr hr) (kk _ _ ((he _ _ i' z').trans (b u _ (d u)))))).trans
    (inertia_fixes_root_of_valuation_eq_one (m := n) v i' (hr ▸ s'.1.commutes ⟨t - 1, sub_mem m (one_mem _)⟩) ?_)))⟩
  rw [hr, V.valuation.map_sub_eq_of_lt_right (by rwa [map_one]), map_one]
end ProPGrothendieck.HyperbolicCurves
