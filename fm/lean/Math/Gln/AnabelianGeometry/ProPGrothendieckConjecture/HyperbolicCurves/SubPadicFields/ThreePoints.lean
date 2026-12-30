import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.CoveringsOfLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (K : Type) [Field K] [Algebra K X.Ω] {t : X.Ω}
def threePointPlaces (t : X.Ω) : Set (ValuationSubring K⟮t⟯) := {W | (∀ c, algebraMap K K⟮t⟯ c ∈ W) ∧ ∃ x : K⟮t⟯, x.1 ∈ tripodCoordinates t ∧ x ∉ W}
variable {K} (hK : ∀ x : X.Ω, IsAlgebraic K x ↔ IsAlgebraic (Qb p) x)
theorem tripodCoordinates_subset_adjoin : ∀ x ∈ tripodCoordinates t, x ∈ K⟮t⟯ := by
  have m := mem_adjoin_simple_self K t
  rintro x (rfl | rfl | rfl)
  exacts [m, inv_mem m, inv_mem (sub_mem m (one_mem _))]
include hK
theorem pl_and_comap_notMem_iff_isPlaceOffPunctures {V : X.ValuationRings} : IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap K⟮t⟯ X.Ω) ∉ threePointPlaces K t ↔ isPlaceOffPunctures t V := by
  have e : IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants (Qb p) V := by simp only [IsPlaceTrivialOnConstants, hK]
  exact ⟨fun ⟨v, h⟩ => ⟨e.1 v, fun x hx => by_contra fun n => h ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), ⟨x, tripodCoordinates_subset_adjoin x hx⟩, hx, n⟩⟩,
    fun h => ⟨e.2 h.1, fun ⟨_, x, a, b⟩ => b (h.2 x a)⟩⟩
variable [Algebra.IsAlgebraic K⟮t⟯ X.Ω]
theorem exists_surjective_geometric_group_threePointPlaces : ∃ ψ : Ge K⟮t⟯ →* Ge (Qb p)⟮t⟯, Function.Surjective ψ ∧ (∀ u x, (ψ u).1 x = u.1 x) ∧
    ∀ P, p ∈ P → ∀ n ∈ NuS _ (threePointPlaces K t) P, ψ n ∈ MaxProPUnramifiedKernel _ (puncturePlaces _ t) p := by
  have f : ∀ {k k' : Type} [Field k] [Field k'] [Algebra k X.Ω] [Algebra k' X.Ω], (∀ x : X.Ω, IsAlgebraic k' x → IsAlgebraic k x) → ∀ u : Ge k⟮t⟯,
      ∃ v : Ge k'⟮t⟯, ∀ x, v.1 x = u.1 x := fun {k k'} _ _ _ _ h u =>
    ⟨⟨.ofRingEquiv (f := u.1.toRingEquiv) fun y => adjoin_induction k' (p := fun x _ => u.1 x = x) (by rintro _ rfl; exact u.1.commutes (AdjoinSimple.gen _ _))
      (fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (h _ (isAlgebraic_algebraMap c))) (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a])
      (fun _ _ _ _ a b => by rw [map_mul, a, b]) y.2, (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 x (h x o)⟩, fun _ => rfl⟩
  choose F hF using f fun x => (hK x).2
  let ψ : Ge K⟮t⟯ →* Ge (Qb p)⟮t⟯ := .mk' F fun u v => Subtype.ext (AlgEquiv.ext fun x => by simp [hF])
  have c : Continuous ψ := (FinitelyGeneratedFields.continuous_monoidHom_galois_of_eventually_fixes ((Ge _).subtype.comp ψ) fun x =>
    ((continuous_subtype_val.tendsto' (1 : Ge K⟮t⟯) 1 rfl).eventually (FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq (E := K⟮t⟯) x)).mono fun u e => (hF u x).trans e).subtype_mk fun u => (ψ u).2
  refine ⟨ψ, fun v => (f (fun x => (hK x).1) v).imp fun u e => Subtype.ext (AlgEquiv.ext fun x => (hF u x).trans (e x)), hF,
    fun P m n o => (mem_maxProPUnramifiedKernel_iff_forall_covering (mem_adjoin_simple_self _ _)).2 fun U ⟨a, b, ⟨k, d⟩, i⟩ => Subgroup.mem_sInf.1 o (U.comap ψ) ⟨a.comap _, b.preimage c, fun q u v => ?_,
      fun V v w s j => i V ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).1 ⟨v, w⟩) _ fun x o => (hF s x).symm ▸ j x o⟩⟩
  rw [Subgroup.index_comap] at v
  rwa [(Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (d ▸ v.trans (U.relIndex_dvd_index_of_normal _)))]
theorem exists_twist_threePointPlaces [CharZero K] (hp : p ≠ 2) (gs : IsGaloisOverSubPadic p K) (ht : Transcendental (Qb p) t) (g : X.Au) (gt : g t = t) (Γ : (X.Ω ≃ₐ[K⟮t⟯] X.Ω) →* (X.Ω ≃ₐ[K⟮t⟯] X.Ω))
    (c : Continuous Γ) (su : Function.Surjective Γ) (e : ∀ s x, s (g x) = g (Γ s x)) (al : ∀ s x, IsAlgebraic K x → Γ s x = s x) {T} (H : AV' T) :
    ∃ u d b z : Prop, T p .univ u d b (HasInfiniteOuterImage₂ .univ _ (threePointPlaces K t)) (MissesAlgebraicNumber K) z ∧ b ∧ (z → ∃ θ : X.Ω →ₐ[K] X.Ω, (∀ x ∈ K⟮t⟯, θ x ∈ K⟮t⟯) ∧
      ∀ s s', (∀ x, θ (s' x) = s (θ x)) → (Γ s)⁻¹ * s' ∈ (NuS _ (threePointPlaces K t) .univ).map (Ge _).subtype) := by
  classical
  have m := mem_adjoin_simple_self K t
  have tr : ∀ {x : X.Ω}, Transcendental (Qb p) x → Transcendental K x := fun h a => h ((hK _).1 a)
  have cv := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t (tr ht)
  have fc : (threePointPlaces K t).Finite := ((((Set.toFinite ({t, t⁻¹, (t - 1)⁻¹} : Set X.Ω)).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    (t := {x | x.1 ∈ tripodCoordinates t ∧ x ≠ 0}) fun _ h => h.1).biUnion fun x hx => (rationalPointDecomposition_holds _ _ _ ∅ ⊤ cv).2.2 x hx.2).subset fun W ⟨w, x, i, o⟩ =>
      Set.mem_biUnion (x := x) ⟨i, fun z => o (z ▸ zero_mem _)⟩ ⟨w, fun z => o ((W.valuation_le_one_iff _).1 z.le)⟩
  obtain ⟨-, nm, cl, -⟩ := kl_main p .univ K X.Ω _ _ le_rfl _ _ cv.1 cv.1 cv.2.1 fc rfl
  obtain ⟨E, _, _, _, _, j, j1, j2, k⟩ := mvQ nm cl
  obtain ⟨ψ, s1, -, s3⟩ := exists_surjective_geometric_group_threePointPlaces hK (t := t)
  obtain ⟨u, v, n⟩ := s1.exists₂.1 (exists_commutator_notMem_nu_of_units ht (mem_adjoin_simple_self _ t) (fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).1) fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).2)
  refine ⟨_, _, _, _, H p .univ K X.Ω X.Ω E _ _ _ {t, t⁻¹, (t - 1)⁻¹} .refl (j.comp Γ) j hp trivial gs (le_antisymm (adjoin.mono _ _ _ (by simp))
    (adjoin_le_iff.2 fun x o => tripodCoordinates_subset_adjoin x (by simpa [tripodCoordinates] using o))) cv.1 cv.2.1 fc j1 j2 k ⟨u⁻¹, v⁻¹, fun o => n (by simpa [mul_assoc] using s3 {p} rfl _ o)⟩ (j1.comp c)
    (by rw [(j.comp Γ).range_eq_top.2 (j2.comp su)]; exact isOpen_univ) (fun V v1 v2 s i => ?_) fun s s' o x y q => ?_,
    ⟨t, ⟨tr ht, fun s _ => s.1.commutes ⟨_, m⟩, fun V a b => (valuation_eq_one_and_valuation_sub_one_eq_one ht ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).1 ⟨a, b⟩)).1⟩, tr fun a => transcendental_sub_one ht (by simpa using a.neg),
      fun s _ => s.1.commutes ⟨_, sub_mem (one_mem _) m⟩, fun V a b => by rw [Valuation.map_sub_swap, (valuation_eq_one_and_valuation_sub_one_eq_one ht ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).1 ⟨a, b⟩)).2]⟩,
    fun ⟨f, ⟨θ, _, a, b⟩, _⟩ => ⟨θ, fun x o => (a ⟨x, o⟩).symm ▸ (f ⟨x, o⟩).2, fun s s' o => k.le (j.eq_iff.1 (b s s' o))⟩⟩
  · have f : ∀ x ∈ V, (s x - x)⁻¹ ∈ V → s x = x := fun x w u => sub_eq_zero.1 ((V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 (i x w))).resolve_right (· u))
    have a : ∀ x, IsAlgebraic K x → x ∈ V := fun x w => mem_valuationSubring_of_isIntegral_base V v1 w.isIntegral
    by_cases w : V = ⊤
    · rw [show s = 1 from AlgEquiv.ext fun x => f x (w.ge trivial) (w.ge trivial), map_one]
    have o := (pl_and_comap_notMem_iff_isPlaceOffPunctures hK).2 (isPlaceOffPunctures_smul g⁻¹ (g.symm_apply_eq.2 gt.symm) ⟨⟨w, fun x o => a x ((hK x).2 o)⟩, fun x o => v2 (by simpa [tripodCoordinates] using o)⟩)
    exact k.ge ⟨⟨Γ s, fun x => (al s x x.2).trans (f x (a _ x.2) (a _ ((IsAlgebraic.algHom (s.restrictScalars K).toAlgHom x.2).sub x.2).inv))⟩,
      Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ o.1 o.2 _ (inertia_smul_of_intertwines g⁻¹ (fun x => g.eq_symm_apply.2 ((e ..).symm.trans (congrArg s (g.apply_symm_apply x)))) i), rfl⟩
  · obtain ⟨γ, -, w⟩ := k.le (j.eq_iff.1 o)
    have a := mem_algebraicClosure_iff.1 x.2
    exact q.trans ((s'.symm_apply_eq.1 ((DFunLike.congr_fun w x.1).symm.trans (γ.2 ⟨x, a⟩))).symm.trans (al s x a))
end
theorem subPadicGaloisExamples_holds : SubPadicGaloisExamples := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, t, ht⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have := isAlgebraic_adjoin_transcendental ht
  have := ((ev_holds₂ p X hp).2 t ht).1
  have m := mem_adjoin_simple_self (Qb p) t
  have sp : ProPGrothendieck.IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, _, fg_top _ _, ⟨.id _⟩⟩
  have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (by exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq Nat.prime_two).2 hp))
  obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u2.unit
  obtain ⟨g, gt, rfl⟩ := exists_apply_eq_self_and_res_eq ht σ
  have hg : ∀ c j, c ^ p ^ j = 1 → g (X.c c) = X.c (c ^ 2) := fun a j o => by
    rw [← c_res_eq_apply_c, padicCyclotomicChar_bar j a o, hσ, u2.unit_spec, ← Nat.cast_two, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]
  have nz : ∀ j k, 0 < k → k < p ^ j → X.c (X.ζ j ^ (k + 1)) ≠ X.c (X.ζ j) := fun j k a b e => by
    rw [X.c.injective.eq_iff, pow_succ, mul_eq_right₀ ((X.ep j).1.ne_zero (NeZero.ne _))] at e
    exact (X.ep j).1.pow_ne_one_of_pos_of_lt a.ne' b e
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have hK := fun x : X.Ω => (isAlgebraic_padic_iff_mem_Cs (x := x)).trans isAlgebraic_Qb_iff_mem_Cs.symm
    obtain ⟨_, _, _, _, h, b, -⟩ := exists_twist_threePointPlaces hK hp ⟨ℚ_[p], _, _, inferInstance, sp⟩ ht 1 rfl (.id _) continuous_id Function.surjective_id (fun _ _ => rfl) (fun _ _ _ => rfl) H
    refine h rfl rfl b (fun U => ?_) ⟨Polynomial.X ^ p ^ 1 - Polynomial.C 1, by rw [Polynomial.natDegree_X_pow_sub_C]; exact NeZero.pos _, fun s => ?_⟩
    · have := isGalois_of_isAlgClosed_of_charZero ℚ_[p]⟮t⟯
      have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
      let s := (galEquivFixingSubgroup ℚ_[p]⟮t⟯).symm ⟨g, by rwa [Fx_adjoin_eq, mem_Fx_singleton_iff]⟩
      obtain ⟨n, n0, -, o⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite s
      have hs : ∀ j n, (s ^ n) (X.c (X.ζ j)) = X.c (X.ζ j ^ 2 ^ n) := fun j n => by
        induction n with
        | zero => simp
        | succ n i => rw [pow_succ, AlgEquiv.mul_apply, show s _ = _ from hg _ j (X.ep j).1.pow_eq_one, map_pow, map_pow, i, pow_succ 2, pow_mul, map_pow _ _ 2]
      obtain ⟨ψ, s1, s2, s3⟩ := exists_surjective_geometric_group_threePointPlaces hK (t := t)
      obtain ⟨-, u, -, -, -, hu⟩ := exists_inertia_map_root_eq_zeta_mul ht 0
      obtain ⟨u, rfl⟩ := s1 u
      simp only [map_zero, sub_zero, s2] at hu
      refine ⟨_, o, fun τ a => ⟨u, u.2, fun ⟨w, w1, w2⟩ => nz (2 ^ n) (2 ^ n - 1) (Nat.sub_pos_of_lt (Nat.one_lt_two_pow n0.ne'))
        ((Nat.sub_le _ _).trans_lt (Nat.lt_pow_self hq.one_lt)) ?_⟩⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ 2 ^ n))
      have rt : ∀ (b : X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) r, r ^ p ^ 2 ^ n = t → b r ^ p ^ 2 ^ n = t := fun b r e => by
        rw [← map_pow, e]; exact b.commutes (AdjoinSimple.gen _ t)
      have e := (s2 w _).symm.trans (maxProPUnramifiedKernel_fixes_tripod_root ht m (.inl (rt u.1 _ (rt (τ * s ^ n) r hr))) (s3 .univ trivial w w1))
      rw [show w.1 = _ from w2, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel_right, inv_mul_cancel_right, AlgEquiv.mul_apply, hu _ _ hr,
        hu _ _ (rt _ r hr), map_mul, AlgEquiv.mul_apply, hs, (mem_Ge_iff_fixes_algebraic _ _).1 a _ (isAlgebraic_padic_iff_mem_Cs.2 ⟨_, rfl⟩)] at e
      rw [Nat.sub_add_cancel Nat.one_le_two_pow]
      exact mul_right_cancel₀ (fun z => (transcendental_sub_const_and_ne_zero ht 0).2 (by rw [← rt (τ * s ^ n) r hr, z, zero_pow (NeZero.ne _)])) e
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at s
      obtain ⟨a, e⟩ := s.mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero (NeZero.pos _) _) (i := algebraMap ℚ_[p] X.Ω) (x := X.c (X.ζ 1)) (by
        simp [← map_pow, show X.ζ 1 ^ p = 1 by simpa using (X.ep 1).1.pow_eq_one])
      exact nz 1 1 one_pos (by simpa using hq.one_lt) ((hg _ 1 (X.ep 1).1.pow_eq_one).symm.trans (e ▸ g.commutes a))
  obtain ⟨Γ, c, f⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g (aut_mem_adjoin_of_fixes_generator g gt)
  obtain ⟨Δ, -, f'⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g⁻¹ (aut_mem_adjoin_of_fixes_generator g⁻¹ (g.symm_apply_eq.2 gt.symm))
  obtain ⟨_, _, _, _, h, b, z⟩ := exists_twist_threePointPlaces (fun _ => Iff.rfl) hp ⟨ℚ_[p], _, _, inferInstance, sp⟩ ht g gt ((Ge _).subtype.comp (Γ.comp (GeometricIsomorphismCriterion.geometricGroupEquiv₂ (Qb p)⟮t⟯).toMonoidHom))
    (continuous_subtype_val.comp (c.comp (GeometricIsomorphismCriterion.continuous_geometricGroupEquiv (Qb p)⟮t⟯)) :) (fun s => ⟨(Δ (GeometricIsomorphismCriterion.geometricGroupEquiv₂ _ s)).1, AlgEquiv.ext fun x => g.injective ((f ..).symm.trans
      (g.symm_apply_eq.1 ((f' ..).symm.trans (congrArg s (g.symm_apply_apply x)))))⟩) (fun s => f (GeometricIsomorphismCriterion.geometricGroupEquiv₂ _ s))
    (fun s x o => ((mem_Ge_iff_fixes_algebraic _ _).1 (Γ _).2 x o).trans ((mem_Ge_iff_fixes_algebraic _ _).1 (GeometricIsomorphismCriterion.geometricGroupEquiv₂ _ s).2 x o).symm) H
  obtain ⟨θ, a, k⟩ := z (h rfl rfl b)
  let θ' := (AlgEquiv.ofBijective θ (ModelsAndCentres.dn_bij X.dim θ)).restrictScalars ℚ_[p]
  obtain ⟨Θ, -, d⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := (Qb p)⟮t⟯) θ' a
  obtain ⟨ψ, -, s2, s3⟩ := exists_surjective_geometric_group_threePointPlaces (K := Qb p) (fun _ => Iff.rfl) (t := t)
  refine (map_pow_eq_self_and_ne_two ht m g θ' hg θ.commutes (fun u => ⟨_, _, f u, d u, ?_⟩) gt).2 rfl
  obtain ⟨w, w1, w2⟩ := k u.1 (Θ u).1 fun x => (d u x).symm
  exact (show ψ w = (Γ u)⁻¹ * Θ u from Subtype.ext ((AlgEquiv.ext (s2 w)).trans w2)) ▸ s3 .univ trivial w w1
end ProPGrothendieck.HyperbolicCurves
