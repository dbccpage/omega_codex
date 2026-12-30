import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.HyperbolicTowerSignature
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Polynomial IntermediateField AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.L0 (Qb)
theorem valuation_comap_lt_one_iff₄ {A B : Type} [Field A] [Field B] (f : A →+* B) (V : ValuationSubring B) (y : A) : (V.comap f).valuation y < 1 ↔ V.valuation (f y) < 1 := by
  simp [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup in
theorem mem_NuS_of_image_eq {p : ℕ} {k k' Ω F Q : Type} [Field k] [Field k'] [CharZero k'] [Field Ω] [Field F] [IsAlgClosed F] [Algebra k Ω] [Algebra k' F] [Group Q] [TopologicalSpace Q] [T2Space Q] {M : IntermediateField k Ω}
    {M' : IntermediateField k' F} {C C' 𝓘} {h : Ge M →* Q} {h' : Ge M' →* Q} (a : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (b : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M' C' h') {s s'} (e : h s = h' s') (m : s ∈ NuS M ∅ {p}) : s' ∈ NuS M' ∅ {p} := by
  have := b.1.2.2.2.1
  have := compactSpace_Ge M'
  refine Subgroup.mem_sInf.2 fun N hN => ?_
  have := hN.1
  have : DiscreteTopology (Ge M' ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  obtain ⟨t, ht, o⟩ := as_lift h' (QuotientGroup.mk' N) b.2.1 b.2.2.1 QuotientGroup.continuous_mk fun δ e =>
    (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (b.2.2.2.1.le e) N ⟨hN.1, hN.2.1, hN.2.2.1, fun V v _ => hN.2.2.2 V v id⟩)
  refine (QuotientGroup.eq_one_iff _).1 ((o s').symm.trans (e ▸ Subgroup.mem_sInf.1 m (t.comp h).ker ⟨inferInstance, (isOpen_discrete {1}).preimage (ht.comp a.2.1), fun q c d => hN.2.2.1 q c (d.trans ?_), fun V v _ u i => ?_⟩))
  · rw [Subgroup.index_ker]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨V', v', e⟩ := (a.2.2.2.2.2.symm.trans b.2.2.2.2.2).le ⟨V, v, rfl⟩
  obtain ⟨u', i', e'⟩ := e.le ⟨u, i, rfl⟩
  exact (congrArg t e'.symm).trans ((o u').trans ((QuotientGroup.eq_one_iff _).2 (hN.2.2.2 V' v' id u' i')))
theorem exists_notMem_NuS_and_commutator_mem_of_genus_one {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {M : IntermediateField K Ω}
    (hM : Cv M ∅) (ι : algebraicClosure K Ω →+* Qb p) (g : IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) 1) : (∃ s, s ∉ NuS M ∅ {p}) ∧ ∀ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∈ NuS M ∅ {p} := by
  obtain ⟨E, _, _, _, _, α, β, π, pre, πc, πs, πk⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS {p} hM ⟨ι⟩ g
  refine ⟨?_, fun x y => by_contra fun n => TowerLevels₃.not_commute_of_generatesAbelianBasis (p := p) (P := {p}) rfl (show SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} _ M ∅ π from ⟨hM, πc, πs, πk, ⟨x, y, n⟩, rfl⟩) (ProSigmaFreeGroups.generatesAbelianBasis_of_surfacePresentation pre) ?_⟩
  · obtain ⟨t, ⟨-, u, -⟩, -⟩ := pre.2 (Multiplicative (ZMod p)) ((isPGroup_iff_prime_dvd_card_mem_singleton (p := p) _).1 (.of_card (n := 1) (by rw [pow_one]; exact Nat.card_zmod p))) (fun _ => .ofAdd 1) 1 (by simp [ProPGrothendieck.rel])
    obtain ⟨s, e⟩ := πs (α 0)
    refine ⟨s, fun o => ?_⟩
    have := congrFun u 0
    rw [Function.comp_apply, ← e, show π s = 1 from πk.ge o, map_one] at this
    exact one_ne_zero (ofAdd_eq_one.1 this.symm)
  have c : ∀ i j, Commute (α i) (β j) := fun i j => by
    have := pre.1
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [ProPGrothendieck.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at this
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)
  have s : ∀ i j : Fin 1, i = j := fun i j => Fin.ext (by omega)
  rintro (i | i) (j | j)
  exacts [s i j ▸ .refl _, c i j, (c j i).symm, s i j ▸ .refl _]
theorem exists_genus_one_cubic_curve_over_numberField {Φ : ℤ[X]} (n0 : Φ.natDegree ≠ 0) (hΦ : ∀ (k : Type) [Field k] (c : k), (2 : k) ≠ 0 → aeval c Φ = 0 → c ≠ 0 ∧ 4 + 27 * c ≠ 0) :
    ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω)) (x y c : Ω),
      Cv K⟮x, y⟯ ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField K⟮x, y⟯) 1 ∧ Transcendental K x ∧ aeval c Φ = 0 ∧ y ^ 2 = x ^ 3 + x ^ 2 + c := by
  classical
  obtain ⟨k, _, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : CharZero κ), IsAlgClosed κ ∧ Algebra.IsAlgebraic ℚ κ := ⟨AlgebraicClosure ℚ, _, inferInstance, inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective k (algebraMap ℤ k).injective_int Φ fun o => n0 (natDegree_eq_of_degree_eq_some o)
  obtain ⟨c0, c1⟩ := hΦ k c two_ne_zero hc
  have m2 : (auxiliaryForm c).IsMonicOfDegree 3 := ((isMonicOfDegree_X_pow k 3).add_right (by simp)).add_right (by simp)
  let B : Finset k := ⟨_, nodup_roots (omf_omg_separable_not_isUnit c0 c1).1.1⟩
  have pA : auxiliaryForm c = ∏ a ∈ B, (X - C a) := (IsAlgClosed.splits _).eq_prod_roots_of_monic m2.2
  obtain ⟨M, _, _, x, y, gn, -, e, tp, -, e1, -⟩ := SurfaceActionWeightCriterion.openImage_hq_holds k 1 B (IsAlgClosed.card_roots_eq_natDegree.trans m2.1) fun o => c0 (by simpa using isRoot_of_mem_roots o)
  replace e : y ^ 2 = x ^ 3 + x ^ 2 + algebraMap k M c := by simpa [map_prod, ← e] using congrArg (aeval x) pA.symm
  obtain ⟨Ω, _, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra M Ω) (_ : Algebra k Ω), IsScalarTower k M Ω ∧ IsAlgClosed Ω ∧ Algebra.IsAlgebraic M Ω :=
    ⟨AlgebraicClosure M, _, _, _, inferInstance, inferInstance, inferInstance⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have h1 : Algebra.trdeg ℚ Ω = 1 := by
    rw [← trdeg_add_eq ℚ k (A := Ω), ← trdeg_add_eq k M (A := Ω), (fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus gn).2.1, trdeg_eq_zero, trdeg_eq_zero, add_zero, zero_add]
  obtain ⟨K, hK, hb⟩ := exists_finiteDimensional_algebraicClosure_adjoin_eq_bot h1 {algebraMap M Ω x, algebraMap M Ω y}
  have hfg := fg_adjoin_finset (F := K) {algebraMap M Ω x, algebraMap M Ω y}
  rw [Finset.coe_pair] at hb hfg
  have h2 : Algebra.trdeg K Ω = 1 := by rwa [← trdeg_add_eq ℚ K (A := Ω), trdeg_eq_zero, zero_add] at h1
  have hk : ∀ x : Ω, x ∈ algebraicClosure K Ω ↔ x ∈ Set.range (algebraMap k Ω) := fun x => by
    refine ⟨fun hx => ?_, fun ⟨c, hc⟩ => ?_⟩
    · have : IsIntegral k x := (isIntegral_trans (R := ℚ) x (mem_algebraicClosure_iff'.1 hx)).tower_top
      exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
    · exact mem_algebraicClosure_iff'.2 (hc ▸ ((Algebra.IsIntegral.isIntegral (R := ℚ) c).algebraMap (B := Ω)).tower_top)
  have tx : Transcendental K (algebraMap M Ω x) := fun ha => by
    obtain ⟨d, hd⟩ := (hk _).1 (mem_algebraicClosure_iff.2 ha)
    rw [IsScalarTower.algebraMap_apply k M Ω] at hd
    exact e1.1 ((algebraMap M Ω).injective hd ▸ isAlgebraic_algebraMap d)
  have tr := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 K⟮algebraMap M Ω x, algebraMap M Ω y⟯ (subset_adjoin _ _ (by simp)) tx
  have hc' : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  refine ⟨K, Ω, _, ⟨⟩, _, _, ‹_›, inferInstance, hc', _, _, algebraMap k Ω c, ⟨hfg, tr.1, hb, tr.2, Set.finite_empty⟩, ?_, tx, by rw [aeval_algebraMap_apply, hc, map_zero],
    by simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap M Ω) e⟩
  rw [constantExtension_adjoin_eq_adjoin_algebraicClosure, ← Set.image_pair]
  exact gn_adjoin_algebraicClosure hk tp gn
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ordinaryMotivicLemma_holds : OrdinaryMotivicLemma := by
  classical
  intro p hp p2 H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two p2
  obtain ⟨Φ, mo, n0, hΦ⟩ := exists_monic_param_good_ordinary_reduction m
  obtain ⟨K, W, _, nf, _, _, _, _, _, x, y, c, hM0, hG, tx, hc, ey⟩ := exists_genus_one_cubic_curve_over_numberField n0 fun k _ c a b => ⟨(hΦ k c a b).1, (hΦ k c a b).2.1⟩
  obtain ⟨t, tt⟩ : ∃ t : Finset W, (t : Set W) = {x, y} := ⟨_, Finset.coe_pair⟩
  generalize ht : K⟮x, y⟯ = M at hM0 hG
  have xM : x ∈ M := ht.le (subset_adjoin _ _ (by simp))
  rw [← tt] at ht
  let A := algebraicClosure K W
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ K _
  let ι : A →+* PadicAlgCl p := (IsAlgClosed.lift : A →ₐ[ℚ] PadicAlgCl p).toRingHom
  have := hM0.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨V₀, v0, v1⟩ : ∃ V, IsPlaceTrivialOnConstants K V ∧ x ∉ V := by
    have : IsIntegrallyClosedIn (integralClosure K W).toSubring W := inferInstanceAs (IsIntegrallyClosedIn (integralClosure K W) W)
    obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := x) (R := (integralClosure K W).toSubring) fun o => tx (IsIntegral.isAlgebraic o)
    exact ⟨V, ⟨fun o => b (o ▸ trivial), fun z o => a o.isIntegral⟩, b⟩
  have hM : Cv M {V₀.comap (algebraMap M W)} := ⟨hM0.1, hM0.2.1, hM0.2.2.1, hM0.2.2.2.1, Set.finite_singleton _⟩
  obtain ⟨-, -, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison p K W M _ hM
  have S0 : S.Nonempty := by
    obtain ⟨O, hO⟩ := rep_dn (L := M) (CurvesBelowTowersStatements.GeometricFunctionField M).val (fun a => ⟨CurvesBelowTowersStatements.geometricFunctionFieldInclusion M a, rfl⟩) v0
    exact ⟨O, (hS O).2 (ValuationSubring.ext _ _ fun a => (hO (CurvesBelowTowersStatements.geometricFunctionFieldInclusion M a)).symm)⟩
  obtain ⟨Q, _, _, _, _, a, h, fe, h1, h2, hk⟩ := ProSigmaFreeGroups.openCurveProPFree_holds K W M _ hM p {p} 1 (S.card - 1 + 2) S ⟨ι⟩ hG hS S0 (by have := S0.card_pos; omega)
  generalize S.card - 1 = d at a fe
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := ProSigmaSurfaceGroups.res_main K W M _ hM {p} Q h h1 h2 hk.ge
  replace fe : IsFreeProPOn₂ p a := ⟨fun U => by
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd this.1 fun q o => c3 ⟨⟨U.toSubgroup.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)⟩, inferInstance⟩ _ q
      (o.trans (Subgroup.index_dvd_of_le (Subgroup.normalCore_le _)))⟩, fun P _ _ o => fe P ((isPGroup_iff_prime_dvd_card_mem_singleton P).1 o)⟩
  obtain ⟨E, _, _, _, _, j, i, j1, j2, i1, i2, i3, i4⟩ := FreeGroupTowers.exists_quotient_by_ker_map_subtype (Ge M) (isClosed_Ge M) h h1 h2 (by rw [hk, proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp]; exact normal_map_Nu _ _ _)
  have : CompactSpace E := i2.compactSpace i1
  have : IsGalois K A := inferInstance
  let r := restrictRestrictAlgEquivMapHom K A M W
  have ra : ∀ s (x : A), (r s x : W) = s x := restrictRestrictAlgEquivMapHom_apply A M
  have rk : ∀ s, r s = 1 ↔ s ∈ Ge M := fun s => by
    rw [mem_Ge_iff_fixes_algebraic]
    exact ⟨fun hs x hx => (ra s ⟨x, mem_algebraicClosure_iff.2 hx⟩).symm.trans (by rw [hs]; rfl),
      fun hs => AlgEquiv.ext fun x => Subtype.ext ((ra s x).trans (hs _ (mem_algebraicClosure_iff.1 x.2)))⟩
  let π : E →* (A ≃ₐ[K] A) := i.liftOfRightInverse _ (Function.rightInverse_surjInv i2) ⟨r, fun s hs => (rk s).2 (Subgroup.map_subtype_le _ (i3.le hs))⟩
  have e : ∀ s, π (i s) = r s := fun x => i.liftOfRightInverse_comp_apply _ _ _ x
  have πk : π.ker = j.range := Subgroup.ext fun y => by
    obtain ⟨s, rfl⟩ := i2 y
    refine ⟨fun hy => ⟨_, i4 ⟨s, (rk s).1 ((e s).symm.trans hy)⟩⟩, fun ⟨q, hq⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := h2 q
    rw [← hq, i4, MonoidHom.mem_ker, e]
    exact (rk _).2 x.2
  have mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} _ M _ h := ⟨hM, h1, h2, hk, by
    have := grp_heis_finite p
    obtain ⟨t, ⟨-, u⟩, -⟩ := fe.2 _ (grp_heis_pgroup p) (Fin.cons ⟨1, 0, 0⟩ fun _ => ⟨0, 1, 0⟩)
    obtain ⟨x, ex⟩ := h2 (a 0)
    obtain ⟨y, ey⟩ := h2 (a 1)
    refine ⟨x, y, fun o => ?_⟩
    have o' : h _ = 1 := hk.ge o
    have v := congrArg (fun x => (t x).c) (show a 0 * a 1 = a 1 * a 0 by simpa [mul_inv_eq_iff_eq_mul, ex, ey] using o')
    simp [show t (a 0) = _ from congrFun u 0, show t (a 1) = _ from congrFun u 1, grp_heis_mul] at v, rfl⟩
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := A) mc ht
  obtain ⟨F, _, _, _, J, hJ, cv, -⟩ := AbsoluteGenusZero.exists_constant_extension_trdeg_one (K := W) ι
  have e₁ := (AbsoluteGenusZero.adjoin_image_adjoin ι J hJ (t : Set W)).symm
  have cv₁ : Cv (adjoin (PadicAlgCl p) (J '' t)) ∅ := e₁ ▸ cv _ ⟨mc₁.1.1, mc₁.1.2.1, mc₁.1.2.2.1, mc₁.1.2.2.2.1, Set.finite_empty⟩
  have : MeasureValuedCocycles.Pf Q := {}
  obtain ⟨n, C', hn, mc'⟩ := AbsoluteGenusZero.markedGroupConstantExtension_holds p A W F Q ι J _ _ C₁ _ _ p2 hJ mc₁ cv₁ e₁
  obtain ⟨β, hβ⟩ := fg_top ℚ K
  have : IsAlgClosure M W := ⟨‹_›, ‹_›⟩
  have key : ∀ (γ : RingAut F) (σ : RingAut (PadicAlgCl p)), (∀ z ∈ (t ∪ β.image (algebraMap K W)).image J, γ z = z) → (∀ c, γ (algebraMap _ F c) = algebraMap _ F (σ c)) →
      ∃ s : W ≃ₐ[M] W, (∀ z, J (s z) = γ (J z)) ∧ (∀ y, ι (π (i s) y) = σ (ι y)) ∧ ActsByRelation ((h.comp ρ).comp n) γ fun y z => j z = i s * j y * (i s)⁻¹ := fun γ σ f c => by
    have f1 : ∀ z ∈ t, γ (J z) = J z := fun z hz => f _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hz))
    obtain ⟨s, hs⟩ := AbsoluteGenusZero.f0_res (K := M) J γ fun x => em_eq (k := K) (γ.toRingHom.comp J) J (fun d =>
      em_eq (k := ℚ) ((γ.toRingHom.comp J).comp (algebraMap K W)) (J.comp (algebraMap K W)) (fun c => by simp)
        (fun z hz => f _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))) (hβ.ge trivial : d ∈ _)) f1 (ht.ge x.2)
    refine ⟨s, hs, fun y => (algebraMap _ F).injective ?_, fun u => ?_⟩
    · rw [← hJ, ← c, ← hJ, e]
      exact (congrArg J (ra s y)).trans (hs _)
    obtain ⟨v, w⟩ := exists_galois_conj_adjoin γ σ c (Set.forall_mem_image.2 f1) u
    refine ⟨v, w, ?_⟩
    show j (h _) = _ * j (h _) * _
    rw [i4, i4, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => J.injective ?_))
    simp only [AlgEquiv.mul_apply, hρ, hn, hs]
    exact w _
  have eM : adjoin (PadicAlgCl p) (J '' t) = (Qb p)⟮J x, J y⟯ := by rw [tt, Set.image_pair]
  have cA : c ∈ A := mem_algebraicClosure_iff'.2 (IsIntegral.tower_top (R := ℤ) ⟨Φ, mo, hc⟩)
  have c0 : aeval (ι ⟨c, cA⟩) Φ = 0 := (aeval_algHom_apply ι.toIntAlgHom _ _).trans (by
    rw [show aeval (⟨c, cA⟩ : A) Φ = 0 from (algebraMap A W).injective (by rw [← aeval_algebraMap_apply, map_zero]; exact hc), map_zero])
  obtain ⟨μ, eμ⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_top (R := ℤ) (A := G.unitBallValuationSubring₂ p) ⟨Φ, mo, c0⟩)
  have μ0 : aeval μ Φ = 0 := Subtype.val_injective ((aeval_algebraMap_apply (Qb p) μ Φ).symm.trans (eμ ▸ c0))
  replace ey : J y ^ 2 = aeval (J x) (auxiliaryForm μ) := by
    rw [← map_pow, ey]
    simp only [map_add, map_pow, aeval_X, aeval_C]
    exact congrArg _ ((hJ ⟨c, cA⟩).trans (eμ ▸ rfl))
  have tJ : Transcendental (Qb p) (J x) := fun o => by
    have : Algebra.IsAlgebraic _ (Qb p)⟮J x, J y⟯ := isAlgebraic_adjoin (by
      rintro _ (rfl | rfl)
      · exact o.isIntegral
      refine .of_pow two_pos ?_
      rw [ey, ← aeval_map_algebraMap (Qb p)]
      exact mem_algebraicClosure_iff'.1 (adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 o) (CurveTowers.M.aeval_mem_adjoin_simple₂ _)))
    have k := cv₁.2.1
    rw [eM, trdeg_eq_zero] at k
    exact zero_ne_one k
  have := cv₁.2.2.2.1
  obtain ⟨v, D, hv, vc, d1, gd, od, un⟩ := exists_Or_adjoin_pair_unique_place_at_pole hm (fun k _ _ z o w => hΦ k z w (by rw [o, aeval_algebraMap_apply, μ0, map_zero])) tJ
    (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (by rw [← trdeg_add_eq _ (adjoin (PadicAlgCl p) (J '' t)) (A := F), cv₁.2.1, trdeg_eq_zero, add_zero]) _ (mem_adjoin_simple_self _ _) tJ).2 ey
  rw [← eM] at gd od un
  have cu : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → AbsoluteGenusZero.InertiaImage ((h.comp ρ).comp n) V ≠ {1} → J x ∉ V := fun V a b o => b (Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, by
    rintro _ ⟨u, l, rfl⟩
    have l' : ∀ z ∈ V.comap J, (V.comap J).valuation ((ρ (n u)).1 z - z) < 1 := fun z w => by rw [valuation_comap_lt_one_iff₄, map_sub, hρ, hn]; exact l _ w
    show h (ρ (n u)) = 1
    by_cases q : V.comap J = ⊤
    · rw [show ρ (n u) = 1 from Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 ((ValuationSubring.mem_nonunits_iff_or _).1 (l' z (q ▸ trivial)) |>.resolve_right fun w => w (q ▸ trivial))), map_one]
    exact hk.ge (Subgroup.mem_sInf.2 fun U w => w.2.2.2 _ ⟨q, fun z g => a.2 _ (hJ ⟨z, mem_algebraicClosure_iff.2 g⟩ ▸ isAlgebraic_algebraMap _)⟩
      (fun g => v1 (g.le (show (⟨x, xM⟩ : M) ∈ _ from o))) _ l')⟩)
  obtain ⟨⟨s, g1⟩, g2⟩ := exists_notMem_NuS_and_commutator_mem_of_genus_one hM0 ι hG
  refine H p F Q _ C' d a ((h.comp ρ).comp n) _ p2 fe mc' K A E ι j π j1 j2
    ((i1.isClosedMap.isQuotientMap i1 i2).continuous_iff.2 ((FinitelyGeneratedFields.gh_cont A M).congr fun s => (e s).symm))
    (fun σ => let ⟨s, hs⟩ := FinitelyGeneratedFields.gh_surj A M hM.2.2.1 σ; ⟨i s, (e s).trans hs⟩) πk ?_ ⟨(t ∪ β.image (algebraMap K W)).image J, fun γ f c => ?_⟩ nf rfl
    ⟨⟨fun o => ?_, Subgroup.commutator_le.2 fun u _ w _ => ?_⟩, v, D, J x, hv, vc, eM.ge (subset_adjoin _ _ (by simp)), d1, gd, od, fun _ V V' _ a a' b b' z o =>
      ⟨un V V' a.1 a'.1 (cu V a.1 b) (cu V' a'.1 b') z o, un V' V a'.1 a.1 (cu V' a'.1 b') (cu V a.1 b) z o⟩⟩
    ⟨W, _, _, ‹_›, M, _, A.val, h, i, mc, i1, i2, i4, fun s y => e s ▸ ra s y⟩
  · rintro ε _ ⟨_, ⟨V, a, rfl⟩, u, l, rfl⟩
    obtain ⟨s, rfl⟩ := i2 ε
    refine ⟨_, ⟨_, ⟨V.comap s⁻¹.toRingEquiv.toRingHom, ⟨fun o => a.1 (top_unique fun z _ => by simpa using (o.ge trivial : s z ∈ _)), fun z o => a.2 _ (isAlgebraic_algEquiv_apply M _ o)⟩, rfl⟩,
      ⟨_, (Ge_normal₃ M).1 _ u.2 s⟩, fun z o => ?_, rfl⟩, by simp [i4]⟩
    rw [valuation_comap_lt_one_iff₄]
    simpa using l _ o
  · obtain ⟨σ, hσ⟩ := AbsoluteGenusZero.f0_res (K := ℚ_[p]) (algebraMap (PadicAlgCl p) F) γ c
    obtain ⟨s, -, s1, s2⟩ := key γ σ.toRingEquiv f fun c => (hσ c).symm
    exact ⟨i s, ⟨σ.toRingEquiv, fun c => (hσ c).symm, s1⟩, s2⟩
  · obtain ⟨s', k⟩ := mc'.2.2.1 (h s)
    exact g1 (mem_NuS_of_image_eq mc' mc k (((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).trans o).ge trivial))
  · exact (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).le (mem_NuS_of_image_eq mc mc' (by simp [commutatorElement_def]) (g2 (ρ (n u)) (ρ (n w))))
end ProPGrothendieck.CurveTowers.A
