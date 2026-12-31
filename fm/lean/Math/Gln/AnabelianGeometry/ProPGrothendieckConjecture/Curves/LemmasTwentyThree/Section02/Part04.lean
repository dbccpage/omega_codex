import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial IntermediateField AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
open scoped commutatorElement
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cm_of : ProPGrothendieck.CurveTowers.W.MembersOfGenusPredPrime := by
  classical
  intro p hp p2 H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 + 2 := ⟨p - 3, by have := hp.two_le; omega⟩
  have mo : (cmf ℤ (n + 1)).Monic := ((((isMonicOfDegree_X_pow ℤ _).sub (by simp) : (X ^ (n + 1 + 2) - X : ℤ[X]).IsMonicOfDegree (n + 1 + 2)).pow 2).sub (by simp)).2
  obtain ⟨k, K, W, _, _, nf, _, _, _, _, _, x, y, f, B, a₀, c₀, hM0, hG, tx, ey, b1, b2, c0, rt, br⟩ := hyperelliptic_curve_over_number_field hn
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
  obtain ⟨Q, _, _, _, _, a, h, fe, h1, h2, hk⟩ := ProSigmaFreeGroups.openCurveProPFree_holds K W M _ hM p {p} (n + 1 + 1) (S.card - 1 + 2 * n + 2 + 2) S ⟨ι⟩ hG hS S0 (by have := S0.card_pos; omega)
  generalize S.card - 1 + 2 * n + 2 = d at a fe
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := ProSigmaSurfaceGroups.res_main K W M _ hM {p} Q h h1 h2 hk.ge
  replace fe : ProPGrothendieck.CurveTowers.A.IsFreeProPOn₂ p a := ⟨fun U => by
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
  obtain ⟨ν, C', hν, mc'⟩ := AbsoluteGenusZero.markedGroupConstantExtension_holds p A W F Q ι J _ _ C₁ _ _ p2 hJ mc₁ cv₁ e₁
  obtain ⟨β, hβ⟩ := fg_top ℚ K
  have : IsAlgClosure M W := ⟨‹_›, ‹_›⟩
  have key : ∀ (γ : RingAut F) (σ : RingAut (PadicAlgCl p)), (∀ z ∈ (t ∪ β.image (algebraMap K W)).image J, γ z = z) → (∀ c, γ (algebraMap _ F c) = algebraMap _ F (σ c)) →
      ∃ s : W ≃ₐ[M] W, (∀ z, J (s z) = γ (J z)) ∧ (∀ y, ι (π (i s) y) = σ (ι y)) ∧ ActsByRelation ((h.comp ρ).comp ν) γ fun y z => j z = i s * j y * (i s)⁻¹ := fun γ σ f c => by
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
    simp only [AlgEquiv.mul_apply, hρ, hν, hs]
    exact w _
  have eM : adjoin (PadicAlgCl p) (J '' t) = (Qb p)⟮J x, J y⟯ := by rw [tt, Set.image_pair]
  let φ : k →+* F := (algebraMap (Qb p) F).comp (ι.comp f)
  have φa : ∀ c, IsAlgebraic (Qb p) (φ c) := fun c => isAlgebraic_algebraMap (ι (f c))
  have ey' : J y ^ 2 = ∏ b ∈ B, (J x - φ b) := by
    rw [← map_pow, ey, map_prod]
    exact Finset.prod_congr rfl fun b _ => by rw [map_sub]; exact congrArg _ (hJ (f b))
  have tJ : Transcendental (Qb p) (J x) := fun o => by
    have : Algebra.IsAlgebraic _ (Qb p)⟮J x, J y⟯ := isAlgebraic_adjoin (by
      rintro _ (rfl | rfl)
      · exact o.isIntegral
      refine .of_pow two_pos ?_
      rw [ey']
      exact IsIntegral.prod _ fun b _ => o.isIntegral.sub (φa b).isIntegral)
    have kk := cv₁.2.1
    rw [eM, trdeg_eq_zero] at kk
    exact zero_ne_one kk
  have s0 : J x ≠ 0 := fun o => tJ (o ▸ isAlgebraic_zero)
  obtain ⟨xx, ww, hX, tX, ew, xw⟩ : ∃ xx ww : F, xx = φ a₀ + (J x)⁻¹ ∧ Transcendental (Qb p) xx ∧ ww ^ 2 = (xx ^ (n + 1 + 2) - xx) ^ 2 - 4 ∧ (Qb p)⟮xx, ww⟯ = (Qb p)⟮J x, J y⟯ := by
    refine ⟨_, _, rfl, fun o => tJ (IsAlgebraic.inv_iff.1 (by have := o.sub (φa a₀); rwa [add_sub_cancel_left] at this)), br F φ (J x) (J y) s0 ey', ?_⟩
    have m : ∀ a b : F, a ∈ (Qb p)⟮a, b⟯ ∧ b ∈ (Qb p)⟮a, b⟯ := fun a b => ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    have m' : ∀ (L : IntermediateField (Qb p) F) c, φ c ∈ L := fun L c => L.algebraMap_mem (ι (f c))
    refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (add_mem (m' _ _) (inv_mem (m _ _).1)) (mul_mem (mul_mem (m' _ _) (m _ _).2) (pow_mem (inv_mem (m _ _).1) _)))) ?_
    obtain ⟨m1, m2⟩ := m (φ a₀ + (J x)⁻¹) (φ c₀ * J y * (J x)⁻¹ ^ (n + 1 + 2))
    replace m1 := sub_mem m1 (m' _ a₀)
    rw [add_sub_cancel_left] at m1
    replace m2 := mul_mem (inv_mem (m' _ c₀)) (mul_mem m2 (inv_mem (pow_mem m1 (n + 1 + 2))))
    rw [mul_inv_cancel_right₀ (by simp [s0]), inv_mul_cancel_left₀ ((_root_.map_ne_zero φ).2 c0)] at m2
    exact adjoin_le_iff.2 (Set.pair_subset (inv_mem_iff.1 m1) m2)
  have rt' : (ι (f a₀) ^ (n + 1 + 2) - ι (f a₀)) ^ 2 = 4 := by
    have := congrArg (ι.comp f) rt
    simpa only [map_pow, map_sub, map_ofNat, RingHom.comp_apply] using this
  obtain ⟨μ, eμ⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_top (R := ℤ) (A := G.unitBallValuationSubring₂ p) (⟨cmf ℤ (n + 1), mo, by rw [← aeval_def]; simp [rt', map_ofNat]⟩ : IsIntegral ℤ (ι (f a₀))))
  have rμ : (cmf (G.unitBallValuationSubring₂ p) (n + 1)).eval μ = 0 := Subtype.ext (by
    have e4 : ((4 : G.unitBallValuationSubring₂ p) : Qb p) = 4 := map_ofNat (G.unitBallValuationSubring₂ p).subtype 4
    have e5 : (μ : Qb p) = ι (f a₀) := eμ
    simp [e4, e5, rt'])
  have := cv₁.2.2.2.1
  obtain ⟨v, D, hv, vc, d1, gd, od, un, ξ, rg, zz⟩ := good_ordinary_form_zeros_at_branch_point p2 hn tX
    (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (by rw [← trdeg_add_eq _ (adjoin (PadicAlgCl p) (J '' t)) (A := F), cv₁.2.1, trdeg_eq_zero, add_zero]) _ (mem_adjoin_simple_self _ _) tX).2 ew rμ
  rw [xw, ← eM] at gd od un rg zz
  have cu : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → AbsoluteGenusZero.InertiaImage ((h.comp ρ).comp ν) V ≠ {1} → J x ∉ V := fun V a b o => b (Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, by
    rintro _ ⟨u, l, rfl⟩
    have l' : ∀ z ∈ V.comap J, (V.comap J).valuation ((ρ (ν u)).1 z - z) < 1 := fun z w => by rw [valuation_comap_lt_one_iff₄, map_sub, hρ, hν]; exact l _ w
    show h (ρ (ν u)) = 1
    by_cases q : V.comap J = ⊤
    · rw [show ρ (ν u) = 1 from Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 ((ValuationSubring.mem_nonunits_iff_or _).1 (l' z (q ▸ trivial)) |>.resolve_right fun w => w (q ▸ trivial))), map_one]
    exact hk.ge (Subgroup.mem_sInf.2 fun U w => w.2.2.2 _ ⟨q, fun z g => a.2 _ (hJ ⟨z, mem_algebraicClosure_iff.2 g⟩ ▸ isAlgebraic_algebraMap _)⟩
      (fun g => v1 (g.le (show (⟨x, xM⟩ : M) ∈ _ from o))) _ l')⟩)
  have cuX : ∀ V : ValuationSubring F, J x ∉ V → V.valuation (xx - algebraMap (Qb p) F μ.1) < 1 := fun V o => by
    rw [hX, show algebraMap (Qb p) F μ.1 = φ a₀ from congrArg _ eμ, add_sub_cancel_left]
    exact (G.valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr (by rwa [inv_inv]))
  obtain ⟨Gh, x0, y0, ne⟩ := q2_gh mc'
  obtain ⟨g', n', S', V', T', ε, m, -, -⟩ := P.exists_surface_tower_genus p2 Gh
  obtain ⟨n', rfl⟩ : ∃ l, n' = l + 1 := by
    rcases n' with _ | l
    · exact (not_free_of_closed_surface_group fe S').elim
    · exact ⟨l, rfl⟩
  have cuS := CuspidalExtension.unitriangular_CU_holds p g' _ Q S' (by have := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S' (u := x0) (v := y0) fun o => ne (commutatorElement_eq_one_iff_mul_comm.1 o); omega)
  have iv0 : AbsoluteGenusZero.InertiaImage ((h.comp ρ).comp ν) (V' 0) ≠ {1} := fun o => one_ne_zero (α := ℤ_[p]) ((cuS.2.2 0).1 (a₁ := Multiplicative.ofAdd 1) (a₂ := 1) (by
    rw [map_one (S'.c 0)]
    exact (((m.1 0).2.1.symm.trans o).le ⟨_, rfl⟩ : S'.c 0 (Multiplicative.ofAdd 1) ∈ ({1} : Set Q))))
  obtain ⟨u0, w0, nb⟩ := exists_commutator_notMem_of_two_le_genus hM0 ι hG
  obtain ⟨u1, k1⟩ := mc'.2.2.1 (h u0)
  obtain ⟨w1, k2⟩ := mc'.2.2.1 (h w0)
  replace k1 : h (ρ (ν u1)) = h u0 := k1
  replace k2 : h (ρ (ν w1)) = h w0 := k2
  have gnF : IsFunctionFieldOfGenus (Qb p) (adjoin (PadicAlgCl p) (J '' t)) (n + 1 + 1) := by
    rw [eM]
    exact genus_of_sq_eq_prod_sub_odd_card (B.image (ι.comp f)) (by rw [Finset.card_image_of_injective _ (ι.comp f).injective, b1])
      (fun o => by obtain ⟨b, hb, z⟩ := Finset.mem_image.1 o; exact b2 ((map_eq_zero _).1 z ▸ hb)) tJ (by rw [ey', Finset.prod_image (ι.comp f).injective.injOn]; rfl)
  refine H p F Q _ C' d a ((h.comp ρ).comp ν) _ p2 fe mc' K A E ι j π j1 j2
    ((i1.isClosedMap.isQuotientMap i1 i2).continuous_iff.2 ((FinitelyGeneratedFields.gh_cont A M).congr fun s => (e s).symm))
    (fun σ => let ⟨s, hs⟩ := FinitelyGeneratedFields.gh_surj A M hM.2.2.1 σ; ⟨i s, (e s).trans hs⟩) πk ?_ ⟨(t ∪ β.image (algebraMap K W)).image J, fun γ f c => ?_⟩
    (fun o => nb (mem_NuS_of_image_eq mc' mc (s := ⁅u1, w1⁆) (s' := u0 * w0 * u0⁻¹ * w0⁻¹) (by simp [commutatorElement_def, k1, k2])
      ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).ge (o (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))))) (n + 1 + 1) nf gnF rfl (by omega)
    ⟨v, D, xx, hv, vc, eM.ge (xw.le (subset_adjoin _ _ (by simp))), d1, gd, od, fun _ V V' _ a a' b b' z o =>
      ⟨un V V' a.1 a'.1 (cuX V (cu V a.1 b)) (cuX V' (cu V' a'.1 b')) z o, un V' V a'.1 a.1 (cuX V' (cu V' a'.1 b')) (cuX V (cu V a.1 b)) z o⟩,
      ξ, V' 0, rg, iv0, zz (V' 0) (m.1 0).1 (cuX _ (cu _ (m.1 0).1 iv0))⟩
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
end ProPGrothendieck.CurveTowers.W
