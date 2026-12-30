import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Polynomial IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
theorem c0_pol {p n : ℕ} (o : ¬ p ∣ n) (k : Type) [Field k] [IsAlgClosed k] (φ : ℤ →+* k) (h : ∀ n : ℕ, (n : k) = 0 → p ∣ n) : ((X ^ n + C 1 : ℤ[X]).map φ).Separable := by
  simpa using separable_X_pow_sub_C (F := k) (n := n) (-1) (fun e => o (h n e)) (by simp)
theorem c0_of (tn : CurveGroupIsMotivic) : C0 := by
  classical
  intro g hg H
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  obtain ⟨Φ, mo, e0, hq⟩ : ∃ Φ : ℤ[X], Φ.IsMonicOfDegree (2 * (m + 1) + 1) ∧ Φ.eval 0 = 1 ∧ ∀ p : ℕ, ¬ p ∣ 2 * (m + 1) + 1 →
      ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : ℤ →+* k), (∀ n : ℕ, (n : k) = 0 → p ∣ n) → (Φ.map φ).Separable :=
    ⟨X ^ (2 * (m + 1) + 1) + C 1, (isMonicOfDegree_X_pow ℤ _).add_right (by rw [natDegree_C]; omega), by simp, fun _ o => c0_pol o⟩
  obtain ⟨K, W, _, nf, _, _, _, _, _, x, y, hM, hG, tx, ey⟩ := exists_hyperelliptic_curve_over_numberField mo e0 (hq 0 (by simp))
  obtain ⟨t, tt⟩ : ∃ t : Finset W, (t : Set W) = {x, y} := ⟨_, Finset.coe_pair⟩
  generalize ht : K⟮x, y⟯ = M at hM hG
  rw [← tt] at ht
  let A := algebraicClosure K W
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ K _
  obtain ⟨Q, _, _, _, _, -, -, h, -, h1, h2, hk⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS .univ hM ⟨(IsAlgClosed.lift : A →ₐ[ℚ] PadicAlgCl 2).toRingHom⟩ hG
  have := hM.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨⟨c1, c2, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main K W M ∅ hM .univ Q h h1 h2 hk.ge
  obtain ⟨E, _, _, _, _, j, i, j1, j2, i1, i2, i3, i4⟩ := FreeGroupTowers.exists_quotient_by_ker_map_subtype (Ge M) (isClosed_Ge M) h h1 h2 (hk ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel _ _ _)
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
  obtain ⟨V₀, v0, -⟩ : ∃ V, IsPlaceTrivialOnConstants K V ∧ x ∉ V := by
    have : IsIntegrallyClosedIn (integralClosure K W).toSubring W := inferInstanceAs (IsIntegrallyClosedIn (integralClosure K W) W)
    obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := x) (R := (integralClosure K W).toSubring) fun o => tx (IsIntegral.isAlgebraic o)
    exact ⟨V, ⟨fun o => b (o ▸ trivial), fun z o => a o.isIntegral⟩, b⟩
  have i0 : ∀ V, IsPlaceTrivialOnConstants K V → h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V v => Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, by
    rintro _ ⟨u, l, rfl⟩
    exact hk.ge (Subgroup.mem_sInf.2 fun U w => w.2.2.2 V v id u l)⟩
  have πc : Continuous π := (i1.isClosedMap.isQuotientMap i1 i2).continuous_iff.2 ((FinitelyGeneratedFields.gh_cont A M).congr fun s => (e s).symm)
  have πs : Function.Surjective π := fun σ => let ⟨s, hs⟩ := FinitelyGeneratedFields.gh_surj A M hM.2.2.1 σ; ⟨i s, (e s).trans hs⟩
  have : TotallyDisconnectedSpace E := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension j π j1 j2 πc πk
  have : MeasureValuedCocycles.Pf Q := {}
  have : MeasureValuedCocycles.Pf E := {}
  refine Nat.infinite_setOfPred_prime (((H K A Q E j π ⟨j1, j2, πc, πs, πk⟩ nf).union (Set.finite_le_nat (2 * (m + 1) + 1))).subset fun p hp => (lt_or_ge (2 * (m + 1) + 1) p).imp (fun pl => ?_) id)
  have : Fact p.Prime := ⟨hp⟩
  have p2 : p ≠ 2 := by omega
  replace hq := hq p (Nat.not_dvd_of_pos_of_lt (by omega) pl)
  let ι : A →+* PadicAlgCl p := (IsAlgClosed.lift : A →ₐ[ℚ] PadicAlgCl p).toRingHom
  have mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} M ∅ h := ⟨hM, h1, h2, hk, by
    obtain ⟨Q, _, _, _, _, a, b, h, hS, h1, h2, hk⟩ := ProSigmaSurfaceGroups.completeCurveProPGroup_holds K W M ∅ hM p {p} _ ⟨ι⟩ hG hg
    obtain ⟨x, y, n⟩ := mvN (surfaceGroup_singleton_iff_isProPSurfaceGroup.1 hS)
    obtain ⟨x, rfl⟩ := h2 x
    obtain ⟨y, rfl⟩ := h2 y
    refine ⟨x, y, fun o => n ?_⟩
    have o' : h _ = 1 := hk.ge o
    simpa [mul_inv_eq_iff_eq_mul] using o', Set.ext fun _ => ⟨fun o => ⟨V₀, v0, o.trans (i0 _ v0).symm⟩, fun ⟨V, v, o⟩ => o.trans (i0 V v)⟩⟩
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := A) mc ht
  obtain ⟨F, _, _, _, J, hJ, cv, -⟩ := AbsoluteGenusZero.exists_constant_extension_trdeg_one (K := W) ι
  have e₁ := (AbsoluteGenusZero.adjoin_image_adjoin ι J hJ (t : Set W)).symm
  have cv₁ : Cv (adjoin (PadicAlgCl p) (J '' t)) ∅ := e₁ ▸ cv _ ⟨mc₁.1.1, mc₁.1.2.1, mc₁.1.2.2.1, mc₁.1.2.2.2.1, Set.finite_empty⟩
  obtain ⟨n, C', hn, mc'⟩ := Mc_comp_of_constant_extension p ι J p2 hJ mc₁ cv₁ e₁
  replace mc' := Mc_empty_of_Mc_trivial mc'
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
  replace ey : J y ^ 2 = aeval (J x) Φ := by rw [← map_pow, ey]; exact (aeval_algHom_apply J.toIntAlgHom _ _).symm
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
  obtain ⟨v, D, hv, vc, d1, gd⟩ := exists_abv_derivation_good_reduction p2 mo hq tJ
    (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (by rw [← trdeg_add_eq _ (adjoin (PadicAlgCl p) (J '' t)) (A := F), cv₁.2.1, trdeg_eq_zero, add_zero]) _ (mem_adjoin_simple_self _ _) tJ).2 ey
  rw [← eM] at gd
  have gn : IsFunctionFieldOfGenus (Qb p) (adjoin (PadicAlgCl p) (J '' t)) (m + 1) := by
    rw [← ht, constantExtension_adjoin_eq_adjoin_algebraicClosure] at hG
    rw [e₁]
    generalize hL : adjoin A (t : Set W) = L at hG ⊢
    let J' : L →+* adjoin (Qb p) (J '' L) := (J.comp (algebraMap L W)).codRestrict _ fun z => subset_adjoin _ _ ⟨z, z.2, rfl⟩
    let z : L := ⟨x, hL.le (subset_adjoin _ _ (by simp [tt]))⟩
    have tz : Transcendental (Qb p) (J' z) := fun o => tJ (IntermediateField.isAlgebraic_iff.1 o)
    have cJ : ∀ c, J' (algebraMap A L c) = algebraMap _ _ (ι c) := fun c => Subtype.ext (hJ c)
    refine constantExtension_genus A _ ι L _ J' (constantExtensionLinearDisjoint_holds₂ A _ ι L _ J' z cJ (map_injective (val _) ?_) (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus hG).2.1 _ (mem_adjoin_simple_self _ _)
      fun o => tz (o.ringHom_of_comp_eq ι J' ι.injective (RingHom.ext fun c => (cJ c).symm))).2 tz) _ hG
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]
    exact congrArg _ (Set.image_eq_range J L).symm
  let N := (MaxProPUnramifiedKernel _ ∅ p).map (j.comp ((h.comp ρ).comp n))
  have eN : N = ((MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype).map i := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, o, rfl⟩
      exact ⟨_, ⟨_, (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).le (mem_NuS_of_Mc_map_eq mc' mc rfl ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).ge o)), rfl⟩, (i4 _).symm⟩
    · rintro _ ⟨_, ⟨u, o, rfl⟩, rfl⟩
      obtain ⟨s, k⟩ := mc'.2.2.1 (h u)
      exact ⟨s, (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).le (mem_NuS_of_Mc_map_eq mc mc' k.symm ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).ge o)), (congrArg j k).trans (i4 _)⟩
  have : N.Normal := eN ▸ (normal_map_Nu _ _ _).map i i2
  have := compactSpace_Ge (adjoin (PadicAlgCl p) (J '' t))
  have cl := ProSigmaSurfaceGroups.isClosed_NuS (adjoin (PadicAlgCl p) (J '' t)) ∅ {p}
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp] at cl
  have : IsClosed (N : Set E) := (cl.isCompact.image (j1.comp mc'.2.1)).isClosed
  have lo : Lo ι ((h.comp ρ).comp n) j π := ⟨(t ∪ β.image (algebraMap K W)).image J, fun γ f c => by
    obtain ⟨σ, hσ⟩ := AbsoluteGenusZero.f0_res (K := ℚ_[p]) (algebraMap (PadicAlgCl p) F) γ c
    obtain ⟨s, -, s1, s2⟩ := key γ σ.toRingEquiv f fun c => (hσ c).symm
    exact ⟨i s, ⟨σ.toRingEquiv, fun c => (hσ c).symm, s1⟩, s2⟩⟩
  exact ⟨_, F, _, _, ‹_›, _, (h.comp ρ).comp n, ι, gn, mc', lo, ⟨v, hv, vc, D, _, d1, gd⟩, tn p _ F Q _ ((h.comp ρ).comp n) p2 gn mc' K A E ι j π j1 j2 πc πs πk lo
    (E ⧸ N) (QuotientGroup.mk' N) (QuotientGroup.lift N π (by rintro _ ⟨u, -, rfl⟩; exact πk.ge ⟨_, rfl⟩)) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)
    (QuotientGroup.ker_mk' N) rfl ⟨W, _, _, ‹_›, M, _, A.val, h, i, mc, i1, i2, i4, fun s y => e s ▸ ra s y⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
