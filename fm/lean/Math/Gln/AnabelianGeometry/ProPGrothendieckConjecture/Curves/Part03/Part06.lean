import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldExamples
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ChangeOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Sections.OnePrime
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Example
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology IntermediateField

theorem exists_character_primitiveRoot_pow_appr {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (l : V →* Multiplicative ℤ_[p]) (hl : Continuous l) (m : ℕ) :
    ∃ (θ : ℂ_[p]) (ψ : V →* ℂ_[p]), IsPrimitiveRoot θ (p ^ m) ∧ (∀ y, ψ y = θ ^ (l y).toAdd.appr m) ∧ ∀ᶠ y in 𝓝 1, ψ y = 1 := by
  have : NeZero ((p ^ m : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  obtain ⟨θ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
  have w : ∀ (z : ℤ_[p]) (a : ℕ), PadicInt.toZModPow m z = a → θ ^ z.appr m = θ ^ a := fun z a e =>
    pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 e) h.pow_eq_one
  refine ⟨θ, ⟨⟨fun y => θ ^ (l y).toAdd.appr m, (w _ 0 (by simp)).trans (pow_zero _)⟩, fun x y => ?_⟩, h, fun _ => rfl, ?_⟩
  · rw [← pow_add]
    exact w _ _ (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)
  · have : (0 : ℝ) < (p : ℝ) ^ (-m : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    have c : Tendsto (fun y => (l y).toAdd) (𝓝 1) (𝓝 0) := (continuous_toAdd.comp hl).tendsto' 1 0 (by simp)
    filter_upwards [c (Metric.closedBall_mem_nhds 0 this)] with y hy
    rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at hy
    exact (w _ 0 (by simpa using hy)).trans (pow_zero _)

theorem em_eq {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] (f g : L →+* F) (hc : ∀ c, f (algebraMap k L c) = g (algebraMap k L c)) {t : Set L}
    (ht : ∀ z ∈ t, f z = g z) {z : L} (hz : z ∈ adjoin k t) : f z = g z := by
  induction hz using adjoin_induction with
  | mem y hy => exact ht y hy
  | algebraMap c => exact hc c
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | inv y _ h => rw [map_inv₀, map_inv₀, h]
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

theorem exists_galois_conj_adjoin {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (γ : RingAut F) (g : RingAut k) (hg : ∀ c, γ (algebraMap k F c) = algebraMap k F (g c))
    {t : Set F} (ht : ∀ z ∈ t, γ z = z) (u : Ge (adjoin k t)) : ∃ v : Ge (adjoin k t), ∀ z, v.1 (γ z) = γ (u.1 z) := by
  have a : ∀ z ∈ adjoin k t, γ.symm z ∈ adjoin k t := fun z hz => by
    have e := AbsoluteGenusZero.adjoin_image_adjoin g.symm.toRingHom γ.symm.toRingHom (fun c => γ.injective (by simp [hg])) t
    refine adjoin.mono _ _ _ ?_ (e.le (subset_adjoin _ _ ⟨z, hz, rfl⟩))
    rintro _ ⟨y, hy, rfl⟩
    have : γ.symm y = y := γ.symm_apply_eq.2 (ht y hy).symm
    exact this.symm ▸ hy
  let v : F ≃ₐ[adjoin k t] F :=
    { γ.symm.trans (u.1.toRingEquiv.trans γ) with
      commutes' := fun c => (congrArg γ (u.1.commutes ⟨_, a _ c.2⟩)).trans (γ.apply_symm_apply _) }
  exact ⟨⟨v, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ v⟩, fun z => congrArg (fun x => γ (u.1 x)) (γ.symm_apply_apply z)⟩

theorem em_co {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} {c} (hc : c ∈ IR.ContinuousTwistedCocycles ψ) {q z : V} (hq : ψ q = 1) (hz : ψ z = 1) :
    c (q * z * q⁻¹) = c z := by
  induction hc using Submodule.span_induction with
  | mem c h =>
    have a := h.2 (q * z * q⁻¹) q
    have b : ψ (q * z * q⁻¹) * ψ q = 1 := by rw [← map_mul, inv_mul_cancel_right, map_mul, hq, hz, mul_one]
    rw [hq, mul_one] at b
    rw [inv_mul_cancel_right, h.2, b, hq] at a
    linear_combination -a
  | zero => rfl
  | add x y _ _ h h' => simp only [Pi.add_apply, h, h']
  | smul a x _ h => simp only [Pi.smul_apply, h]

theorem exists_finset_openNormalSubgroup_subset_nhds {M W E : Type} [Field M] [Field W] [Algebra M W] [IsGalois M W] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (i : (W ≃ₐ[M] W) →* E) (i1 : Continuous i) (i2 : Function.Surjective i) {T : Set E} (hT : T ∈ 𝓝 1) :
    ∃ (S : Finset W) (U : OpenSubgroup E), U.toSubgroup.Normal ∧ (∀ e ∈ U, e ∈ T) ∧ ∀ s, (∀ z ∈ S, s z = z) → i s ∈ U := by
  have h1 : i ⁻¹' T ∈ 𝓝 1 := i1.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 h1)
  obtain ⟨L, fd, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (N.isOpen'.mem_nhds N.toSubgroup.one_mem)
  obtain ⟨b, hb⟩ := fg_top M L
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (N.toSubgroup.map i).FiniteIndex := ⟨fun z => this.1 (zero_dvd_iff.1 (z ▸ N.toSubgroup.index_map_dvd i2))⟩
  classical
  refine ⟨b.image (↑), ⟨N.toSubgroup.map i, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.toOpenSubgroup.isClosed.isCompact.image i1).isClosed⟩,
    N.isNormal'.map i i2, ?_, fun s hs => ⟨s, hL fun x => ?_, rfl⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact interior_subset (s := i ⁻¹' T) (hN hs)
  · exact em_eq (k := M) (s.toRingEquiv.toRingHom.comp L.val.toRingHom) L.val.toRingHom (fun c => s.commutes c)
      (fun z hz => hs _ (Finset.mem_image_of_mem _ hz)) (hb.ge trivial : x ∈ _)

theorem em_ker {p : ℕ} {k k' Ω F Q : Type} [Field k] [Field k'] [Field Ω] [Field F] [Algebra k Ω] [Algebra k' F] [Group Q] [TopologicalSpace Q] {M : IntermediateField k Ω}
    {M' : IntermediateField k' F} {C 𝓘} {h : Ge M →* Q} {h' : Ge M' →* Q} (a : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M ∅ h) (b : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M' C h') : h'.ker = NuS M' ∅ {p} := by
  refine le_antisymm (b.2.2.2.1.trans_le (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v id⟩))
    (le_trans ?_ b.2.2.2.1.ge)
  refine sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ s hs => ?_⟩
  obtain ⟨V', v', e⟩ := (b.2.2.2.2.2.symm.trans a.2.2.2.2.2).le ⟨V, v, rfl⟩
  obtain ⟨s', hs', e'⟩ := e.le ⟨s, hs, rfl⟩
  refine Subgroup.mem_sInf.1 (b.2.2.2.1.le (e'.symm.trans (a.2.2.2.1.ge (Subgroup.mem_sInf.2 fun U' u' => u'.2.2.2 V' v' id s' hs')))) U u

theorem em_holds : RetractionRigidBallConclusion := by
  classical
  intro p g hp p2 hg H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, W, _, nf, _, _, _, _, _, M, hM, hG⟩ := ProSigmaFreeGroups.exists_complete_curve_genus_numberField g
  let A := algebraicClosure K W
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ K _
  let ι : A →+* PadicAlgCl p := (IsAlgClosed.lift : A →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, _, _, _, _, a, b, h, hS, h1, h2, hk⟩ := ProSigmaSurfaceGroups.completeCurveProPGroup_holds K W M ∅ hM p {p} g ⟨ι⟩ hG hg
  have sf := surfaceGroup_singleton_iff_isProPSurfaceGroup.1 hS
  have := hM.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨⟨c1, c2, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main K W M ∅ hM {p} Q h h1 h2 hk.ge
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
  have mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} _ M ∅ h := ⟨hM, h1, h2, hk, by
    obtain ⟨x, y, n⟩ := mvN sf
    obtain ⟨x, rfl⟩ := h2 x
    obtain ⟨y, rfl⟩ := h2 y
    refine ⟨x, y, fun o => n ?_⟩
    have o' : h _ = 1 := hk.ge o
    simpa [mul_inv_eq_iff_eq_mul] using o', rfl⟩
  obtain ⟨t, ht⟩ := hM.1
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
  refine H p g K A F Q E _ ι ((h.comp ρ).comp n) j π a b p2 sf ⟨cv₁, mc'.2.1, mc'.2.2.1, (em_ker mc mc').trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp)⟩ j1 j2
    ((i1.isClosedMap.isQuotientMap i1 i2).continuous_iff.2 ((FinitelyGeneratedFields.gh_cont A M).congr fun s => (e s).symm))
    (fun σ => let ⟨s, hs⟩ := FinitelyGeneratedFields.gh_surj A M hM.2.2.1 σ; ⟨i s, (e s).trans hs⟩) πk ⟨(t ∪ β.image (algebraMap K W)).image J, fun γ f c => ?_⟩ rfl rfl nf 1
    ⟨continuous_const, fun _ => rfl, 1, ?_⟩ fun O _ => ⟨O, le_rfl, 1, 0, continuous_const, fun l hl _ => .of_forall fun m => ?_⟩
  · obtain ⟨σ, hσ⟩ := AbsoluteGenusZero.f0_res (K := ℚ_[p]) (algebraMap (PadicAlgCl p) F) γ c
    obtain ⟨s, -, s1, s2⟩ := key γ σ.toRingEquiv f fun c => (hσ c).symm
    exact ⟨i s, ⟨σ.toRingEquiv, fun c => (hσ c).symm, s1⟩, s2⟩
  · have : Subgroup.closure (Set.range (1 : Fin g → Q)) = ⊥ := Subgroup.closure_eq_bot_iff.2 (by rintro _ ⟨_, rfl⟩; rfl)
    simp [this]
  obtain ⟨θ, ψ, t1, t2, t3⟩ := exists_character_primitiveRoot_pow_appr l hl m
  refine ⟨θ, ψ, t1, t2, ?_⟩
  have n1 : Subtype.val '' {y : O.toSubgroup | ψ y = 1} ∈ 𝓝 (1 : Q) := O.isOpen.isOpenMap_subtype_val.image_mem_nhds t3
  rw [(j1.isClosedEmbedding j2).isInducing.nhds_eq_comap, map_one] at n1
  obtain ⟨T, hT, n2⟩ := n1
  obtain ⟨S, U, un, u1, u2⟩ := exists_finset_openNormalSubgroup_subset_nhds i i1 i2 hT
  refine ⟨(t ∪ β.image (algebraMap K W)).image J ∪ S.image J, U, fun γ ε eu f ⟨σ, c, d⟩ u => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := key γ σ (fun z hz => f z (Finset.mem_union_left _ hz)) c
  have su := u2 s fun z hz => J.injective ((s0 z).trans (f _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))))
  obtain ⟨q, hq⟩ := πk.le (show π (i s * ε⁻¹) = 1 by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact AlgEquiv.ext fun y => ι.injective ((s1 y).trans (d y).symm))
  obtain ⟨q, q1, rfl⟩ := n2 (u1 (j q) (hq ▸ mul_mem su (inv_mem eu)))
  obtain ⟨v, w, x⟩ := s2 u
  refine ⟨v, w, fun c hc y z z' e1 e2 e3 e4 => ?_⟩
  obtain ⟨o, o1, o2⟩ := n2 (u1 (j (z' * y⁻¹ : O.toSubgroup)) (by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, e3, mul_assoc ε, mul_assoc ε]
    exact mul_mem eu (un.conj_mem _ (inv_mem eu) _)))
  have o3 : ψ z' = 1 := by rw [← inv_mul_cancel_right z' y, ← Subtype.ext o2, map_mul, o1, e4, mul_one]
  rw [← em_co hc q1 o3]
  refine congrArg c (Subtype.ext (j2 ?_))
  rw [← e2, x, e1]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, e3, hq]
  group
end ProPGrothendieck.CurveTowers
