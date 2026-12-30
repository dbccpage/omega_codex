import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedGroupProP

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [hp : Fact p.Prime]
theorem no_mc {k F P N : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [Pf P] [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    {M Y : IntermediateField k F} {C} {h : Ge M →* P} {𝓘} (i : N →* P) (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (ie : IsOpenEmbedding i) (le : M ≤ Y) (hy : ∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) (na : ∃ x y : N, x * y ≠ y * x) :
    ∃ (C' : _) (f : Ge Y →* N) (j : Ge Y →* Ge M), IsHyperbolicCurveProGroup p {p} ((i ⁻¹' ·) '' 𝓘) Y C' f ∧ (∀ t x, (j t).1 x = t.1 x) ∧ ∀ s, i (f s) = h (j s) := by
  have pro := marked_group_openSubgroup_index_eq_prime_pow mc
  have a1 := have := mc.1.2.2.2.1; a0_main h (marked_group_openSubgroup_index_eq_prime_pow mc) mc.2.1 mc.2.2.2.1
  obtain ⟨cv, hc, hs, hk, -, hI⟩ := mc
  have oj : IsOpen ((i.range.comap h : Subgroup _) : Set (Ge M)) := ie.isOpen_range.preimage hc
  have cy : Cv Y ∅ := cv_of_isOpen_fixing cv le (by convert oj using 1; exact Set.ext fun s => (hy s).symm)
  have := cv.2.2.2.1
  have := cy.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := Y)
  obtain ⟨j, jc, je, jr⟩ := exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = i.range.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : Topology.IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  let f : Ge Y →* N := (MonoidHom.ofInjective ie.injective).symm.toMonoidHom.comp ((h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩)
  have fe : ∀ s, i (f s) = h (j s) := fun s => MonoidHom.apply_ofInjective_symm ie.injective _
  have lift : ∀ x s, h s = i x → ∃ t, j t = s ∧ f t = x := fun x s e => by
    obtain ⟨t, rfl⟩ := rg.ge (show h s ∈ i.range from ⟨x, e.symm⟩)
    exact ⟨t, rfl, ie.injective ((fe t).trans e)⟩
  have fs : Function.Surjective f := fun x => let ⟨s, e⟩ := hs (i x); let ⟨t, _, w⟩ := lift x s e; ⟨t, w⟩
  have fc : Continuous f := ie.isInducing.continuous_iff.2 (by convert hc.comp jc using 1; exact funext fe)
  have := ie.isEmbedding.t2Space
  obtain ⟨C', fC, eC⟩ := NodalFibres.places_over_finite_set_base_change ((hs_tr M).symm.trans cv.2.1) (M := M) le cy.1 (cv.2.2.2.2.subset (s := C) (t := {A ∈ C | ∃ V, IsPlaceTrivialOnConstants k V ∧ V.comap (algebraMap M F) = A ∧ ¬ AbsoluteGenusZero.InertiaImage h V ⊆ {1}}) fun _ => And.left)
  have kc : ∀ V, IsPlaceTrivialOnConstants k V → (V.comap (algebraMap Y F) ∉ C' ↔ AbsoluteGenusZero.InertiaImage h V ⊆ {1}) := fun V v => (eC V v).not.trans ⟨fun o => by_contra fun n => o ⟨by_contra fun c => n (by
    rintro _ ⟨s, w, rfl⟩; exact hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v c s w)), V, v, rfl, n⟩, fun o ⟨_, W, _, e, n⟩ => n (by
      rintro _ ⟨s, w, rfl⟩
      obtain ⟨g, u, a, b⟩ := exists_conj_inertia_of_same_place e.symm s w
      rw [show s = (⟨g, algEquiv_mem_geometricGroup g⟩ : Ge M) * u * (⟨g, algEquiv_mem_geometricGroup g⟩ : Ge M)⁻¹ from eq_mul_inv_of_mul_eq (Subtype.ext (AlgEquiv.ext a)), map_mul, map_mul, show h u = 1 from o (Set.mem_image_of_mem h b)]; simp)⟩
  have kr : f.ker = MaxProPUnramifiedKernel Y C' p := le_antisymm (fun t e => Subgroup.mem_sInf.2 fun U u => by
      obtain ⟨u1, u2, ⟨b, u3⟩, u⟩ := u
      have := a1 i.range (U.map j) b ie.isOpen_range (jo.isOpenMap _ u2) ?_ ?_ ?_ (show h (j t) = 1 by rw [← fe, e, map_one])
      · exact (Subgroup.mem_map_iff_mem ji).1 this
      · rw [← rg]
        refine ⟨fun ⟨_, x, r⟩ m ⟨_, y, r'⟩ => ?_⟩
        subst r r'
        exact ⟨y * x * y⁻¹, u1.conj_mem x ((Subgroup.mem_map_iff_mem ji).1 m) y, by simp⟩
      · rw [← rg, j.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ ji, Subgroup.relIndex_top_right, u3]
      · intro V v o s w
        obtain ⟨t, rfl, -⟩ := lift 1 s ((o.le ⟨s, w, rfl⟩).trans (map_one i).symm)
        exact ⟨t, u V v ((kc V v).2 o.le) t fun x m => je t x ▸ w x m, rfl⟩) fun t m => ie.injective ((fe t).trans (Eq.trans (by_contra fun n => by
    obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := h (j t))) (Ne.symm n)
    exact w (Subgroup.mem_sInf.1 m (W.toSubgroup.comap (h.comp j)) ⟨inferInstance, W.isOpen.preimage (hc.comp jc), (pro W.toOpenSubgroup).elim fun e o => exists_eq_pow_of_dvd_prime_pow hp.1 ((Subgroup.index_comap _ _).dvd.trans ((Subgroup.relIndex_dvd_index_of_normal _ _).trans o.dvd)),
      fun V v c s a => show h (j s) ∈ W.toSubgroup from ((kc V v).1 c ⟨j s, fun x m => je s x ▸ a x m, rfl⟩).symm ▸ one_mem _⟩) rfl) (map_one i).symm))
  have iv : ∀ V, i ⁻¹' AbsoluteGenusZero.InertiaImage h V = AbsoluteGenusZero.InertiaImage f V := fun V => Set.ext fun x => ⟨fun ⟨s, w, e⟩ => (lift x s e).imp fun t o => ⟨fun z m => by rw [← je, o.1]; exact w z m, o.2⟩, by rintro ⟨t, w, rfl⟩; exact ⟨j t, fun z m => je t z ▸ w z m, (fe t).symm⟩⟩
  obtain ⟨x, y, n⟩ := fs.exists₂.1 na
  exact ⟨C', f, j, ⟨⟨cy.1, cy.2.1, cy.2.2.1, cy.2.2.2.1, fC⟩, fc, fs, kr.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel Y C' hp.1).symm, ⟨x, y, fun o => n (commutatorElement_eq_one_iff_mul_comm.1 ((map_commutatorElement f x y).symm.trans (kr.ge (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel Y C' hp.1 ▸ o))))⟩,
    hI ▸ Set.ext fun H => ⟨by rintro ⟨_, ⟨V, v, rfl⟩, rfl⟩; exact ⟨V, v, iv V⟩, by rintro ⟨V, v, rfl⟩; exact ⟨_, ⟨V, v, rfl⟩, iv V⟩⟩⟩, je, fe⟩
set_option maxHeartbeats 500000 in
theorem no_of (cz : CentralisersProcyclicMalnormal) : SecondMotivesGiveCurveStatement := by
  rintro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - g2 ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ O
  classical
  replace ij : ∀ s, X.j (h s) = i s.1 := ij
  replace iπ : ∀ s y, θ (X.π (i s) y) = s (θ y) := iπ
  let _ : Algebra Ω F := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', r, mc', hr⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := Ω) mc ht
  have := mc.1.2.2.2.1
  have := mc'.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  let ι : O →* P := O.toSubgroup.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨Y, le, hy, hz⟩ := exists_fixedField_of_isOpen₂ (ι.range.comap (h.comp r)) (ie.isOpen_range.preimage mc'.2.1)
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  obtain ⟨D, f, γ, mY, hg, fe⟩ := no_mc ι mc' ie le hy (by_contra fun o => by
    obtain ⟨x, y, w⟩ := mc.2.2.2.2.1
    obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O.isOpen O.one_mem
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    obtain ⟨z, a, b, c⟩ := cz p g _ P X.S (h x) (by omega) fun e => w (mc.2.2.2.1.le (by simp [e]))
    have n1 : (Multiplicative.ofAdd (1 : ℤ_[p])) ^ N.toSubgroup.index ≠ 1 := smul_ne_zero N.toSubgroup.index_ne_zero_of_finite (one_ne_zero (α := ℤ_[p]))
    have m := map_pow z _ _ ▸ N.toSubgroup.pow_index_mem (z (.ofAdd 1))
    obtain ⟨z', -, b', c'⟩ := cz p g _ P X.S _ (by omega) ((map_ne_one_iff z a).2 n1)
    obtain ⟨s, e⟩ := (b' _).1 (.refl _)
    have k : ∀ v, ∃ t, v = z' t := fun v => ((b' _).1 (congrArg Subtype.val (by_contra fun u => o ⟨⟨_, le (N.isNormal'.conj_mem _ m v)⟩, ⟨_, le m⟩, u⟩))).elim fun t u => c' v s t (fun u => n1 (a (by rw [e, u, map_one, map_one]))) (e ▸ u)
    obtain ⟨⟨_, u⟩, _, v⟩ := And.intro (k (h x)) (k (h y))
    exact w (mc.2.2.2.1.le (by rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, u, v, ← map_mul z', mul_comm _ (_ : Multiplicative ℤ_[p]), map_mul]; group)))
  have fx : ∀ s x, i s = X.j (ι x) → ∀ z ∈ Y, s z = z := fun s x k => by
    have c : ∀ c, s (algebraMap Ω F c) = algebraMap Ω F c := fun c => by
      refine (iπ s c).symm.trans ?_
      rw [k, (X.ex _).2 ⟨_, rfl⟩]; rfl
    let s' : Ge (adjoin Ω (t : Set F)) := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z =>
      ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv t c (fun z m => s.commutes ⟨z, ht ▸ subset_adjoin _ _ m⟩) z.1 z.2, algEquiv_mem_geometricGroup _⟩
    have : (r s').1 = s := AlgEquiv.ext (hr s')
    exact (hy s').1 ⟨x, X.inj (by rw [← k, ← this]; exact (ij _).symm)⟩
  obtain ⟨t', rfl, tt⟩ : ∃ t' : Finset F, adjoin Ω (t' : Set F) = Y ∧ t ⊆ t' := mY.1.1.elim fun u e => ⟨t ∪ u, by rw [Finset.coe_union, adjoin_union, e, sup_eq_right.2 le], Finset.subset_union_left⟩
  obtain ⟨L, fd, cv⟩ := exists_finite_constants_cv_adjoin (k := K) t' ⟨mY.1.1, mY.1.2.1, mY.1.2.2.1, mY.1.2.2.2.1, Set.finite_empty⟩
  have := cv.2.2.2.1
  obtain ⟨R, -, hR⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := adjoin L (t' : Set F)) fun z m => (adjoin_le_iff.2 fun y w => subset_adjoin L _ (tt w) : _ ≤ (adjoin L (t' : Set F)).restrictScalars K) (ht.ge m)
  replace hR : ∀ s z, R s z = s z := fun s => DFunLike.congr_fun (hR s)
  have cj : ∀ (s : F ≃ₐ[M] F) u v, (∀ z, v.1 (s z) = s (u.1 z)) → X.j (f v) = i s * X.j (f u) * (i s)⁻¹ := fun s u v w => by
    rw [show X.j (f v) = _ from (congrArg _ (fe v)).trans (ij _), show X.j (f u) = _ from (congrArg _ (fe u)).trans (ij _), ← map_inv, ← map_mul, ← map_mul]
    exact congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by simpa only [AlgEquiv.mul_apply, hr, hg] using w z))
  obtain ⟨C₂, l, ⟨c1, c2, c3, c4, ⟨x, y, c5⟩, -⟩, hl⟩ := exists_mc_descent_smaller_constants rfl mY cv fun s u v w o => Subtype.ext (X.inj ((cj (R s) u v (by simpa only [hR] using w)).trans (by simp [o])))
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.1] at c4 c5
  have := compactSpace_Ge (adjoin L (t' : Set F))
  obtain ⟨β, b1, b2⟩ := exists_bijective_h1_pullback (p := p) _ c2 c3 c4
  let S := (fixingSubgroup (F ≃ₐ[M] F) (t' : Set F)).map i
  have mS : ∀ s, i s ∈ S ↔ ∀ z ∈ t', s z = z := fun s => ⟨fun ⟨s', a, e⟩ z m => (s'.symm_apply_eq.1 (fx (s'⁻¹ * s) 1 (by simp [e]) z (subset_adjoin _ _ m))).trans (a ⟨z, m⟩), fun a => ⟨s, fun z => a z z.2, rfl⟩⟩
  refine ⟨⟨S, (ic.isClosedMap.isQuotientMap ic is).isOpen_preimage.1 ((S.comap i).isOpen_of_mem_nhds ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨t', fun s => (mS s).2⟩))⟩, L, F, _, _, ‹_›, _, C₂, IsScalarTower.toAlgHom L Ω F, (LinearEquiv.ofBijective β b1).symm.toLinearMap, fd, c1,
    fun o => c5 (o (Subgroup.commutator_mem_commutator trivial trivial)), LinearEquiv.surjective _, fun s => is.forall.2 fun e m w => (LinearEquiv.ofBijective β b1).surjective.forall₂.2 fun a b k => c3.forall₂.2 fun u v o => ?_⟩
  replace w : ∀ c, e (algebraMap Ω F c) = s (algebraMap Ω F c) := fun c => (iπ e c).symm.trans (w c)
  let δ : Ge (adjoin L (t' : Set F)) := ⟨.ofRingEquiv (f := e.toRingEquiv) (fun z => ringEquiv_fixes_adjoin_of_fixes_generators e.toRingEquiv _ (fun c : L => (w c).trans (s.commutes (algebraMap L _ c))) ((mS e).1 m) z.1 z.2) * s⁻¹, (mem_Ge_iff_fixes_algebraic _ _).2 fun z a =>
    (exists_algebraMap_eq_of_isAlgClosed ((isAlgebraic_algEquiv_apply _ s⁻¹ a).tower_top Ω)).elim fun c d => (congrArg e d.symm).trans ((w c).trans ((congrArg s d).trans (s.apply_symm_apply z)))⟩
  let u' : Ge (adjoin L (t' : Set F)) := ⟨_, (Ge_normal₃ _).conj_mem _ u.2 s⟩
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← b2, show (f.comp l) v = (f.comp l) (δ * u' * δ⁻¹) from Subtype.ext (X.inj (o.trans (cj e _ _ fun z => by
    rw [hl, hl]
    change e (s.symm (s (u.1 (s.symm (s (e.symm (e z))))))) = _
    simp only [AlgEquiv.symm_apply_apply]).symm)), ← b2]
  have ad := (h1_mem.1 (β a).2).2.1
  exact (k u u' rfl).trans (add_right_cancel (b := (β a).1 δ) ((add_comm _ _).trans ((ad δ u').symm.trans ((congrArg _ (inv_mul_cancel_right _ δ).symm).trans (ad (δ * u' * δ⁻¹) δ)))))
end ProPGrothendieck.MotivicMarkedExtensions
