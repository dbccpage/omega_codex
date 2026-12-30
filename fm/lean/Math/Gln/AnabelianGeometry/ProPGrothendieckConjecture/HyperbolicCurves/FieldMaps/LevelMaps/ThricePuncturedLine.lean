import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.OpenLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
theorem exists_fixedField_of_isOpen (f : L.FG) (U : Subgroup (Ge L)) (o : IsOpen (U : Set (Ge L))) : ∃ M, L ≤ M ∧ M.FG ∧ ∀ u : Ge L, u ∈ U ↔ ∀ z ∈ M, u.1 z = z := by
  classical
  have := isGalois_of_isAlgClosed_of_charZero L
  have := compactSpace_Ge L
  have := U.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Ge L ⧸ U)
  let W : ClosedSubgroup (Ω ≃ₐ[L] Ω) := ⟨U.map (Ge L).subtype, (isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (U.isClosed_of_isOpen o)⟩
  have e : ∀ u : Ge L, u ∈ U ↔ ∀ z ∈ fixedField W.1, u.1 z = z := fun u => (Subgroup.mem_map_iff_mem (Ge L).subtype_injective).symm.trans
    ((SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) u.1).symm.trans (mem_fixingSubgroup_iff _ _))
  have : ∀ g : Ge L, ∃ x ∈ fixedField W.1, g.1 x = x → g ∈ U := fun g => by
    by_contra! n
    exact (n 0 (zero_mem _)).2 ((e g).2 fun z m => (n z m).1)
  choose x m hx using this
  let S := Finset.univ.image fun q : Ge L ⧸ U => x q.out
  have le : L ⊔ adjoin K (S : Set Ω) ≤ (fixedField W.1).restrictScalars K := sup_le (fun z a => (fixedField W.1).algebraMap_mem ⟨z, a⟩) (adjoin_le_iff.2 fun z a => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    exact m _)
  refine ⟨L ⊔ adjoin K (S : Set Ω), le_sup_left, fg_sup f ⟨_, rfl⟩, fun u => ⟨fun a z b => (e u).1 a z (le b), fun a => ?_⟩⟩
  obtain ⟨w, b⟩ := QuotientGroup.mk_out_eq_mul U u
  refine (U.mul_mem_cancel_right w.2).1 (b ▸ hx _ ?_)
  have := a _ ((le_sup_right : adjoin K (S : Set Ω) ≤ _) (subset_adjoin _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (u : Ge L ⧸ U)))))
  exact (DFunLike.congr_fun (congrArg Subtype.val b) _).trans ((congrArg u.1 ((e w).1 w.2 _ (m _))).trans this)
theorem exists_complete_level_nonabelian (hp : p ≠ 2) (cv : Cv L C) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (na : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) :
    ∃ M, L ≤ M ∧ M.FG ∧ (∀ u ∈ NuS L C {p}, ∀ x ∈ M, u.1 x = x) ∧ ∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M ∅ {p} := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have j : algebraicClosure K Ω →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out] at na ⊢
  obtain ⟨Q, _, _, _, _, k, k1, k2, k3⟩ := mvQ (N := MaxProPUnramifiedKernel L C p) ⟨fun n a g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem _ (Subgroup.mem_sInf.1 a U u) g⟩
    (by rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have qt : IsStableUnramifiedProPQuotient L C p k := ⟨k1, k2, k3.ge, k3 ▸ normal_map_Nu L C p⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L qt
  obtain ⟨⟨T, e, hT⟩, cof⟩ := allCurveTowerCofinalLevels_holds p Q K Ω L C k cv qt
  obtain ⟨x, y, n⟩ := na
  obtain ⟨V, -, o, -, R, _, _, _, _, _, _, g, a, b, q, -, -, sg, qc, qs, -, -, qk⟩ := cof hp ⟨ι.some.comp j.toRingHom⟩ k3
    ⟨k x, k y, fun c => n (k3.le (by simp [MonoidHom.mem_ker, c]))⟩ T e hT ⊤ isOpen_univ
  obtain ⟨M, l, f, hM⟩ := exists_fixedField_of_isOpen cv.1 (V.comap k) (o.preimage k1)
  have := hs_alg l
  obtain ⟨ρ, r1, -, r0, -, r4⟩ := klR (C := C) (fun _ => .rfl) (inclusion l : L →+* M) fun _ => rfl
  let r : Ge M →* R := q.comp ((k.comp ρ).codRestrict V fun γ => (hM _).2 fun z m => (r0 γ z).trans (γ.1.commutes ⟨z, m⟩))
  have rc : Continuous r := qc.comp ((k1.comp r1).subtype_mk _)
  have rs : Function.Surjective r := qs.comp fun v => by
    obtain ⟨u, c⟩ := k2 v.1
    obtain ⟨γ, rfl⟩ := r4 u ((hM u).1 (show k u ∈ V from c ▸ v.2))
    exact ⟨γ, Subtype.ext c⟩
  refine ⟨M, l, f, fun u m => (hM u).1 (show k u ∈ V from (k3.ge m : k u = 1) ▸ V.one_mem), ?_⟩
  obtain ⟨u, v, c⟩ := mvN (isProPSurfaceGroup_of_surfaceSystem_top sg.2.2)
  obtain ⟨u, rfl⟩ := rs u
  obtain ⟨v, rfl⟩ := rs v
  refine ⟨u, v, fun m => ?_⟩
  have c' : r (u * v * u⁻¹ * v⁻¹) ≠ 1 := by simpa [mul_inv_eq_iff_eq_mul] using c
  obtain ⟨U, d⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton c'.symm
  obtain ⟨i, w⟩ := exists_index_openSubgroup_eq_pow_of_proP Fact.out sg.2.1 U.toOpenSubgroup
  refine d (show r _ ∈ U.toSubgroup from Subgroup.mem_sInf.1 m (U.toSubgroup.comap r) ⟨U.isNormal'.comap r, U.isOpen'.preimage rc, fun a b c => ?_, fun W w _ t s => ?_⟩) rfl
  · rw [Subgroup.index_comap_of_surjective _ rs, w] at c
    exact (Nat.prime_dvd_prime_iff_eq b Fact.out).1 (b.dvd_of_dvd_pow c)
  · have s := (stabilizes_iff_inertia ((hs_tr L).symm.trans cv.2.1) w t).2 s
    have : r t = 1 := qk.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨⟨W.comap (e : T.KK →+* Ω), fun c => ?_, fun c => w.1 (valuationSubring_eq_top_of_isAlgebraic (A := L) W fun z => ?_)⟩, fun z => ?_⟩))
    · simp [this]
    · exact show e _ ∈ W from (e.commutes c).symm ▸ w.2 _ (mem_algebraicClosure_iff.1 c.2)
    · obtain ⟨z', c'⟩ := (hT.1 (algebraMap L Ω z)).2 fun s _ => s.1.commutes z
      exact c' ▸ (c.ge trivial : z' ∈ W.comap (e : T.KK →+* Ω))
    · show e z ∈ W ↔ e (T.af (k (ρ t)) z) ∈ W
      rw [hT.2, r0, s]
omit [CharZero K] in
theorem hasTripodInfiniteImage_transfer {P : Set ℕ} (h : HasTripodInfiniteImage P K) {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω] {D} (tp : IsThreePointSet (K := K) t D) : HasInfiniteOuterImage₂ P _ D := by
  have : IsAlgClosure K⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  let ε := RatFunc.algEquivOfTranscendental t tp.1
  let J₀ := IsAlgClosure.equivOfEquiv (AlgebraicClosure (RatFunc K)) Ω ε.toRingEquiv
  have h0 : ∀ s, J₀ (algebraMap _ _ s) = algebraMap _ _ (ε s) := IsAlgClosure.equivOfEquiv_algebraMap _ _ _
  obtain ⟨J, hJ⟩ : ∃ J : AlgebraicClosure (RatFunc K) ≃ₐ[K] Ω, J (algebraMap (RatFunc K) _ RatFunc.X) = t :=
    ⟨.ofRingEquiv (f := J₀) fun c => by rw [IsScalarTower.algebraMap_apply K (RatFunc K), h0, ε.commutes]; rfl, (h0 _).trans (RatFunc.algEquivOfTranscendental_X t tp.1)⟩
  unfold HasTripodInfiniteImage at h
  generalize algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X = x at h hJ
  subst hJ
  have al := fun z => isAlgebraic_algHom_iff J.toAlgHom J.injective (a := z)
  have mp : ∀ z, J z ∈ K⟮J x⟯ ↔ z ∈ K⟮x⟯ := fun z => by
    have := adjoin_map K {x} J.toAlgHom
    rw [Set.image_singleton] at this
    exact (SetLike.ext_iff.1 this _).symm.trans ⟨fun ⟨y, a, b⟩ => J.injective b ▸ a, fun a => ⟨z, a, rfl⟩⟩
  let j : K⟮x⟯ →+* K⟮J x⟯ := (J.toRingEquiv.toRingHom.comp (algebraMap _ _)).codRestrict _ fun z => (mp _).2 z.2
  let j' : K⟮J x⟯ →+* K⟮x⟯ := (J.symm.toRingEquiv.toRingHom.comp (algebraMap _ _)).codRestrict _ fun z => (mp _).1 (by simp)
  have : Algebra.IsAlgebraic K⟮x⟯ (AlgebraicClosure (RatFunc K)) := ⟨fun z => by
    simpa using (Algebra.IsAlgebraic.isAlgebraic (J z)).ringHom_of_comp_eq j' J.symm.toRingEquiv.toRingHom j'.injective rfl⟩
  let a : K⟮x⟯ := ⟨x, mem_adjoin_simple_self _ _⟩
  have tq : IsThreePointSet (K := K) x {W | ¬ (x * (1 - x) ≠ 0 ∧ a * (1 - a) ∈ W ∧ (a * (1 - a))⁻¹ ∈ W)} := ⟨mt (al x).2 tp.1, fun V _ => not_not.trans (valuation_eq_one_iff_mem_and_inv_mem₄ V _).symm⟩
  obtain ⟨r0, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom j J.toRingEquiv.toRingHom fun _ => rfl
  obtain ⟨r1, hc', hr'⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom j' J.symm.toRingEquiv.toRingHom fun _ => rfl
  replace hr : ∀ u z, J (r0 u z) = u (J z) := hr
  replace hr' : ∀ u z, J.symm (r1 u z) = u (J.symm z) := hr'
  have e : ∀ s, r0 (r1 s) = s := fun s => AlgEquiv.ext fun z => by rw [← J.symm_apply_apply (r0 _ _), hr, hr', J.symm_apply_apply]
  have ge : ∀ u, r0 u ∈ Ge K⟮x⟯ ↔ u ∈ Ge K⟮J x⟯ := fun u => by
    rw [hs_mem, hs_mem, J.surjective.forall]
    exact forall_congr' fun z => imp_congr (al z).symm (by rw [← hr, J.injective.eq_iff])
  let r : Ge K⟮J x⟯ →* Ge K⟮x⟯ := (r0.comp (Ge _).subtype).codRestrict _ fun u => (ge _).2 u.2
  have rs : Function.Surjective r := fun s => ⟨⟨r1 s, (ge _).1 ((e s).symm ▸ s.2)⟩, Subtype.ext (e s)⟩
  intro U
  obtain ⟨s, m, i⟩ := h _ tq (U.comap r1 hc')
  refine ⟨r1 s, m, fun g o => ?_⟩
  obtain ⟨u, b, n⟩ := i _ ((ge g).2 o)
  refine ⟨r1 u, (ge _).1 ((e u).symm ▸ b), fun ⟨w, d, c⟩ => n ⟨r w, map_mem_nuS_of_mem_nuS (J := J.toRingEquiv.toRingHom) (fun z => (al z).2) P ((hc.comp continuous_subtype_val).subtype_mk _) rs
    (fun u => hr u.1) (fun V v y z => ?_) d, (congrArg r0 c).trans (by simp only [map_mul, map_inv, e])⟩⟩
  rw [tp.2 V v, valuation_eq_one_iff_mem_and_inv_mem₄] at z
  rw [tq.2 _ y, valuation_eq_one_iff_mem_and_inv_mem₄]
  rwa [← map_one J, ← map_sub, ← map_mul, ← map_inv₀, map_ne_zero] at z
end ProPGrothendieck.HyperbolicCurves
