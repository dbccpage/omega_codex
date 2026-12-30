import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Induction.InducedRepresentation

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
variable {p : ℕ} [Fact p.Prime] {Ω F F' : Type} [Field Ω] [Field F] [Algebra Ω F] [Field F'] [Algebra Ω F'] {C : IntermediateField Ω F} {C' : IntermediateField Ω F'}
def im (φ : F ≃+* F') {g : RingAut Ω} (h : ∀ c, φ (algebraMap Ω F c) = algebraMap Ω F' (g c)) (C : IntermediateField Ω F) : IntermediateField Ω F' := (C.toSubfield.comap φ.symm.toRingHom).toIntermediateField fun c =>
  show φ.symm _ ∈ C from (φ.symm_apply_eq.2 ((h (g.symm c)).trans (congrArg _ (g.apply_symm_apply c))).symm) ▸ C.algebraMap_mem _
theorem im_mem {φ : F ≃+* F'} {g : RingAut Ω} {h : ∀ c, φ (algebraMap Ω F c) = algebraMap Ω F' (g c)} {z} : φ z ∈ im φ h C ↔ z ∈ C := show φ.symm (φ z) ∈ C ↔ _ by rw [φ.symm_apply_apply]
variable [IsAlgClosed Ω]
theorem curve_image_ringEquiv {φ : F ≃+* F'} {g : RingAut Ω} (h : ∀ c, φ (algebraMap Ω F c) = algebraMap Ω F' (g c)) (tr : Algebra.trdeg Ω F' = 1) (cv : Cv C ∅) : Cv (im φ h C) ∅ := by
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (cv.2.1 ▸ one_ne_zero)).transcendental
  obtain ⟨t, rfl⟩ := cv.1
  have e : im φ h (adjoin Ω ↑t) = adjoin Ω (φ '' t) := le_antisymm (φ.surjective.forall.2 fun z m => by
    replace m := im_mem.1 m
    induction m using adjoin_induction with
    | mem x e => exact subset_adjoin _ _ ⟨x, e, rfl⟩
    | algebraMap x => exact h x ▸ IntermediateField.algebraMap_mem _ _
    | add x z _ _ i j => exact map_add φ x z ▸ add_mem i j
    | inv x _ i => exact map_inv₀ φ x ▸ inv_mem i
    | mul x z _ _ i j => exact map_mul φ x z ▸ mul_mem i j) (adjoin_le_iff.2 (Set.image_subset_iff.2 fun z m => im_mem.2 (subset_adjoin _ _ m)))
  exact e ▸ isCurve_adjoin_of_trdeg_eq_one tr (t.finite_toSet.image _) (e ▸ im_mem.2 x.2) fun ⟨c, k⟩ => hx (isAlgebraic_iff.2 (by
    rw [show (x : F) = algebraMap Ω F (g.symm c) from φ.injective (by rw [h, g.apply_symm_apply, k])]; exact isAlgebraic_algebraMap _))
theorem map_mem_maxProPUnramifiedKernel₃ (a : F ≃ₐ[Ω] F') (r : Ge C' →* Ge C) (hc : Continuous r)
    (hr : ∀ u z, a ((r u).1 z) = u.1 (a z)) : ∀ u ∈ MaxProPUnramifiedKernel C' ∅ p, r u ∈ MaxProPUnramifiedKernel C ∅ p := by
  intro u hu
  rw [MaxProPUnramifiedKernel, Subgroup.mem_sInf] at hu ⊢
  rintro U ⟨h1, h2, ⟨e, h3⟩, h4⟩
  refine hu (U.comap r) ⟨h1.comap r, h2.preimage hc, ?_, fun V hV _ s hs => ?_⟩
  · obtain ⟨i, -, k⟩ := (Nat.dvd_prime_pow Fact.out).1 (h3 ▸ U.relIndex_dvd_index_of_normal r.range)
    exact ⟨i, (U.index_comap r).trans k⟩
  refine h4 (V.comap a.toRingEquiv.toRingHom) ⟨fun h => hV.1 (eq_top_iff.2 fun z _ => ?_), fun x hx => ?_⟩ (by simp) _ fun z hz => ?_
  · obtain ⟨y, rfl⟩ := a.surjective z
    exact (h ▸ ValuationSubring.mem_top y : y ∈ V.comap a.toRingEquiv.toRingHom)
  · obtain ⟨c, rfl⟩ := (IsAlgebraic.isIntegral hx).mem_range_algebraMap_of_minpoly_splits (K := Ω) (IsAlgClosed.splits _)
    change a _ ∈ V
    rw [a.commutes]
    exact hV.2 _ (isAlgebraic_algebraMap _)
  · have := hs (a z) hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rwa [← hr, ← map_sub, map_eq_zero, ← map_inv₀] at this
variable [IsAlgClosed F] [IsAlgClosed F']
omit [IsAlgClosed F'] in
theorem exists_restriction_hom_pullback (hC : Cv C ∅) (hC' : Cv C' ∅) (a : F ≃ₐ[Ω] F') (ha : ∀ z ∈ C, a z ∈ C') : ∃ (r : Ge C' →* Ge C) (τ : CompleteCurveHomSpan p C →ₗ[ℂ_[p]] CompleteCurveHomSpan p C'), Continuous r ∧ (∀ l u, (τ l).1 u = l.1 (r u)) ∧ ∀ u z, a ((r u).1 z) = u.1 (a z) := by
  have := hC.2.2.2.1
  have := hC'.2.2.2.1
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom (M := C) (M' := C') ((a.toRingEquiv.toRingHom.comp (algebraMap C F)).codRestrict C' fun z => ha z.1 z.2) a.toRingEquiv.toRingHom fun _ => rfl
  let r : Ge C' →* Ge C := (r0.comp (Ge C').subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed C _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, a ((r u).1 z) = u.1 (a z) := fun u z => hr u.1 z
  exact ⟨r, (LinearMap.funLeft ℂ_[p] ℂ_[p] r).restrict fun l m => let ⟨q1, q2, q3⟩ := hc_mem.1 m
      hc_mem.2 ⟨q1.comp h1, fun x y => (congrArg l (r.map_mul x y)).trans (q2 _ _), fun u o => q3 _ (map_mem_maxProPUnramifiedKernel₃ a r h1 h3 u o)⟩, h1, fun _ _ => rfl, h3⟩
theorem exists_restriction_equiv_pullback (hC : Cv C ∅) (hC' : Cv C' ∅) (a : F ≃ₐ[Ω] F') (ha : ∀ z, a z ∈ C' ↔ z ∈ C) : ∃ (r : Ge C' ≃* Ge C) (τ : CompleteCurveHomSpan p C ≃ₗ[ℂ_[p]] CompleteCurveHomSpan p C'), Continuous r ∧ (∀ l u, (τ l).1 u = l.1 (r u)) ∧ ∀ u z, a ((r u).1 z) = u.1 (a z) := by
  obtain ⟨r, τ, c, h1, h2⟩ := exists_restriction_hom_pullback (p := p) hC hC' a fun z => (ha z).2
  obtain ⟨r', τ', -, k1, k2⟩ := exists_restriction_hom_pullback (p := p) hC' hC a.symm fun z m => (ha _).1 (by simpa using m)
  have e1 : ∀ u, r' (r u) = u := fun u => Subtype.ext (AlgEquiv.ext fun z => a.symm.injective (by rw [k2, a.eq_symm_apply, h2, a.apply_symm_apply]))
  have e2 : ∀ u, r (r' u) = u := fun u => Subtype.ext (AlgEquiv.ext fun z => a.injective (by rw [h2, ← a.symm_apply_eq, k2, a.symm_apply_apply]))
  exact ⟨⟨⟨r, r', e1, e2⟩, r.map_mul⟩, .ofLinearMap τ τ' (LinearMap.ext fun l => Subtype.ext (funext fun u => (h1 _ u).trans ((k1 _ _).trans (congrArg _ (e1 u))))) (LinearMap.ext fun l => Subtype.ext (funext fun u =>
    (k1 _ u).trans ((h1 _ _).trans (congrArg _ (e2 u))))), c, h1, h2⟩
omit [IsAlgClosed Ω] in
theorem nonempty_algEquiv_of_trdeg_eq_one (h : Algebra.trdeg Ω F = 1) (h' : Algebra.trdeg Ω F' = 1) : Nonempty (F ≃ₐ[Ω] F') := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis Ω F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis Ω F'
  obtain ⟨e⟩ := Cardinal.eq.1 ((hs.cardinalMk_eq_trdeg.trans h).trans (ht.cardinalMk_eq_trdeg.trans h').symm)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let ε := (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv Ω e)).trans ht.1.aevalEquiv
  exact ⟨.ofRingEquiv (f := IsAlgClosure.equivOfEquiv F F' ε.toRingEquiv) fun c => (IsAlgClosure.equivOfEquiv_algebraMap F F' ε.toRingEquiv (algebraMap Ω _ c)).trans (congrArg _ (ε.commutes c))⟩
theorem exists_ringAut_conj_ringEquiv {A B : Type} [Ring A] [Ring B] (φ : A ≃+* B) (a : RingAut A) : ∃ a' : RingAut B, ∀ z, a' (φ z) = φ (a z) := ⟨φ.symm.trans (a.trans φ), fun z => by simp⟩
theorem exists_pi_linearEquiv_conj_apply {k I : Type} [Field k] {V W : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (τ : ∀ i, V i ≃ₗ[k] W i) :
    ∃ Θ : (∀ i, V i) ≃ₗ[k] ∀ i, W i, ∀ B l j, Θ.conj B l j = τ j (B (fun i => (τ i).symm (l i)) j) := ⟨.piCongrRight τ, fun _ _ _ => rfl⟩
theorem finsum_conjNormal_quotient_comap {G G' A : Type} [Group G] [Group G'] [AddCommMonoid A] (R : G' ≃* G) {N : Subgroup G} [n : N.Normal] {g : N → A} (h : ∀ a y, g (a * y * a⁻¹) = g y) {g' : N.comap R.toMonoidHom → A} (e : ∀ u, g' u = g ⟨R u, u.2⟩) (u) :
    ∑ᶠ t : G ⧸ N, g (MulAut.conjNormal t.out ⟨R u.1, u.2⟩) = ∑ᶠ t : G' ⧸ N.comap R.toMonoidHom, g' (MulAut.conjNormal t.out u) := by
  let π := QuotientGroup.congr (N.comap R.toMonoidHom) N R (Subgroup.map_comap_eq_self_of_surjective R.surjective _)
  refine (finsum_eq_of_bijective π π.bijective fun t => ?_).symm
  rw [e, ← h ⟨(π t).out * (R t.out)⁻¹, n.mem_comm (QuotientGroup.eq.1 ((congrArg π (QuotientGroup.out_eq' t)).trans (QuotientGroup.out_eq' _).symm))⟩]
  exact congrArg g (Subtype.ext (show _ * R (t.out * u * t.out⁻¹) * _ = _ * R u * _ by simp [mul_assoc]))
omit [IsAlgClosed Ω] [IsAlgClosed F] [IsAlgClosed F'] in
theorem transport_mem_co {r : ℕ} {C : Fin r → IntermediateField Ω F} {C' : Fin r → IntermediateField Ω F'} (φ : F ≃ₐ[Ω] F') {R : ∀ i, Ge (C' i) ≃* Ge (C i)} {τ : ∀ i, CompleteCurveHomSpan p (C i) ≃ₗ[ℂ_[p]] CompleteCurveHomSpan p (C' i)} {T : End ℂ_[p] (CurveHomProduct p C) → End ℂ_[p] (CurveHomProduct p C')} (c : ∀ i, Continuous (R i))
    (k1 : ∀ i l u, (τ i l).1 u = l.1 (R i u)) (k2 : ∀ i u z, φ ((R i u).1 z) = u.1 (φ z)) (k3 : ∀ i l u, ((τ i).symm l).1 (R i u) = l.1 u) (k4 : ∀ B l k, T B l k = τ k (B (fun i => (τ i).symm (l i)) k)) : ∀ B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C, T B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C' := by
  rintro B ⟨i, j, b, N, f, f1, f2⟩
  have nN := N.isNormal'
  refine ⟨i, j, φ.symm.trans (b.trans φ), ⟨N.toOpenSubgroup.comap (R j).toMonoidHom (c j), nN.comap _⟩, fun u => (R i).symm (f ⟨R j u, u.2⟩), fun u => φ.surjective.forall.2 fun z => by
    simp only [AlgEquiv.trans_apply, φ.symm_apply_apply, ← k2, MulEquiv.apply_symm_apply, f1], fun l => ⟨fun k o => by rw [k4, (f2 _).1 k o, map_zero], fun u => ?_⟩⟩
  have fm : ∀ s y, f (s * y) = f s * f y := fun s y => Subtype.ext (AlgEquiv.ext (b.surjective.forall.2 fun z => by rw [f1, Subgroup.coe_mul (Ge (C i)), AlgEquiv.mul_apply, f1, f1]; rfl))
  have fc : ∀ s y, f (s * y * s⁻¹) = f s * f y * (f s)⁻¹ := fun s y => eq_mul_inv_of_mul_eq (by rw [← fm, ← fm, inv_mul_cancel_right])
  have := finsum_conjNormal_quotient_comap (N := N.toSubgroup) (R j) (g := fun y => ((τ i).symm (l i)).1 (f y)) (g' := fun u => (l i).1 ((R i).symm (f ⟨R j u, u.2⟩))) (fun s y => (congrArg ((τ i).symm (l i)).1 (fc s y)).trans (hc_apply_conj (mem_hc_of_mem_span ((τ i).symm (l i))) (f s) (f y)))
    (fun u => (k3 i (l i) _).symm.trans (congrArg ((τ i).symm (l i)).1 ((R i).apply_symm_apply _))) u
  exact (congrArg (fun y : CompleteCurveHomSpan p (C' j) => y.1 u.1) (k4 B l j)).trans ((k1 j _ u.1).trans (((f2 fun i => (τ i).symm (l i)).2 ⟨R j u, u.2⟩).trans this))
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
theorem exists_linearEquiv_isSmoothCurveAction_conj {ϖ : Γ → Ω → Ω} {r : ℕ} {C : Fin r → IntermediateField Ω F} {ρ : Γ → End ℂ_[p] (CurveHomProduct p C)} (φ : F ≃ₐ[Ω] F') (tr : Algebra.trdeg Ω F' = 1) (h : IsSmoothCurveAction C ϖ ρ) :
    ∃ (C' : Fin r → IntermediateField Ω F') (Θ : CurveHomProduct p C ≃ₗ[ℂ_[p]] CurveHomProduct p C'), IsSmoothCurveAction C' ϖ (fun e => Θ.conj (ρ e)) ∧ ∀ B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C, Θ.conj B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C' := by
  obtain ⟨σ, a, h1, h2⟩ := h
  obtain ⟨C', cv, m⟩ : ∃ C' : Fin r → IntermediateField Ω F', (∀ i, Cv (C' i) ∅) ∧ ∀ i z, φ z ∈ C' i ↔ z ∈ C i := ⟨_, fun i => curve_image_ringEquiv (φ := φ.toRingEquiv) (g := 1) φ.commutes tr (h1 i).1, fun i z => im_mem⟩
  choose R τ c k1 k2 using fun i => exists_restriction_equiv_pullback (p := p) (h1 i).1 (cv i) φ (m i)
  have k3 : ∀ i l u, ((τ i).symm l).1 (R i u) = l.1 u := fun i l u => by rw [← k1, LinearEquiv.apply_symm_apply]
  obtain ⟨Θ, k4⟩ := exists_pi_linearEquiv_conj_apply τ
  choose a' k5 using fun e i => exists_ringAut_conj_ringEquiv φ.toRingEquiv (a e i)
  replace k5 : ∀ e i z, a' e i (φ z) = φ (a e i z) := k5
  refine ⟨C', Θ, ⟨σ, a', fun i => ⟨cv i, φ.surjective.forall.2 fun z o => ⟨by simpa only [k5, φ.injective.eq_iff] using ((h1 i).2 z ((m i z).1 o)).1, fun e e' => by rw [k5, k5, k5, ((h1 i).2 z ((m i z).1 o)).2]⟩⟩,
    fun e i => ⟨fun c => by rw [← φ.commutes, k5, (h2 e i).1, φ.commutes], φ.surjective.forall.2 fun z => by rw [k5, m, m, (h2 e i).2.1], fun l u v o => by
      rw [k4, k1, (h2 e i).2.2 _ (R i u) _ fun z => φ.injective (by rw [k2, ← k5, o, ← k2, k5]), k3]⟩⟩, ?_⟩
  exact transport_mem_co φ c k1 k2 k3 k4
omit [IsAlgClosed F'] in
theorem exists_curveAction_finite_family [IsTopologicalGroup Γ] {J : Type} [Finite J] {D : J → IntermediateField Ω F} {ϖ : Γ → Ω → Ω} (σ : Γ →* Equiv.Perm J) (a : Γ → J → ConstantPreservingAutomorphisms Ω F) (cv : ∀ i, Cv (D i) ∅) (a1 : ∀ e i c, (a e i).1.2 c = ϖ e c)
    (a3 : ∀ e i z, (a e i).1.1 z ∈ D (σ e i) ↔ z ∈ D i) (a4 : ∀ e e' i, ∀ z ∈ D i, (a (e' * e) i).1.1 z = (a e' (σ e i)).1.1 ((a e i).1.1 z)) (a5 : ∀ i, ∀ z ∈ D i, ∀ᶠ e in nhds 1, σ e i = i ∧ (a e i).1.1 z = z) :
    ∃ (n : ℕ) (ε : Fin n ≃ J) (ρ : Γ →* End ℂ_[p] (CurveHomProduct p (D ∘ ε))), IsSmoothCurveAction (D ∘ ε) ϖ ρ ∧ ∀ e l k k', ε k' = σ e (ε k) → (∀ z ∈ D (ε k), (a e (ε k)).1.1 z ∈ D (ε k')) ∧ CarriesFunctionTo (a e (ε k)).1.1 (l k).1 (ρ e l k').1 := by
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin J
  let σ' := ε.permCongrHom.toMonoidHom.comp σ
  have s : ∀ e k, ε.symm (σ' e k) = σ e (ε.symm k) := fun e k => ε.symm_apply_apply _
  have b3 : ∀ e i z, (a e (ε.symm i)).1.1 z ∈ D (ε.symm (σ' e i)) ↔ z ∈ D (ε.symm i) := fun e i z => s e i ▸ a3 e _ z
  have b4 : ∀ e e' i, ∀ z ∈ D (ε.symm i), (a (e' * e) (ε.symm i)).1.1 z = (a e' (ε.symm (σ' e i))).1.1 ((a e (ε.symm i)).1.1 z) := fun e e' i => s e i ▸ a4 e e' _
  obtain ⟨ρ, h⟩ := in_rho (p := p) (C := D ∘ ε.symm) (fun i => cv _) σ' (fun e i => a e (ε.symm i)) b3 b4
  refine ⟨n, ε.symm, ρ, ⟨σ', fun e i => (a e (ε.symm i)).1.1, fun i => ⟨cv _, fun z m => ⟨isOpen_stabilizer_of_eventually σ' (fun e i => (a e (ε.symm i)).1.1) i z (fun e e' => b4 e e' i z m)
    ((a5 _ z m).mono fun e o => ⟨ε.symm.injective ((s e i).trans o.1), o.2⟩), fun e e' => b4 e e' i z m⟩⟩, fun e i => ⟨fun c => a1 e _ c ▸ (a e _).2 c, b3 e i, fun l => h e l i⟩⟩, fun e l k k' o => ?_⟩
  obtain rfl := ε.symm.injective (o.trans (s e k).symm)
  exact ⟨fun z => (b3 e k z).2, h e l k⟩
omit [IsAlgClosed F'] [IsAlgClosed F] in
theorem subfamily_projection_inclusion_equivariant {r n : ℕ} {C : Fin r → IntermediateField Ω F} {C' : Fin n → IntermediateField Ω F} {ι : Fin r → Fin n} (inj : Function.Injective ι) (e : C = C' ∘ ι) : ∃ (i : CurveHomProduct p C →ₗ[ℂ_[p]] CurveHomProduct p C') (q : CurveHomProduct p C' →ₗ[ℂ_[p]] CurveHomProduct p C),
    q ∘ₗ i = .id ∧ (∀ B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C, i ∘ₗ B ∘ₗ q ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C') ∧ ∀ (ρ' : End ℂ_[p] (CurveHomProduct p C')) (s : Equiv.Perm (Fin n)) (a : Fin n → RingAut F), (∀ l k, (∀ z ∈ C' k, a k z ∈ C' (s k)) ∧ CarriesFunctionTo (a k) (l k).1 (ρ' l (s k)).1) →
      ((∀ j j', s (ι j) ≠ ι j') → q ∘ₗ ρ' ∘ₗ i = 0) ∧ ∀ g σ ρ, IsCurvePermutingAction C g σ (a ∘ ι) ρ → (∀ j, s (ι j) = ι (σ j)) → q ∘ₗ ρ' = ρ ∘ₗ q ∧ ρ' ∘ₗ i = i ∘ₗ ρ := by
  classical
  subst e
  obtain ⟨i, i1, i2⟩ : ∃ i : CurveHomProduct p (C' ∘ ι) →ₗ[ℂ_[p]] CurveHomProduct p C', (∀ l j, i l (ι j) = l j) ∧ ∀ l k, (∀ j, ι j ≠ k) → i l k = 0 := ⟨∑ j, LinearMap.single ℂ_[p] _ (ι j) ∘ₗ LinearMap.proj j,
    fun l j => by rw [LinearMap.sum_apply, Finset.sum_apply]; exact (Finset.sum_eq_single j (fun k _ o => Pi.single_eq_of_ne (inj.ne o.symm) _) (by simp)).trans (Pi.single_eq_same _ _),
    fun l k o => by rw [LinearMap.sum_apply, Finset.sum_apply]; exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (o j).symm _⟩
  refine ⟨i, LinearMap.pi fun j => LinearMap.proj (ι j), LinearMap.ext fun l => funext (i1 l), ?_, fun ρ' s a h => ?_⟩
  · rintro B ⟨j, j', b, N, f, f1, f2⟩
    refine ⟨ι j, ι j', b, N, f, f1, fun l => ⟨fun k o => (em (∃ j, ι j = k)).elim ?_ fun n => i2 _ k (not_exists.1 n), fun u => (congrArg (·.1 u.1) (i1 _ j')).trans ((f2 _).2 u)⟩⟩
    rintro ⟨k, rfl⟩
    exact (i1 _ k).trans ((f2 _).1 k (mt (congrArg ι) o))
  have z : ∀ l k k', k' = s k → (∀ j, ι j ≠ k) → ρ' (i l) k' = 0 := fun l k k' e o => e ▸ Subtype.ext (transport_unique (h (i l) k).1 (h (i l) k).2 (by rw [i2 l k o]; exact fun _ _ _ => rfl))
  refine ⟨fun o => LinearMap.ext fun l => funext fun j => z l _ _ (s.apply_symm_apply _).symm fun j' e => o j' j (e ▸ s.apply_symm_apply _), fun g σ ρ sy o => ?_⟩
  have y : ∀ l j, ρ' l (ι j) = ρ (fun j => l (ι j)) j := fun l => σ.surjective.forall.2 fun j => Subtype.ext (transport_unique (fun z => ((sy j).2.1 z).2) (o j ▸ (h l (ι j)).2 :) ((sy j).2.2 fun j => l (ι j)))
  refine ⟨LinearMap.ext fun l => funext (y l), LinearMap.ext fun l => funext fun k => (em (∃ j, ι j = k)).elim ?_ fun n => (z l _ _ (s.apply_symm_apply _).symm fun j e => n ⟨_, (o j).symm.trans (e ▸ s.apply_symm_apply _)⟩).trans (i2 _ k (not_exists.1 n)).symm⟩
  rintro ⟨j, rfl⟩
  exact (y _ j).trans ((congrArg (ρ · j) (funext (i1 l))).trans (i1 _ j).symm)
end ProPGrothendieck.MonodromyTensorLemmas.V
