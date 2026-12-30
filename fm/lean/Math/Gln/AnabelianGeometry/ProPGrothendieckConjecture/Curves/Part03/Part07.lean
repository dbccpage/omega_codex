import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveTowers
open IntermediateField
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations IsActionOnCohomology)
section
variable {V V' R : Type} [Group V] [TopologicalSpace V] [Group V'] [TopologicalSpace V'] [Field R] [TopologicalSpace R] {ψ : V →* R} {ψ' : V' →* R}
theorem comp_mem_Zc_of_continuous {f : V →* V'} (hf : Continuous f) (w : ∀ y, ψ y = ψ' (f y)) {c} (m : c ∈ ContinuousTwistedCocycles ψ') : c ∘ f ∈ ContinuousTwistedCocycles ψ :=
  (Submodule.span_le (p := (ContinuousTwistedCocycles ψ).comap (LinearMap.funLeft R R f))).2 (fun c h => Submodule.subset_span ⟨h.1.comp hf, fun u v => by
    simp only [LinearMap.funLeft_apply, map_mul, h.2, w]⟩) m
omit [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace R] in
theorem comp_mem_Bc {f : V → V'} (w : ∀ y, ψ y = ψ' (f y)) {c} (m : c ∈ TwistedCoboundaries ψ') : c ∘ f ∈ TwistedCoboundaries ψ :=
  (Submodule.span_le (p := (TwistedCoboundaries ψ).comap (LinearMap.funLeft R R f))).2 (by
    rintro _ rfl
    exact Submodule.subset_span (funext fun y => by simp only [LinearMap.funLeft_apply, w])) m
variable (e : V' ≃* V) (c1 : Continuous e) (c2 : Continuous e.symm) (w : ∀ y, ψ y = ψ' (e.symm y))
include c1 c2 w
theorem comp_symm_mem_Zc_iff {c : V' → R} : c ∘ e.symm ∈ ContinuousTwistedCocycles ψ ↔ c ∈ ContinuousTwistedCocycles ψ' := ⟨fun m => by
  have := comp_mem_Zc_of_continuous (f := e.toMonoidHom) (ψ := ψ') c1 (fun y => by simp [w]) m
  rwa [show (c ∘ e.symm) ∘ e.toMonoidHom = c from funext fun y => by simp] at this, comp_mem_Zc_of_continuous (f := e.symm.toMonoidHom) c2 w⟩
omit [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace R] c1 c2 in
theorem comp_symm_mem_iff {c : V' → R} : c ∘ e.symm ∈ TwistedCoboundaries ψ ↔ c ∈ TwistedCoboundaries ψ' := ⟨fun m => by
  have := comp_mem_Bc (f := e) (ψ := ψ') (fun y => by simp [w]) m
  rwa [show (c ∘ e.symm) ∘ e = c from funext fun y => by simp] at this, comp_mem_Bc w⟩
theorem exists_conj_trace_eq {k : V' → V'} {A} (a : IsActionOnCohomology ψ' k A) : ∃ B, IsActionOnCohomology ψ (e ∘ k ∘ e.symm) B ∧ LinearMap.trace _ _ B = LinearMap.trace _ _ A := by
  let F := LinearEquiv.funCongrLeft R R e.symm.toEquiv
  let E : ContinuousTwistedCocycles ψ' ≃ₗ[R] ContinuousTwistedCocycles ψ := F.ofSubmodules _ _ (Submodule.ext <| F.surjective.forall.2 fun c =>
    (Submodule.mem_map_equiv _).trans (by rw [F.symm_apply_apply]; exact (comp_symm_mem_Zc_iff e c1 c2 w).symm))
  let D : IR.TwistedFirstCohomology ψ' ≃ₗ[R] IR.TwistedFirstCohomology ψ := Submodule.Quotient.equiv _ _ E (Submodule.ext <| E.surjective.forall.2 fun c =>
    (Submodule.mem_map_equiv _).trans (by rw [E.symm_apply_apply]; exact (comp_symm_mem_iff e w).symm))
  have d : ∀ c, D (Submodule.Quotient.mk c) = Submodule.Quotient.mk (E c) := fun _ => rfl
  refine ⟨D.conj A, E.surjective.forall.2 fun c => ?_, LinearMap.trace_conj' A D⟩
  obtain ⟨c', h, h'⟩ := a c
  refine ⟨E c', funext fun y => ?_, by rw [← d, ← d, LinearEquiv.conj_apply_apply, D.symm_apply_apply, h']⟩
  show c'.1 (e.symm y) = c.1 (e.symm (e (k (e.symm y))))
  rw [h, e.symm_apply_apply]
  rfl
end
section
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] {G : Set (Q → Q)} {G' : Set (Q' → Q')} {O : Subgroup Q} {O' : Subgroup Q'}
  (e : O' ≃* O) (c1 : Continuous e) (c2 : Continuous e.symm) (H : ∀ k ∈ HomologyTrivialStabilizer₂ p G' O', e ∘ k ∘ e.symm ∈ HomologyTrivialStabilizer₂ p G O)
include c1 c2 H
theorem Ir_of_Ir_transport (i : ActsIrreduciblyOnLayer p G' O') : ActsIrreduciblyOnLayer p G O := by
  obtain ⟨ψ, a, b, i⟩ := i
  have w : ∀ y, ψ.comp e.symm.toMonoidHom y = ψ (e.symm y) := fun _ => rfl
  let F := LinearEquiv.funCongrLeft ℂ_[p] ℂ_[p] e.symm.toEquiv
  refine ⟨ψ.comp e.symm.toMonoidHom, a.comp c2, fun z => b (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun z (e y)), fun W l1 l2 s => ?_⟩
  refine (i (W.comap F.toLinearMap) (fun c m => l1 ((comp_symm_mem_iff e w).2 m)) (fun c m => (comp_symm_mem_Zc_iff e c1 c2 w).1 (l2 m)) fun k m c n => ?_).imp
    (fun z => Submodule.ext <| F.surjective.forall.2 fun c => (SetLike.ext_iff.1 z c).trans (comp_symm_mem_iff e w).symm)
    fun z => Submodule.ext <| F.surjective.forall.2 fun c => (SetLike.ext_iff.1 z c).trans (comp_symm_mem_Zc_iff e c1 c2 w).symm
  have := s _ (H k m) _ n
  rwa [show F.toLinearMap c ∘ e ∘ k ∘ e.symm = F.toLinearMap (c ∘ k) from funext fun y => congrArg c (e.symm_apply_apply _)] at this
theorem Nt_of_Nt_transport (i : DetectsOrderPTranslations p G' O') : DetectsOrderPTranslations p G O := fun ζ a b c => by
  obtain ⟨ψ, N, A, B, h1, h2, h3, h4, k, m, h5, h6, h7⟩ := i (ζ.comp e.toMonoidHom) (a.comp c1)
    (fun z => b (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun z (e.symm y))) (MonoidHom.ext fun y => DFunLike.congr_fun c (e y))
  obtain ⟨A', a1, a2⟩ := exists_conj_trace_eq (ψ := ψ.comp e.symm.toMonoidHom) e c1 c2 (fun _ => rfl) h5
  obtain ⟨B', b1, b2⟩ := exists_conj_trace_eq (ψ := ψ.comp e.symm.toMonoidHom * ζ) e c1 c2 (fun _ => by simp) h6
  refine ⟨ψ.comp e.symm.toMonoidHom, N.map e.toEquiv.permCongrHom.toMonoidHom, A', B', h1.comp c2,
    fun z => h2 (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun z (e y)), fun z => h3 (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun z (e y)), ?_,
    e.toEquiv.permCongrHom k, (Subgroup.map_commutator N N e.toEquiv.permCongrHom.toMonoidHom).le ⟨k, m, rfl⟩, a1, b1, by rwa [a2, b2]⟩
  rintro _ ⟨k, m, rfl⟩
  exact H _ (h4 k m)
end
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω}
theorem exists_place_inertia_conj {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) {t : Ge M} (i : ∀ x ∈ V, V.valuation (t.1 x - x) < 1) (g : Ge M) :
    ∃ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W ∧ ∀ x ∈ W, W.valuation ((g * t * g⁻¹).1 x - x) < 1 := by
  have hm : ∀ x, x ∈ V.comap (g.1.symm : Ω →+* Ω) ↔ g.1.symm x ∈ V := fun _ => Iff.rfl
  refine ⟨V.comap (g.1.symm : Ω →+* Ω), ⟨fun e => v.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => v.2 _ (isAlgebraic_algEquiv_apply M g.1.symm hx)⟩, fun x hx => ?_⟩
  · have : g.1 x ∈ V.comap (g.1.symm : Ω →+* Ω) := e ▸ trivial
    rwa [hm, g.1.symm_apply_apply] at this
  · have := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (i _ ((hm x).1 hx))
    have e : g.1.symm ((g * t * g⁻¹).1 x - x) = t.1 (g.1.symm x) - g.1.symm x := by
      rw [map_sub]
      exact congrArg (· - _) (g.1.symm_apply_apply _)
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, hm, map_inv₀, e, ← map_eq_zero_iff _ g.1.symm.injective, e]
    exact this
end
theorem exists_curve_group_of_openSubgroup {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {M : IntermediateField (PadicAlgCl p) Ω} {h : Ge M →* Y.Q} (G : HyperbolicCurves.IsProPCurveGroup p ∅ h)
    (O : OpenSubgroup Y.Q) : ∃ (L : IntermediateField (PadicAlgCl p) Ω) (j : Ge L →* Ge M) (h' : Ge L →* O.toSubgroup), HyperbolicCurves.IsProPCurveGroup p ∅ h' ∧ (∀ t x, (j t).1 x = t.1 x) ∧ (∀ t, (h' t).1 = h (j t)) ∧
      (∀ u, h u ∈ O → u ∈ j.range) ∧ ∀ z, z ∈ L ↔ ∀ u, h u ∈ O → u.1 z = z := by
  obtain ⟨v, hc, hs, hk⟩ := G
  have := v.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have o : IsOpen (O.toSubgroup.comap h : Set (Ge M)) := O.isOpen.preimage hc
  let W : ClosedSubgroup (Ω ≃ₐ[M] Ω) := ⟨(O.toSubgroup.comap h).comap ((MonoidHom.id _).codRestrict _ AbsoluteGenusZero.algEquiv_mem_geometricGroup),
    (Subgroup.isClosed_of_isOpen _ o).preimage (continuous_id.subtype_mk AbsoluteGenusZero.algEquiv_mem_geometricGroup)⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (fixedField W.1).restrictScalars (PadicAlgCl p) := ⟨_, rfl⟩
  have e : ∀ u : Ge M, h u ∈ O ↔ ∀ z ∈ L, u.1 z = z := fun u => hL ▸
    (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) u.1).symm.trans (mem_fixingSubgroup_iff _ _)
  have l : M ≤ L := fun x m => hL ▸ (fixedField W.1).algebraMap_mem ⟨x, m⟩
  have cv := AbsoluteGenusZero.cv_of_isOpen_fixing v l (by convert o using 1; exact Set.ext fun u => (e u).symm)
  have := cv.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨j, jc, je, jr⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have r1 : ∀ s, h.comp j s ∈ O.toSubgroup := fun s => (e _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)
  have r2 : ∀ u, h u ∈ O → u ∈ j.range := fun s m => jr s ((e s).1 m)
  have jo : Topology.IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by
    convert o using 1
    exact Set.ext fun u => ⟨fun ⟨s, w⟩ => w ▸ r1 s, r2 u⟩⟩
  refine ⟨L, j, (h.comp j).codRestrict _ r1, ⟨cv, (hc.comp jc).subtype_mk _, fun y => ?_, Subgroup.ext fun s => ?_⟩, je, fun _ => rfl, r2,
    fun z => ⟨fun m u n => (e u).1 n z m, fun m => hL ▸ fun s => m ⟨s.1, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩ s.2⟩⟩
  · obtain ⟨u, w⟩ := hs y
    obtain ⟨t, rfl⟩ := r2 u (w ▸ y.2)
    exact ⟨t, Subtype.ext w⟩
  rw [MonoidHom.ker_codRestrict, ← MonoidHom.comap_ker, hk, Subgroup.mem_comap]
  refine ⟨fun m => Subgroup.mem_sInf.2 fun U ⟨n, a, ⟨b, hb⟩, c⟩ => ?_, fun m => Subgroup.mem_sInf.2 fun U ⟨n, a, ⟨b, hb⟩, c⟩ => ?_⟩
  · let H := U.map j
    have ho : IsOpen (H : Set (Ge M)) := jo.isOpenMap _ a
    have := H.quotient_finite_of_isOpen ho
    have := Subgroup.finiteIndex_of_finite_quotient (H := H)
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
    have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
    obtain ⟨k, hk'⟩ := Y.pro ⟨O.toSubgroup.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.toSubgroup.normalCore_isClosed O.isClosed)⟩
    refine (Subgroup.mem_map_iff_mem ji).1 (H.normalCore_le (Subgroup.mem_sInf.1 m _ ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)),
      IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨k + b, ?_⟩), fun V w o s i g => ?_⟩))
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
      intro g
      obtain ⟨t, ht⟩ := r2 ((g * x * g⁻¹) ^ p ^ k) (O.toSubgroup.normalCore_le (by rw [map_pow, ← hk']; exact Subgroup.pow_index_mem _ _))
      rw [← conj_pow, ← conj_pow, ← ht, ← map_pow, ← hb]
      exact ⟨_, U.pow_index_mem t, rfl⟩
    · obtain ⟨V', w', i'⟩ := exists_place_inertia_conj w i g
      have z : h s = 1 := hk.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V w o s i)
      obtain ⟨t, ht⟩ := r2 (g * s * g⁻¹) (by simp [z, one_mem])
      exact ⟨t, c V' w' (Set.notMem_empty _) t fun x m => by rw [← je, ht]; exact i' x m, ht⟩
  · refine Subgroup.mem_sInf.1 m (U.comap j) ⟨n.comap _, a.preimage jc, ?_, fun V w _ t i => c V w (Set.notMem_empty _) _ fun x m => je t x ▸ i x m⟩
    rw [Subgroup.index_comap]
    exact exists_eq_pow_of_dvd_prime_pow hp.out (hb ▸ Subgroup.relIndex_dvd_index_of_normal _ _)
theorem exists_action_of_fixing_padic_and_generators {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] (T : Finset Ω) (γ : RingAut Ω) (a : ∀ z ∈ T, γ z = z)
    (b : ∀ c : ℚ_[p], γ (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) :
    ∃ f : Ge (adjoin (PadicAlgCl p) (T : Set Ω)) →* Ge (adjoin (PadicAlgCl p) (T : Set Ω)), ∀ u z, (f u).1 (γ z) = γ (u.1 z) := by
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  let g : Ω ≃ₐ[ℚ_[p]] Ω := .ofRingEquiv (f := γ) b
  have k : ∀ u : Ge (adjoin (PadicAlgCl p) (T : Set Ω)), ∃ v : Ge (adjoin (PadicAlgCl p) (T : Set Ω)), ∀ z, v.1 (γ z) = γ (u.1 z) := fun u => by
    let r : Ω ≃+* Ω := (γ.symm.trans u.1.toRingEquiv).trans γ
    have e : ∀ z, r (γ z) = γ (u.1 z) := fun z => congrArg (fun x => γ (u.1 x)) (γ.symm_apply_apply z)
    have c : ∀ c, r (algebraMap (PadicAlgCl p) Ω c) = algebraMap (PadicAlgCl p) Ω c := fun c =>
      (congrArg γ ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ ((((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algebraMap (A := Ω)).algHom g.symm.toAlgHom).tower_top _))).trans (γ.apply_symm_apply _)
    have l : adjoin (PadicAlgCl p) (T : Set Ω) ≤ (RingHom.eqLocusField r.toRingHom (.id Ω)).toIntermediateField c := adjoin_le_iff.2 fun z m => by
      have := e z
      rwa [show u.1 z = z from u.1.commutes ⟨z, subset_adjoin _ _ m⟩, a z m] at this
    exact ⟨⟨.ofRingEquiv (f := r) fun z => l z.2, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩, e⟩
  choose f hf using k
  exact ⟨.mk' f fun u v => Subtype.ext (AlgEquiv.ext <| γ.surjective.forall.2 fun z => by
    simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, hf]), hf⟩
theorem layerAuxiliaryLemma_of_layerIndependenceLemma : LayerIndependenceLemma → ActionAuxStatement → ProperLayersNotHyperelliptic → LayerAuxiliaryLemma := by
  classical
  intro ui nt nh p _ Ω _ _ _ Y M h G O i5 S
  obtain ⟨L, j, h', G', je, hj, jr, hL⟩ := exists_curve_group_of_openSubgroup G O
  obtain ⟨T, rfl⟩ := G.1.1
  obtain ⟨s1, s2⟩ := SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O.toSubgroup
  obtain ⟨n, x, sy⟩ := s1 O.isOpen
  have n6 : 6 ≤ n := by
    have := Y.sf.1
    rw [(s2 n x sy).1]
    exact Nat.succ_le_succ (i5.trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨-, z, -, sf⟩ := sy
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have pr : ∀ U : OpenSubgroup O.toSubgroup, ∃ e, U.toSubgroup.index = p ^ e := fun U => by
    obtain ⟨e, he⟩ := Y.pro ⟨U.toSubgroup.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ U.isOpen⟩
    exact exists_eq_pow_of_dvd_prime_pow Fact.out (Dvd.intro _ ((Subgroup.index_map_subtype _).symm.trans he))
  let Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := O.toSubgroup, g := n, a := _, b := _, odd := Y.odd, sf := sf, pro := pr }
  clear s1 s2
  have n2 := nh p Ω Y _ h G O L (by rintro rfl; simp at i5) hL
  have c1 : Continuous (Subgroup.topEquiv (G := O.toSubgroup)) := continuous_subtype_val
  have c2 : Continuous (Subgroup.topEquiv (G := O.toSubgroup)).symm := continuous_id.subtype_mk _
  have H : ∀ k ∈ HomologyTrivialStabilizer₂ p (LocalGroupMaps h' (S ∪ T)) ⊤, Subgroup.topEquiv ∘ k ∘ Subgroup.topEquiv.symm ∈ HomologyTrivialStabilizer₂ p (LocalGroupMaps h S) O.toSubgroup := by
    rintro k ⟨⟨c, ⟨γ, q, a, b, X⟩, e⟩, w⟩
    obtain ⟨f, hf⟩ := exists_action_of_fixing_padic_and_generators T γ (fun z m => a z (Finset.mem_union_right _ m)) b
    have k1 : ∀ t, (c (h' t)).1 = q * h (f (j t)) * q⁻¹ := fun t => by
      obtain ⟨v, v1, v2⟩ := X t
      rw [show f (j t) = j v from Subtype.ext (AlgEquiv.ext <| γ.surjective.forall.2 fun z => by rw [hf, je, je, v1]), ← hj, v2]
      rfl
    have k2 : h.ker ≤ (h.comp f).ker := fun u (m : h u = 1) => by
      obtain ⟨t, rfl⟩ := jr u (m ▸ one_mem _)
      have := k1 t
      rw [show h' t = h' 1 from Subtype.ext (by rw [hj, m, map_one]; rfl), k1] at this
      simpa using this.symm
    let φ := h.liftOfSurjective G.2.2.1 ⟨_, k2⟩
    have hφ : ∀ u, φ (h u) = h (f u) := h.liftOfRightInverse_comp_apply _ _ _
    refine ⟨⟨fun y => q * φ y * q⁻¹, ⟨γ, q, fun z m => a z (Finset.mem_union_left _ m), b, fun u => ⟨f u, hf u, by simp only [hφ]; rfl⟩⟩, G'.2.2.1.forall.2 fun t => ?_⟩,
      fun l lc y => w (l.comp (⊤ : Subgroup _).subtype) (lc.comp continuous_subtype_val) ⟨y, trivial⟩⟩
    simp only [hj, hφ, ← k1]
    exact congrArg Subtype.val (e ⟨h' t, trivial⟩)
  exact ⟨Ir_of_Ir_transport _ c1 c2 H (ui p Ω Y' L h' G' n6 n2 _), Nt_of_Nt_transport _ c1 c2 H (nt p Ω Y' L h' G' n6 n2 _)⟩
end ProPGrothendieck.CurveTowers
