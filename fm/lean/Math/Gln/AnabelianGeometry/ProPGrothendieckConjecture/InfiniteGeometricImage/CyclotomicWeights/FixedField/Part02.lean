import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.FixedField.Part01

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix IntermediateField ProPGrothendieck.FinitelyGeneratedFields
section
variable {K k Ω : Type} [Field K] [CharZero K] [Field k] [CharZero k] [Field Ω] [Algebra K Ω] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
variable (k Ω) in
theorem exists_finite_fixing_set_fixes_base (pt : IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) : ∃ (U : Set k) (B : Finset Ω), IsTranscendenceBasis ℚ ((↑) : U → k) ∧
    ∀ s : Ω ≃+* Ω, (∀ z ∈ U, s (algebraMap k Ω z) = algebraMap k Ω z) → (∀ x ∈ B, s x = x) → ∀ y, s (algebraMap K Ω y) = algebraMap K Ω y := by
  classical
  obtain ⟨-, T, hi, hf⟩ := pt
  let ι := algebraMap K Ω
  have hi' : AlgebraicIndependent ℚ ((algebraMap K k).toRatAlgHom ∘ ((↑) : T → K)) := hi.map' (algebraMap K k).injective
  obtain ⟨U, u1, u2⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range ((algebraMap K k).toRatAlgHom ∘ ((↑) : T → K))) hi'.to_subtype_range
  obtain ⟨B, hB⟩ : (⊤ : IntermediateField (adjoin ℚ T) K).FG := fg_top_iff.2 inferInstance
  have g0 : ∀ M : Subfield K, (∀ x ∈ T, x ∈ M) → ∀ y ∈ adjoin ℚ T, y ∈ M := fun M a =>
    (adjoin_le_iff (T := M.toIntermediateField fun c : ℚ => SubfieldClass.ratCast_mem _ c)).2 a
  have g1 : ∀ M : Subfield K, (∀ x ∈ T, x ∈ M) → (∀ x ∈ B, x ∈ M) → ∀ y, y ∈ M := fun M a b y =>
    (adjoin_le_iff (T := M.toIntermediateField fun c : adjoin ℚ T => g0 M a c c.2)).2 b (hB.ge trivial)
  refine ⟨U, B.image ι, u2, fun s a b => g1 ((RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).comap ι) (fun x o => ?_) fun x o => b _ (Finset.mem_image_of_mem ι o)⟩
  have := a (algebraMap K k x) (u1 ⟨⟨x, o⟩, rfl⟩)
  rwa [← IsScalarTower.algebraMap_apply] at this
omit [CharZero K] in
theorem isInertiaAtClosedPoint_one (A : Finset Ω) : IsInertiaAtClosedPoint (K := K) A 1 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  refine ⟨m, hm, fun y z e => ?_⟩
  rw [show z = y from Subtype.ext e, sub_self]
  exact m.zero_mem
theorem conj_invariant_additive_eq_zero (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) {p : ℕ} [Fact p.Prime] [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K k] (hk : ∀ x : Ω, IsAlgebraic K x → ∃ c, algebraMap k Ω c = x) (pt : IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K)
    (td : Algebra.trdeg K Ω = 1) {A : Finset Ω} [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    (ϖ : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (c : Continuous ϖ) (G : Subgroup E) (cG : IsClosed (G : Set E)) (φ : E → ℤ_[p]) (cφ : ContinuousOn φ G)
    (ad : ∀ d ∈ G, ∀ d' ∈ G, φ (d * d') = φ d + φ d') (ie : ∀ d ∈ G, IsInertiaAtClosedPoint A (ϖ d) → φ d = 0) (ge : ∀ d ∈ G, ϖ d ∈ Ge _) (S₀ S₁ : Finset Ω)
    (h0 : ∀ s ∈ Ge (adjoin K (A : Set Ω)), (∀ x ∈ S₀, s x = x) → s ∈ G.map ϖ)
    (h1 : ∀ s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω, (∀ x ∈ S₁, s x = x) → ∃ e, ϖ e = s ∧ ∀ d ∈ G, e * d * e⁻¹ ∈ G ∧ φ (e * d * e⁻¹) = φ d) : ∀ d ∈ G, φ d = 0 := by
  classical
  obtain ⟨A', l0, l1⟩ : ∃ A' : Finset Ω, A ⊆ A' ∧ S₀ ⊆ A' := ⟨A ∪ S₀, Finset.subset_union_left, Finset.subset_union_right⟩
  let F := adjoin k (A' : Set Ω)
  have le : adjoin K (A : Set Ω) ≤ F.restrictScalars K := adjoin_le_iff.2 fun x o => subset_adjoin k _ (l0 o)
  have : Algebra.IsAlgebraic F Ω := isAlgebraic_of_algebraMap_comp_eq (E := adjoin K (A : Set Ω)) _ ((algebraMap _ Ω).codRestrict _ fun y => le y.2) fun _ => rfl
  have := hs_gal F
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := { toCompactSpace := inferInstanceAs (CompactSpace ℤ_[p]), toTotallyDisconnectedSpace := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p]) }
  obtain ⟨r, cr, er⟩ : ∃ r : (Ω ≃ₐ[F] Ω) →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω), Continuous r ∧ ∀ x z, r x z = x z :=
    ⟨galoisHomOfBaseChange fun a => ⟨⟨a.1, le a.2⟩, rfl⟩, continuous_monoidHom_galois_of_eventually_fixes _ fun x => eventually_nhds_one_algEquiv_apply_eq x, fun _ _ => rfl⟩
  have hr : ∀ x, r x ∈ G.map ϖ := fun x => h0 _ ((hs_mem _).2 fun z o => by
    obtain ⟨a, rfl⟩ := hk z o
    exact (er _ _).trans (x.commutes (algebraMap k F a))) fun z o => (er _ _).trans (x.commutes ⟨z, subset_adjoin k _ (l1 o)⟩)
  obtain ⟨ρ, hρ⟩ := exists_additive_descend_to_image ϖ c G cG φ cφ ad (fun d m e => ie d m (e ▸ isInertiaAtClosedPoint_one A)) r cr hr
  obtain ⟨U, B, u, fx⟩ := exists_finite_fixing_set_fixes_base k Ω pt
  have d1 : Algebra.trdeg k Ω = 1 := by rw [← td, ← trdeg_add_eq K k (A := Ω), trdeg_eq_zero (R := K), zero_add]
  obtain ⟨s, s1, s2, s3⟩ := rc k Ω _ F A' ρ ((Algebra.IsAlgebraic.cardinalMk_le_max K k).trans (max_le pt.1 Cardinal.aleph0_le_continuum)) rfl (fun m hm s h => by
    obtain ⟨d, o, e⟩ := hr s
    rw [hρ s d o e, ie d o (isInertiaAtClosedPoint_of_sub_mem l0 m hm _ fun y z a => h y z (by rw [a, e, er])), ofAdd_zero]) p U (A ∪ (S₁ ∪ B)) ((hs_tr F).trans d1) u (openSubgroup_index_eq_prime_pow_of_isCompact _ (isCompact_range ρ.continuous))
  obtain ⟨t, ht⟩ := IR.SingleIrreducibleLayer.exists_algEquiv_adjoin_of_fixes (K := K) A s (fx s s2 fun x o => s1 x (by simp [o])) fun x o => s1 x (Finset.mem_union_left _ o)
  obtain ⟨e, rfl, he⟩ := h1 t fun x o => (ht x).symm.trans (s1 x (by simp [o]))
  have z := MotivicMarkedExtensions.eq_one_of_bw (s3 1 fun g g' a => by
    obtain ⟨d, o, b⟩ := hr g
    rw [mul_one, one_mul, hρ g d o b, hρ g' _ (he d o).1 (by
      rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, b]
      exact AlgEquiv.ext fun x => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, er, er, ← ht, ← ht, a]), (he d o).2])
  intro d o
  let V : Subgroup E := (fixingSubgroup _ (A' : Set Ω)).comap ϖ
  have mv : ∀ e, e ∈ V ↔ ∀ x ∈ A', ϖ e x = x := fun e => mem_fixingSubgroup_iff _
  have := V.quotient_finite_of_isOpen (by convert (isOpen_fixing_finset A').preimage c using 1; exact Set.ext mv)
  obtain ⟨n, n0, -, hn⟩ := V.exists_pow_mem_of_index_ne_zero V.index_ne_zero_of_finite d
  obtain ⟨x, hx⟩ := IR.SingleIrreducibleLayer.exists_algEquiv_adjoin_of_fixes (K := k) A' (ϖ (d ^ n)).toRingEquiv (fun a => (hs_mem _).1 (ge _ (G.pow_mem o n)) _ (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algebraMap) ((mv _).1 hn)
  have w := (hρ x _ (G.pow_mem o n) (AlgEquiv.ext fun y => (hx y).trans (er x y).symm)).symm.trans (z _ ⟨x, rfl⟩)
  have pw : ∀ j : ℕ, φ (d ^ j) = j * φ d := fun j => by
    induction j with
    | zero => simpa using ad 1 G.one_mem 1 G.one_mem
    | succ j ih => rw [pow_succ, ad _ (G.pow_mem o j) _ o, ih]; push_cast; ring
  rw [ofAdd_eq_one, pw] at w
  exact (mul_eq_zero.1 w).resolve_left (Nat.cast_ne_zero.2 n0.ne')
end
theorem invariantFormsVanish_of (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) : InvariantFormsVanish := by
  intro p _ K Ω E _ _ _ _ _ A _ _ _ _ ϖ D _ pt td ⟨c, op, cD, nD, ge, ix⟩ n μ ⟨_, P, f, cf, sp, hf⟩ ev
  by_contra n0
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero n0⟩⟩
  have nP := P.isNormal'
  have fi : ∀ (X Y : Subgroup E), IsOpen (X : Set E) → X.relIndex Y ≠ 0 := fun X Y o => by
    have := X.quotient_finite_of_isOpen o
    have : X.FiniteIndex := ⟨X.index_ne_zero_of_finite⟩
    exact (X.subgroupOf Y).index_ne_zero_of_finite
  have cG : IsClosed (↑(D ⊓ P.toSubgroup) : Set E) := cD.inter P.toOpenSubgroup.isClosed
  obtain ⟨O, o1, o2⟩ := exists_nhds_one_subset_map_of_relIndex ϖ c (Ge _) cG (Y := D) (by rw [Subgroup.inf_relIndex_left]; exact fi _ _ P.toOpenSubgroup.isOpen) ix
  obtain ⟨S₀, h0⟩ := hs_fin o1
  have oM : IsOpen (μ.ker : Set E) := μ.ker.isOpen_of_mem_nhds (g := 1) ev
  obtain ⟨W, w1, w2⟩ := exists_nhds_one_subset_map_of_relIndex ϖ c ϖ.range (μ.ker.isClosed_of_isOpen oM) (Y := ⊤) (fi _ _ oM) (by rw [← MonoidHom.range_eq_map, Subgroup.relIndex_self]; exact one_ne_zero)
  obtain ⟨S₁, h1⟩ := hs_fin (inter_mem w1 (op.mem_nhds (one_mem _)))
  have ci : ContinuousOn (fun d => f d i) ↑(D ⊓ P.toSubgroup) := (continuous_apply i).comp_continuousOn cf
  obtain ⟨C, hC⟩ := cG.isCompact.exists_bound_of_continuousOn ci
  obtain ⟨Φ, u, u0, hΦ⟩ := exists_scaling_into_padicInt (p := p) C
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have z := conj_invariant_additive_eq_zero (k := algebraicClosure K Ω) rc (fun x o => ⟨⟨x, mem_algebraicClosure_iff.2 o⟩, rfl⟩) pt td ϖ c _ cG (fun d => Φ (f d i))
    (IsInducing.subtypeVal.continuousOn_iff.2 ((continuousOn_const.mul ci).congr fun d m => hΦ _ (hC d m)))
    (fun d m d' m' => PadicInt.ext (by rw [PadicInt.coe_add, hΦ _ (hC _ (mul_mem m m')), hΦ _ (hC d m), hΦ _ (hC d' m'), (hf d m).1 d' m', Pi.add_apply, mul_add]))
    (fun d m a => PadicInt.ext (by rw [hΦ _ (hC d m), (hf d m).2.2 a]; simp)) (fun d m => ge ⟨d, m.1, rfl⟩) S₀ S₁ (fun s a b => o2 s (h0 s b) a) fun s a => by
      obtain ⟨e, m, b⟩ := w2 s (h1 s a).1 (h1 s a).2
      exact ⟨e, b, fun d o => ⟨⟨nD.conj_mem d o.1 e, nP.conj_mem d o.2 e⟩, by rw [(hf d o).2.1, show μ e = 1 from m, one_mulVec]⟩⟩
  have : Submodule.span ℚ_[p] (f '' ↑(D ⊓ P.toSubgroup)) ≤ LinearMap.ker (LinearMap.proj i) := Submodule.span_le.2 (by
    rintro _ ⟨d, m, rfl⟩
    have := hΦ _ (hC d m)
    rw [z d m] at this
    exact (mul_eq_zero.1 this.symm).resolve_left u0)
  exact one_ne_zero (this (sp.ge (Submodule.mem_top (x := fun _ => 1))) : (1 : ℚ_[p]) = 0)
end ProPGrothendieck.SO.S
