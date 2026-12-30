import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.FrattiniQuotient

noncomputable section
namespace ProPGrothendieck.SO.A.U
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Cardinal
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem node_of_relIndex_ne_zero {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G G' : Subgroup (MulAut Y.Q)} (i : G'.relIndex G ≠ 0) {x} (h : HoldsForPowersOnAllLayers p G' x) : HoldsForPowersOnAllLayers p G x := ⟨h.1, fun O n a b => by
  obtain ⟨P, -, u, v⟩ := h.2 O n a b
  exact ⟨P ⊓ G, inf_le_right, by rw [Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_ne_zero_trans u i, fun k w => v k w.1⟩⟩
theorem l0_deg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) [Algebra.IsAlgebraic F Ω] : Algebra.trdeg k F = Algebra.trdeg k Ω := by
  rw [← trdeg_add_eq k F (A := Ω), trdeg_eq_zero (R := F) (A := Ω), add_zero]
theorem l0_hp {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {u : ℤ_[p]ˣ} (h : HasMultiplier₂ k u) (n : ℕ) : HasMultiplier₂ (k ^ n) (u ^ n) := by
  induction n with
  | zero => exact ⟨continuous_id, fun l l' _ _ => by simp⟩
  | succ n ih =>
    refine ⟨by rw [pow_succ]; exact ih.1.comp h.1, fun l l' c c' => ?_⟩
    have e := h.2 (l.comp (k ^ n).toMonoidHom) (l'.comp (k ^ n).toMonoidHom) (c.comp ih.1) (c'.comp ih.1)
    have e' := ih.2 l l' c c'
    calc om p (⇑(k ^ (n + 1)) ∘ Y.a) (⇑(k ^ (n + 1)) ∘ Y.b) l l' = om p (k ∘ Y.a) (k ∘ Y.b) (l.comp (k ^ n).toMonoidHom) (l'.comp (k ^ n).toMonoidHom) := by rw [pow_succ]; rfl
      _ = u * om p (⇑(k ^ n) ∘ Y.a) (⇑(k ^ n) ∘ Y.b) l l' := e
      _ = _ := by rw [e']; push_cast; ring
theorem exists_continuous_algEquiv_rep {F L Ω E : Type} [Field F] [Field L] [Field Ω] [Algebra F Ω] [Algebra L Ω] [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic L Ω] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* (Ω ≃ₐ[F] Ω)) (c : Continuous π) (h : ∀ e x, π e (algebraMap L Ω x) = algebraMap L Ω x) : ∃ ρ : E →* (Ω ≃ₐ[L] Ω), Continuous ρ ∧ ∀ e, (ρ e).toRingEquiv = (π e).toRingEquiv := by
  refine ⟨.mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) (h e)) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x, ?_, fun _ => rfl⟩
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  have : {t : Ω ≃ₐ[F] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
  exact Filter.mem_of_superset (c.continuousAt this) fun e h => hS _ h
section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] [Algebra.IsAlgebraic K k] (A : Set Ω)
theorem l0_int (c : k) : IsIntegral K (algebraMap k Ω c) := (Algebra.IsIntegral.isIntegral c).algebraMap
theorem mem_integralClosure_adjoin_iff₂ (x : Ω) : x ∈ integralClosure (Algebra.adjoin K A) Ω ↔ x ∈ integralClosure (Algebra.adjoin k A) Ω := by
  have up : ∀ {R S : Subring Ω}, R ≤ S → ∀ {x : Ω}, IsIntegral R x → IsIntegral S x := fun l _ h => IsIntegral.map_of_comp_eq (Subring.inclusion l) (RingHom.id Ω) rfl h
  refine ⟨up (R := (Algebra.adjoin K A).toSubring) (S := (Algebra.adjoin k A).toSubring) (Algebra.adjoin_le (S := (Algebra.adjoin k A).restrictScalars K) Algebra.subset_adjoin), fun h => ?_⟩
  have l : Algebra.adjoin k A ≤ { (integralClosure (Algebra.adjoin K A) Ω).toSubsemiring with algebraMap_mem' := fun c => (l0_int (K := K) c).tower_top } :=
    Algebra.adjoin_le fun y hy => (integralClosure (Algebra.adjoin K A) Ω).algebraMap_mem ⟨y, Algebra.subset_adjoin hy⟩
  exact isIntegral_trans (A := integralClosure (Algebra.adjoin K A) Ω) x (up (R := (Algebra.adjoin k A).toSubring) (S := (integralClosure _ Ω).toSubring) l h)
omit [Algebra.IsAlgebraic K k] in
theorem l0_cst [IsAlgClosed k] (x : Ω) (h : IsAlgebraic K x) : ∃ c, algebraMap k Ω c = x :=
  minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (h.tower_top k).isIntegral))
end
theorem exists_finite_set_determining_ringHom {K k : Type} [Field K] [CharZero K] [Field k] [CharZero k] [Algebra K k] [Algebra.IsAlgebraic K k] (pt : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) : #k ≤ 𝔠 ∧ ∃ (T : Set k) (G : Finset K), IsTranscendenceBasis ℚ ((↑) : T → k) ∧
    ∀ {Ω : Type} [Field Ω] (f g : k →+* Ω), (∀ z ∈ T, f z = g z) → (∀ z ∈ G, f (algebraMap K k z) = g (algebraMap K k z)) → ∀ z, f (algebraMap K k z) = g (algebraMap K k z) := by
  obtain ⟨c, T, i, fd⟩ := pt
  refine ⟨(Algebra.IsAlgebraic.cardinalMk_le_max K k).trans (max_le c aleph0_le_continuum), ?_⟩
  obtain ⟨G, hG⟩ := fg_of_noetherian (⊤ : IntermediateField (adjoin ℚ T) K)
  have tb : IsTranscendenceBasis ℚ ((↑) : T → K) := i.isTranscendenceBasis_iff_isAlgebraic.2 (by
    rw [Subtype.range_coe]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  refine ⟨_, G, (tb.algebraMap_comp (A := k)).to_subtype_range, fun f g a b z => ?_⟩
  let M := RingHom.eqLocusField (f.comp (algebraMap K k)) (g.comp (algebraMap K k))
  have l : adjoin ℚ T ≤ M.toIntermediateField fun q => SubfieldClass.ratCast_mem M q := adjoin_le_iff.2 fun x o => a _ ⟨⟨x, o⟩, rfl⟩
  exact (hG.ge.trans (adjoin_le_iff.2 b : _ ≤ M.toIntermediateField fun x => l x.2)) mem_top
theorem l0_of (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (th : VirtuallySolubleAction.IrreducibleLayersOfNotSoluble) (ns : VirtuallySolubleAction.SolubleNormalSubgroupFinite) (fix : NormalSubgroupNodeGivesNode) (pf : SingleIrreducibleLayer.FiniteOverTranscendentalClosure) (gs : GeometricGroupStatement (· ≠ 0)) (no : NoSolubleNormalData) (m0 : M0) : L0 := by
  rintro p _ K _ _ hp kk Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu g a b hs hpro i
  classical
  have M := m0 p K hp kk Ω Q E _ A _ j π rfl rfl hj hi hπ ho hk hu g a b hs hpro i
  refine ⟨fun c => (M.1 c).1, fun nf => M.2 ⟨nf, ?_⟩⟩
  by_contra! vs
  have pt : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K := kk.elim id (pf K).1
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := ⟨Q, g, a, b, hp, hpro, hs⟩
  have kc := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj hi hκ
  have k1 : ∀ e, Continuous (κ e) := fun e => kc.comp (Continuous.prodMk_right e)
  have c2 := MonoidHom.range_eq_map κ ▸ compactness_condition_map (Y := Y) hj hi hκ (D := ⊤) isClosed_univ fun _ => trivial
  have as : ∀ {T}, IR.ForallSurfaceGroupAutomorphisms T → T p Q MulAut.conj.range := fun h => h p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs le_rfl
    (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩)
  have nd : ∀ y, ¬ HoldsForPowersOnAllLayers p κ.range y := fun y h => by
    obtain ⟨N, hN⟩ := as fn _ c2.1 (by rintro _ ⟨e, rfl⟩; exact k1 e) y h
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E))
      (P := fun e q => (κ e q)⁻¹ * q ∈ N) fun q _ => ((kc.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one))
    obtain ⟨e, m, t⟩ := nf y h.1 U.toOpenSubgroup
    obtain ⟨q, u⟩ := hN _ ⟨e, rfl⟩ fun q => interior_subset (hU m) q trivial
    exact t q ⟨_, u, hκ e y⟩
  let Γ : Subgroup E := (Ge (adjoin K (A : Set Ω))).comap π
  have nΓ : Γ.Normal := (Ge_normal₃ (adjoin K (A : Set Ω))).comap π
  have cΓ : IsClosed (Γ : Set E) := (isClosed_Ge _).preimage hπ
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 cΓ.isCompact
  have jΓ : ∀ q, j q ∈ Γ := fun q => Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩)
  have c4 := compactness_condition_map (Y := Y) hj hi hκ cΓ jΓ
  have c3 : (In Y).relIndex (Γ.map κ) = 0 := by
    rw [← Subgroup.relIndex_comap]
    refine Subgroup.relIndex_eq_zero_of_le_left (fun e ⟨q, u⟩ => ?_) i
    rw [← mul_inv_cancel_left (j q) e]
    refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    rw [mul_assoc, eq_mul_of_mul_inv_eq (hκ e y).symm, ← u]; simp [mul_assoc]
  obtain ⟨k, _, _, _, _, _, _, -⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra K k) (_ : Algebra k Ω) (_ : IsScalarTower K k Ω) (_ : IsAlgClosed k) (_ : Algebra.IsAlgebraic K k), True :=
    ⟨algebraicClosure K Ω, _, _, _, inferInstance, IsAlgClosure.isAlgClosed K, inferInstance, trivial⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨ck, T, G, tb, hG⟩ := exists_finite_set_determining_ringHom (k := k) pt
  have le : adjoin K (A : Set Ω) ≤ (adjoin k (A : Set Ω)).restrictScalars K := adjoin_le_iff.2 (subset_adjoin k _)
  have : Algebra.IsAlgebraic (adjoin k (A : Set Ω)) Ω := (hs_alg le :)
  have ak : ∀ c, IsAlgebraic K (algebraMap k Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  obtain ⟨ϖ, w1, w2⟩ := exists_continuous_algEquiv_rep (L := adjoin k (A : Set Ω)) (π.comp Γ.subtype) (hπ.comp continuous_subtype_val) fun e x =>
    (adjoin_le_iff (T := (RingHom.eqLocusField (π e : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : k => (mem_Ge_iff_fixes_algebraic _ _).1 e.2 _ (ak c))).2 (fun z o => (π e).commutes ⟨z, subset_adjoin _ _ o⟩) x.2
  replace w2 : ∀ e x, ϖ e x = π e.1 x := fun e => DFunLike.congr_fun (w2 e)
  have dn : ∀ s : Ω ≃ₐ[adjoin k (A : Set Ω)] Ω, ∃ t ∈ Ge (adjoin K (A : Set Ω)), ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun x m => by
      obtain ⟨c, rfl⟩ := l0_cst (k := k) x m
      exact (s.restrictScalars k).commutes c, fun _ => rfl⟩
  let i' : Q →* Γ := j.codRestrict _ jΓ
  have fx : ∀ s : Ω ≃+* Ω, (∀ z ∈ A ∪ G.image (algebraMap K Ω), s z = z) → (∀ z ∈ T, s (algebraMap k Ω z) = algebraMap k Ω z) → ∃ e, SingleIrreducibleLayer.ConjugatesActionBy i' ϖ s (κ e) := fun s o m => by
    have c : ∀ z, s (algebraMap K Ω z) = algebraMap K Ω z := fun z => by
      rw [IsScalarTower.algebraMap_apply K k Ω]
      refine hG ((s : Ω →+* Ω).comp (algebraMap k Ω)) (algebraMap k Ω) m (fun z h => ?_) z
      have := o _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      rwa [IsScalarTower.algebraMap_apply K k Ω] at this
    obtain ⟨e, he⟩ := ho (.ofRingEquiv (f := s) fun x => (adjoin_le_iff (T := (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField c)).2 (fun z h => o z (Finset.mem_union_left _ h)) x.2)
    replace he : ∀ x, π e x = s x := DFunLike.congr_fun he
    refine ⟨e, k1 e, fun d => ⟨⟨e * d * e⁻¹, nΓ.conj_mem _ d.2 e⟩, fun z => by simp [w2, ← he], fun y y' h => Subtype.ext ?_⟩⟩
    replace h : j y' = d * j y * (d : E)⁻¹ := congrArg Subtype.val h
    show j (κ e y') = e * d * e⁻¹ * j (κ e y) * (e * d * e⁻¹)⁻¹
    rw [hκ, hκ, h]; group
  obtain ⟨Z, D, χ, sw, le', ix⟩ := gs p Y k T ck tb Ω Q Γ _ A _ i' ϖ rfl rfl (hj.subtype_mk _) (fun x y h => hi (congrArg Subtype.val h)) w1 (fun s => by
      obtain ⟨t, m, h⟩ := dn s
      obtain ⟨e, rfl⟩ := ho t
      exact ⟨⟨e, m⟩, AlgEquiv.ext fun x => (w2 _ x).trans (h x)⟩)
    (SetLike.ext fun e => ⟨fun h => (hk.le (show e.1 ∈ π.ker from AlgEquiv.ext fun x => (w2 e x).symm.trans (DFunLike.congr_fun (MonoidHom.mem_ker.1 h) x))).imp fun q o => Subtype.ext o, by
      rintro ⟨q, rfl⟩
      exact AlgEquiv.ext fun x => (w2 _ x).trans (DFunLike.congr_fun (MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)) x)⟩) (fun n hn s h => by
      obtain ⟨t, m, o⟩ := dn s
      obtain ⟨n', h1, h2⟩ := OpenSubgroupCriterionThirdCase.exists_isMaximal_sub_mem_of_ne_top (fun z => (mem_integralClosure_adjoin_iff₂ (K := K) (k := k) (A : Set Ω) z).symm) s n hn.ne_top h
      obtain ⟨e, rfl, h4⟩ := hu n' h1 t fun y z u => h2 y z (u.trans (o _))
      exact ⟨⟨e, m⟩, AlgEquiv.ext fun x => (w2 _ x).trans (o x), fun q => Subtype.ext (h4 q)⟩) (.refl _) (κ.comp Γ.subtype) (fun e q => Subtype.ext (hκ e q)) (fun z => by
      have : Algebra.IsAlgebraic k Ω := trdeg_eq_zero_iff.1 (l0_deg (adjoin k (A : Set Ω)) ▸ z)
      refine one_ne_zero ((Subgroup.relIndex_eq_one.2 fun e m => Subgroup.mem_sup_left (hk.le (AlgEquiv.ext fun x => ?_ : π e = 1))).symm.trans i)
      obtain ⟨c, rfl⟩ := l0_cst (K := k) (k := k) x (Algebra.IsAlgebraic.isAlgebraic x)
      exact (mem_Ge_iff_fixes_algebraic _ _).1 m _ (ak c)) ⟨_, fun s o m => (fx s o m).elim fun e h => ⟨_, h⟩⟩
  rw [show (κ.comp Γ.subtype).range = Γ.map κ by rw [MonoidHom.range_comp, Subgroup.range_subtype]] at le' ix
  obtain ⟨s1, s2, s3, s4, -, s6, -⟩ := id sw
  have cD := compactness_condition_map Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) s1 fun q => s3 ⟨q, rfl⟩
  have iD : (In Y).relIndex (D.map Z.κ) = 0 := by_contra fun z => Subgroup.relIndex_ne_zero_trans z ix c3
  have fD : ∀ c ∈ D.map Z.κ, ∀ u, HasMultiplier₂ c u → u = 1 := by
    rintro _ ⟨e, m, rfl⟩ u t
    exact Units.ext ((multiplier_unique_of_form_scaling t (s6 e).2.2).trans (congrArg _ (s4 m)))
  have fΓ : ∀ c ∈ Γ.map κ, ∀ u, HasMultiplier₂ (Y := Y) c u → IsOfFinOrder u := fun c m u t => by
    obtain ⟨n, n0, -, h⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ix m
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, fD _ h.1 _ (l0_hp t n)⟩
  have nG : ∀ y, ¬ HoldsForPowersOnAllLayers p (Γ.map κ) y := fun y h => (fix p Y _ _ c4 c2 (Subgroup.map_le_range _ _)
    (by rintro _ ⟨e, rfl⟩; exact Subgroup.le_normalizer_map κ ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) c3 fΓ y h).elim nd
  have nD : ∀ y, ¬ HoldsForPowersOnAllLayers p (D.map Z.κ) y := fun y h => nG y (node_of_relIndex_ne_zero ix h)
  have ag : ∀ {T}, VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T → T p Q Z.κ.range := fun t => as t Z.E Z.κ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding Z.con.1 Z.con.2.1 fun e q => (Z.inn e q).1) fun e => (s6 e).1
  unfold VirtuallySolubleAction.IrreducibleLayersOfNotSoluble VirtuallySolubleAction.ForAllNormalisersWithoutFiniteOrbit VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at th
  have l2 := D.map_le_range Z.κ
  refine no p Y Z D χ sw (fun O c => by_contra fun v => ?_) ⟨cD, iD, fun c m u t => by rw [fD c m u t]; exact .one, nD⟩
  refine ag ns _ l2 cD.1 (by rintro _ ⟨e, rfl⟩; exact Subgroup.le_normalizer_map Z.κ ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) (ag th O (cD.1.trans l2) c _ le_rfl
    (by rintro _ ⟨e, rfl⟩; exact (s6 e).1.1) Subgroup.le_normalizer (fun y h => nD y (node_of_relIndex_ne_zero (by rw [Subgroup.relIndex_eq_one.2 l2]; exact one_ne_zero) h)) fun ⟨P, _, d, u, w⟩ => v ⟨P.subgroupOf _, d, u, fun e m =>
      w _ ⟨_, map_derivedSeries_le_derivedSeries ((Subgroup.subtype _).subgroupComap P) d ⟨e, m, rfl⟩, rfl⟩⟩) (fun O c => ?_) iD
  obtain ⟨P, -, d, u, w⟩ := sv_range_of_vs Y (.id E) κ k1 hκ c (vs O c)
  refine ⟨P ⊓ _, inf_le_right, d, fun z => u (Subgroup.relIndex_eq_zero_of_le_right (le'.trans (Subgroup.map_le_range _ _)) (by rwa [Subgroup.inf_relIndex_right] at z)), ?_⟩
  rintro _ ⟨e, m, rfl⟩
  exact w _ ⟨_, map_derivedSeries_le_derivedSeries (Subgroup.inclusion inf_le_left) d ⟨e, m, rfl⟩, rfl⟩
end ProPGrothendieck.SO.A.U
