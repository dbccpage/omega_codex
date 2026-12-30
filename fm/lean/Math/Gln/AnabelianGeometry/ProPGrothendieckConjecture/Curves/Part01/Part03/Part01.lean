import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.SurfaceActionLimitTower.M
section
variable {p : ℕ} [Fact p.Prime] {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group E] {M : IntermediateField (PadicAlgCl p) Ω}
theorem d3_law [CharZero κ] [IsAlgClosed κ] [Algebra.IsAlgebraic K κ] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (Y : ClosedProPSurfaceGroup p) {ι : κ →+* PadicAlgCl p} {h : Ge M →* Y.Q} {j : Y.Q →* E}
    {π : E →* (κ ≃ₐ[K] κ)} {c : E →* MulAut Y.Q} (G : HyperbolicCurves.IsProPCurveGroup p ∅ h) (lf : GeometricExtensionCompatibility ι h j π) (hj : Continuous j) (hi : Function.Injective j) (hπ : Continuous π) (hk : π.ker = j.range)
    (hc : ∀ e q, j (c e q) = e * j q * e⁻¹) : ∃ T : BranchedGaloisCover κ Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (c e) B := by
  classical
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  let F := fixedField π.range
  have : Algebra.IsAlgebraic F κ := Algebra.IsAlgebraic.tower_top (K := K) _
  have mA : ∀ z : κ, z ∈ CoordinateIntegralClosure F (Fin.elim0 : Fin 0 → κ) := fun z => (Algebra.IsIntegral.isIntegral (R := F) z).tower_top
  let W : Ba Y E j c :=
    { K := F, k := κ, N := κ, d := 0, t := Fin.elim0, S := ∅, x := Subalgebra.val _
      Φ := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun z => z.2 ⟨_, e, rfl⟩) fun a b => AlgEquiv.ext fun z => DFunLike.congr_fun (map_mul π a b) z
      tb := (algebraicIndependent_empty_type (K := F)).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => (mA z).isAlgebraic⟩
      fix := fun z => by
        rw [Set.range_eq_empty, Finset.coe_empty, Set.empty_union, adjoin_empty, IntermediateField.mem_bot]
        exact ⟨fun o => ⟨⟨z, fun ⟨_, e, a⟩ => a ▸ o e⟩, rfl⟩, fun ⟨w, a⟩ e => a ▸ w.2 ⟨_, e, rfl⟩⟩
      opn := fun z => (stabilizer_isOpen_of_isIntegral (K := K) z).preimage hπ
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => DFunLike.congr_fun (show π (j q) = 1 from hk.ge ⟨q, rfl⟩) z
      un := fun n hn e H => by
        obtain ⟨q, rfl⟩ := hk.le (show e ∈ π.ker from AlgEquiv.ext fun y => by_contra fun ne => hn ((Ideal.eq_top_iff_one _).2 (by
          have := n.mul_mem_left ⟨(π e y - y)⁻¹, mA _⟩ (H ⟨y, mA y⟩ ⟨_, mA _⟩ rfl)
          convert this using 1
          exact Subtype.ext (inv_mul_cancel₀ (sub_ne_zero.2 ne)).symm)))
        exact ⟨q, MulEquiv.ext fun u => hi (by rw [hc]; simp)⟩ }
  obtain ⟨T, B, C, hT, hB, hF⟩ := constants_near_one_act_on_tower Y G lf hi c hc
  obtain ⟨C', hC'⟩ := fieldOfDefinition_holds p Y _ T hT ⟨RingHom.id _⟩ B
  let _ := ι.toAlgebra
  obtain ⟨w, hw⟩ := exists_isTranscendenceBasis κ (PadicAlgCl p)
  obtain ⟨n, L, u, _, hu, hC, hL⟩ := exists_subfield_extend_ringAut_fix_basis hw (C ∪ C')
  obtain ⟨U, B', D, u1, -, u2⟩ := D2_of_LX_GP oneFibre_LX_holds oneFibre_GP_holds p Y E j c W hj hi hc κ L (RingHom.id κ) n u hu (by
    obtain ⟨T₁, J, hE, hT₁, hJ, hr⟩ := hC' L (algebraMap L _) fun a ha => ⟨⟨a, hC a (Finset.mem_union_right _ ha)⟩, rfl⟩
    obtain ⟨A, hA, hA'⟩ := exists_finset_adjoin_eq_fixedField _ T₁ T J hE B hB hJ
    refine ⟨T₁, A, C.preimage Subtype.val Subtype.val_injective.injOn ∪ Finset.univ.image u, hT₁, hA', fun s₁ e _ h1 h2 => ?_⟩
    obtain ⟨s, e1, -⟩ := hL s₁ fun l => h1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
    obtain ⟨τ, hτ⟩ := hF s e (fun z hz => (e1 ⟨z, hC z (Finset.mem_union_left _ hz)⟩).trans (congrArg Subtype.val (h1 _ (Finset.mem_union_left _ (Finset.mem_preimage.2 hz)))))
      fun z => (e1 (algebraMap κ L z)).trans (congrArg Subtype.val (h2 z))
    obtain ⟨τ₀, h5, h6⟩ := hr s₁ s τ (c e) (fun a => (e1 a).symm) ⟨hτ.1, hτ.2.1, by simp⟩
    exact ⟨τ₀, h5.1, h5.2.1, fun z hz => J.injective ((h6 z).trans (hτ.2.2 _ (hA z hz)))⟩)
  refine ⟨U, u1, fun X => ?_⟩
  have h1 : ∀ᶠ e in 𝓝 (1 : E), ∀ x ∈ D, π e x = x := (eventually_all_finset D).2 fun x _ =>
    ((stabilizer_isOpen_of_isIntegral (K := K) x).preimage hπ).mem_nhds (by simp)
  obtain ⟨t, t1, t2, t3⟩ := mem_nhds_iff.1 (h1.and ((eventually_all_finset X).2 fun z _ => eventually_nhds_one_lift_fixes (sg_tp_generators Y) ⟨ι⟩ U u1 j π c hj hi hπ hc z))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one t2 t3
  refine ⟨V.toOpenSubgroup, fun e m => ?_⟩
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial (t1 (hV m)).1 fun _ => rfl
  exact ⟨τ, v1, v2, fun z o => (t1 (hV m)).2 z o τ ⟨v1, v2, by simp⟩⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] {C : Set (ValuationSubring M)} {h : Ge M →* Q} {𝓘 : Set (Set Q)}
theorem d3_lev [T2Space Q] (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (l : TowerLevels₃.ProPLevel p (⋃₀ 𝓘)) : ∃ (L : IntermediateField (PadicAlgCl p) Ω) (ρ : Ge L →* Ge M) (k : Ge L →* l.Y.Q), HyperbolicCurves.IsProPCurveGroup p ∅ k ∧
    (∀ t x, (ρ t).1 x = t.1 x) ∧ (∀ s, s ∈ ρ.range ↔ h s ∈ l.O.toSubgroup) ∧ ∀ t m, k t = l.q ⟨h (ρ t), m⟩ := by
  obtain ⟨v, c, su, ke, -, rfl⟩ := mc
  have hp : p ∈ ({p} : Set ℕ) := rfl
  have := v.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have o : IsOpen (l.O.toSubgroup.comap h : Set (Ge M)) := l.O.isOpen.preimage c
  let W : ClosedSubgroup (Ω ≃ₐ[M] Ω) := ⟨(l.O.toSubgroup.comap h).comap ((MonoidHom.id _).codRestrict _ AbsoluteGenusZero.algEquiv_mem_geometricGroup),
    (Subgroup.isClosed_of_isOpen _ o).preimage (continuous_id.subtype_mk AbsoluteGenusZero.algEquiv_mem_geometricGroup)⟩
  obtain ⟨M₁, hL⟩ : ∃ L, L = (fixedField W.1).restrictScalars (PadicAlgCl p) := ⟨_, rfl⟩
  have e : ∀ u : Ge M, h u ∈ l.O.toSubgroup ↔ ∀ z ∈ M₁, u.1 z = z := fun u => hL ▸
    (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) u.1).symm.trans (mem_fixingSubgroup_iff _ _)
  have le : M ≤ M₁ := fun x m => hL ▸ (fixedField W.1).algebraMap_mem ⟨x, m⟩
  have v₁ := AbsoluteGenusZero.cv_of_isOpen_fixing v le (by convert o using 1; exact Set.ext fun u => (e u).symm)
  have := v₁.2.2.2.1
  have := compactSpace_Ge M₁
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := ∅) (M := M₁) (fun x => Iff.rfl) (inclusion le).toRingHom fun _ => rfl
  replace r3 : ρ ⁻¹' klJ M ∅ = klJ M₁ ∅ := r3
  have g : ∀ s : Ge M, s ∈ ρ.range ↔ h s ∈ l.O.toSubgroup := fun s => ⟨fun ⟨t, a⟩ => a ▸ (e _).2 fun z m => (r0 t z).trans (t.1.commutes ⟨z, m⟩), fun a => r4 s ((e s).1 a)⟩
  let φ : Ge M₁ →* l.O.toSubgroup := (h.comp ρ).codRestrict _ fun t => (g _).1 ⟨t, rfl⟩
  have c1 : Continuous φ := (c.comp r1).subtype_mk _
  have s1 : Function.Surjective φ := fun ⟨x, a⟩ => by
    obtain ⟨s, rfl⟩ := su x
    obtain ⟨t, rfl⟩ := (g s).2 a
    exact ⟨t, rfl⟩
  rw [klE] at ke
  refine ⟨M₁, ρ, l.q.comp φ, ⟨v₁, l.con.comp c1, l.sur.comp s1, ?_⟩, r0, g, fun _ _ => rfl⟩
  · rw [klP, ← MonoidHom.comap_ker, l.ker]
    refine le_antisymm (fun t => TowerLevels₃.mem_primeSetResidualKernel_of_map_mem φ c1 s1 (fun t a => ?_) ?_) fun t => klA φ c1 fun t a => ?_
    · exact klB ρ r1 r2 ((Set.ext g : _ = h ⁻¹' l.O.toSubgroup) ▸ l.O.isOpen.preimage c) (fun s b => (g s).2 ((show h s = 1 from ke.ge b) ▸ one_mem _))
        (fun _ u g => klS g.1 rfl u) (fun s ⟨V, a, _, b⟩ => r3.le ⟨V, a, id, b⟩) (Set.singleton_subset_iff.2 hp) (ke.le (congrArg Subtype.val a :))
    · rintro ⟨_, a⟩ ⟨_, ⟨V, b, rfl⟩, s, d, rfl⟩
      obtain ⟨t, rfl⟩ := (g s).2 a
      exact ⟨t, r3.le ⟨V, b, id, d⟩, rfl⟩
    · obtain ⟨V, b, -, d⟩ := r3.ge a
      exact ⟨_, ⟨V, b, rfl⟩, ρ t, d, rfl⟩
omit [IsAlgClosed Ω] in
theorem exists_finset_fixing_trivial_mod_openSubgroup [Algebra.IsAlgebraic M Ω] (c : Continuous h) (N : OpenSubgroup Q) : ∃ Z : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ Z, γ z = z) → ∀ u v : Ge M, (∀ z, v.1 (γ z) = γ (u.1 z)) → (h u)⁻¹ * h v ∈ N := by
  classical
  obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | h ⟨γ, AbsoluteGenusZero.algEquiv_mem_geometricGroup γ⟩ ∈ N}).1 ((N.isOpen.preimage (c.comp (continuous_id.subtype_mk _))).mem_nhds (show h 1 ∈ N by simp))
  refine ⟨T.biUnion fun z => ((minpoly M z).rootSet_finite Ω).toFinset, fun s m u v b => ?_⟩
  have d : ∀ z ∈ T, ∀ γ : Ω ≃ₐ[M] Ω, s (γ z) = γ z := fun z o γ => m _ (Finset.mem_biUnion.2 ⟨z, o, by
    rw [Set.Finite.mem_toFinset, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
  rw [← map_inv, ← map_mul]
  refine hT (u⁻¹ * v).1 fun z m => u.1.symm_apply_eq.2 ?_
  have := b z
  rwa [d z m, show s z = z from d z m 1] at this
end
open ProPGrothendieck.TowerLevels₃ in
theorem d3_of : ProPGrothendieck.CurveTowers.A.D3 := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp _ mc F k E _ _ _ _ _ _ _ _ _ ι j π cj ij cπ sπ kπ kp lo lf
  classical
  have : CharZero k := ι.charZero
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  have : T2Space Q := T2Space.of_injective_continuous ij cj
  have := mc.1.2.2.2.1
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (kπ ▸ inferInstance)
  have sp : IsSubPadic p F := base_field_isSubPadic ⟨mc.1.1, mc.1.2.1, mc.1.2.2.1, this, Set.finite_empty⟩ lo
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, kπ, hκ⟩
  replace kp : TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓘) := fun e y m => let ⟨z, a, b⟩ := kp e y m; ij (b.trans (hκ e y).symm) ▸ a
  obtain ⟨-, k₀, _, _, _, T₀, h0, ty, eI⟩ := exists_tower_placeStabilizers_eq (k := PadicAlgCl p) (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp (P := {p}) rfl ⟨.id _⟩
    ⟨Ω, _, _, inferInstance, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ o => o.elim⟩
  suffices L : ∀ l : ProPLevel p (⋃₀ 𝓘), TowerLevels₃.IsStableUnderAction κ l.O → ∃ T, l.ActsOnLevelTowerNearOne π κ T by
    subst eI
    obtain ⟨T, Φ, a, b, c, d⟩ := levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM p k Q hp ⟨ι⟩ F E j π κ sp ex _ k₀ T₀ h0 ty kp L
    exact b ▸ curveTower_FN curveTower_F0 p k Q hp ⟨ι⟩ F E j π κ sp ex sπ _ T Φ a c d
  intro l ko
  obtain ⟨N, n1, n2, n3⟩ := exists_characteristic_openNormal_central_le (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 l.O
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  obtain ⟨R, hR⟩ := exists_openSubgroup_inner_mod j κ kj (fun x => (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (Continuous.congr (by fun_prop) fun e => (hκ e x).symm)) N (fun e => n3 _ (continuous_action_of_isGaloisExtensionBy ex e)) l.O.toSubgroup
  have jR : ∀ q, j q ∈ R ↔ q ∈ l.O := fun q => (hR _).trans ⟨fun ⟨o, a, b⟩ => by
    have := n1 (q⁻¹ * o) fun x => show _ ∈ N.toOpenSubgroup by simpa [kj, mul_assoc] using N.isNormal'.conj_mem _ (b x) q⁻¹
    show _ ∈ l.O.toOpenSubgroup
    simpa using l.O.mul_mem a (l.O.inv_mem this), fun a => ⟨q, a, fun x => by simp [kj]⟩⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  let j' : l.O.toSubgroup →* R.toSubgroup := (j.comp l.O.toSubgroup.subtype).codRestrict _ fun u => (jR _).2 u.2
  have cj' : Continuous j' := (cj.comp continuous_subtype_val).subtype_mk _
  let Z := l.q.ker.map j'
  have : Z.Normal := ⟨by
    rintro _ ⟨u, hu, rfl⟩ e
    exact ⟨_, level_map_eq_one_of_level_eq_one l l (κ e).toMonoidHom (continuous_action_of_isGaloisExtensionBy ex e) (kp e) (ko e) u hu, Subtype.ext (hκ _ _)⟩⟩
  have : IsClosed (Z : Set R.toSubgroup) := ((isClosed_singleton.preimage l.con).isCompact.image cj').isClosed
  let m := QuotientGroup.mk' Z
  have cm' : Continuous m := continuous_quotient_mk'
  obtain ⟨j1, h1⟩ : ∃ j1 : l.Y.Q →* R.toSubgroup ⧸ Z, ∀ u, j1 (l.q u) = m (j' u) :=
    ⟨l.q.liftOfSurjective l.sur ⟨m.comp j', fun u hu => (QuotientGroup.eq_one_iff _).2 ⟨u, hu, rfl⟩⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  have pj : ∀ q, π (j q) = 1 := fun q => kπ.ge ⟨q, rfl⟩
  let π1 : R.toSubgroup ⧸ Z →* _ := QuotientGroup.lift Z (π.comp R.toSubgroup.subtype) (by rintro _ ⟨u, -, rfl⟩; exact pj _)
  have i1 : Function.Injective j1 := (injective_iff_map_eq_one _).2 fun y hy => by
    obtain ⟨u, rfl⟩ := l.sur y
    obtain ⟨v, a, b⟩ := (QuotientGroup.eq_one_iff _).1 ((h1 u).symm.trans hy)
    exact (Subtype.ext (ij (congrArg Subtype.val b)) : v = u) ▸ a
  have k1 : π1.ker = j1.range := le_antisymm (fun y hy => by
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y
      obtain ⟨q, a⟩ := kπ.le hy
      exact ⟨l.q ⟨q, (jR q).1 (a ▸ e.2)⟩, (h1 _).trans (congrArg m (Subtype.ext a))⟩) (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := l.sur y
    rw [h1]; exact pj _)
  have : j1.range.Normal := k1 ▸ inferInstance
  let φ := MonoidHom.ofInjective i1
  obtain ⟨κ1, h2⟩ : ∃ κ1 : R.toSubgroup ⧸ Z →* MulAut l.Y.Q, ∀ e q, j1 (κ1 e q) = e * j1 q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have inn : ∀ e : R.toSubgroup, l.In (κ e) (κ1 (m e)) := fun e u v hv => i1 (by
    rw [h2, h1, h1, ← map_inv, ← map_mul, ← map_mul]; exact congrArg m (Subtype.ext ((congrArg j hv).trans (hκ _ _))))
  obtain ⟨L, ρ, g, G, r0, r1, r2⟩ := d3_lev mc l
  obtain ⟨T, t1, t2⟩ := d3_law (ι := ι) (j := j1) (π := π1) l.Y G (by
      obtain ⟨S, hS⟩ := lf
      obtain ⟨A, hA⟩ := exists_finset_fixing_trivial_mod_openSubgroup mc.2.1 N.toOpenSubgroup
      refine ⟨S ∪ A, fun γ f y pa => ?_⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y
      obtain ⟨q, hq⟩ := hS γ (fun z o => f z (Finset.mem_union_left _ o)) e pa
      replace hA := hA γ fun z o => f z (Finset.mem_union_right _ o)
      obtain ⟨o, o1, o2⟩ := (hR e).1 e.2
      have mq : q ∈ l.O.toSubgroup := mem_of_conj_eq_mod_normal (N := N.toSubgroup) n1 o1 (mc.2.2.1.forall.2 fun u => by
        obtain ⟨v, v1, v2⟩ := hq u
        have a : ((h u : Q) : Q ⧸ N.toSubgroup) = h v := QuotientGroup.eq.2 (hA u v v1)
        have b := (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).2 (o2 (h u))
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one, ← ij (v2.trans (hκ _ _).symm)] at b
        rw [b]
        simp only [QuotientGroup.mk_mul, a])
      refine ⟨l.q ⟨q, mq⟩, fun u => ?_⟩
      obtain ⟨v, v1, v2⟩ := hq (ρ u)
      have mu := (r1 _).1 ⟨u, rfl⟩
      have mv : h v ∈ l.O.toSubgroup := (l.O.toSubgroup.mul_mem_cancel_left (inv_mem mu)).1 (n2 (hA _ v v1))
      obtain ⟨w, rfl⟩ := (r1 v).2 mv
      refine ⟨w, fun z => by rw [← r0, v1, r0], ?_⟩
      show j1 (_ * g w * _) = m e * j1 (g u) * (m e)⁻¹
      rw [r2 w mv, r2 u mu, ← map_inv, ← map_mul, ← map_mul, h1, h1, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg m (Subtype.ext v2))
    ((l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((cm'.comp cj').congr fun u => (h1 u).symm)) i1
    ((QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 (cπ.comp continuous_subtype_val)) k1 h2
  refine ⟨T, t1, fun B => ?_⟩
  obtain ⟨U, hU⟩ := t2 B
  refine ⟨⟨(U.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage cm')⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, a⟩ := hU _ he
  exact ⟨τ, _, a, inn e⟩
end ProPGrothendieck.CurveTowers.A
