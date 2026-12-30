import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LargestFreeTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.KummerCharacters.Conjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.FreeActionUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
section
variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
theorem ringHom_map_cuspCoordinate (φ : K →+* F) (u x : K) (i) : φ (cu u x i) = cu (φ u) (φ x) i := by
  fin_cases i <;> simp [cu]
theorem comap_valuation_lt_one_iff₁₈ (φ : K →+* F) (V : ValuationSubring F) (z : K) : (V.comap φ).valuation z < 1 ↔ V.valuation (φ z) < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
theorem map_mem_subfield_of_mem_adjoin (φ : K →+* F) (E : Subfield F) (h : ∀ c, φ (algebraMap k K c) ∈ E) {u : K} (hu : φ u ∈ E) {z} (m : z ∈ k⟮u⟯) : φ z ∈ E :=
  (adjoin_simple_le_iff.2 hu : k⟮u⟯ ≤ (E.comap φ).toIntermediateField h) m
theorem cuspCoordinate_mem_adjoin (u : K) (x : k) (i) : cu u (algebraMap k K x) i ∈ k⟮u⟯ := by
  have := mem_adjoin_simple_self k u
  fin_cases i
  exacts [this, sub_mem this (one_mem _), inv_mem this, sub_mem this (_root_.algebraMap_mem _ x)]
theorem mem_adjoin_cuspCoordinate (u : K) (x : k) (i) : u ∈ k⟮cu u (algebraMap k K x) i⟯ := by
  have := mem_adjoin_simple_self k (cu u (algebraMap k K x) i)
  fin_cases i
  · exact this
  · simpa [cu] using add_mem this (one_mem _)
  · simpa [cu] using inv_mem this
  · simpa [cu] using add_mem this (_root_.algebraMap_mem _ x)
theorem cuspCoordinate_ne_zero_of_transcendental {u : K} (t : Transcendental k u) (x : k) (i) : cu u (algebraMap k K x) i ≠ 0 := fun e => by
  have := mem_adjoin_cuspCoordinate u x i
  rw [e, adjoin_zero] at this
  obtain ⟨c, rfl⟩ := mem_bot.1 this
  exact t (isAlgebraic_algebraMap c)
theorem mem_iff_mem_of_same_cusp {u : K} (t : Transcendental k u) {x : k} {i} {V W : ValuationSubring K} (v : ∀ c, algebraMap k K c ∈ V) (w : ∀ c, algebraMap k K c ∈ W)
    (a : V.valuation (cu u (algebraMap k K x) i) < 1) (b : W.valuation (cu u (algebraMap k K x) i) < 1) {z} (m : z ∈ k⟮u⟯) : z ∈ V ↔ z ∈ W :=
  AbsoluteGenusZero.mem_valuationSubring_iff_of_same_value (c := 0) v w (by simpa using a) (by simpa using b) (by simpa using cuspCoordinate_ne_zero_of_transcendental t x i) (adjoin_simple_le_iff.2 (mem_adjoin_cuspCoordinate u x i) m)
theorem adjoin_map_eq_adjoin_image {k' : Type} [Field k'] [Algebra k' F] {ι : k →+* k'} {J : K →+* F} (hJ : ∀ c, J (algebraMap k K c) = algebraMap k' F (ι c)) (u : K) :
    k'⟮J u⟯ = adjoin k' (J '' k⟮u⟯) := by
  refine le_antisymm (adjoin_simple_le_iff.2 (subset_adjoin _ _ ⟨u, mem_adjoin_simple_self k u, rfl⟩)) (adjoin_le_iff.2 ?_)
  rintro _ ⟨z, m, rfl⟩
  exact map_mem_subfield_of_mem_adjoin J k'⟮J u⟯.toSubfield (fun c => by rw [hJ]; exact k'⟮J u⟯.algebraMap_mem _) (mem_adjoin_simple_self k' _) m
theorem exists_semilinear_embedding_of_transcendental {k' : Type} [Field k'] [Algebra k' F] [IsAlgClosed F] (ι : k →+* k') {u : K} {v : F} (t : Transcendental k u) (t' : Transcendental k' v)
    [Algebra.IsAlgebraic k⟮u⟯ K] : ∃ J : K →+* F, (∀ c, J (algebraMap k K c) = algebraMap k' F (ι c)) ∧ J u = v := by
  let _ : Algebra k F := ((algebraMap k' F).comp ι).toAlgebra
  have s : Transcendental k v := fun h => t' (h.ringHom_of_comp_eq ι (RingHom.id F) ι.injective rfl)
  let j : k⟮u⟯ →ₐ[k] F := k⟮v⟯.val.comp ((RatFunc.algEquivOfTranscendental u t).symm.trans (RatFunc.algEquivOfTranscendental v s)).toAlgHom
  let _ : Algebra k⟮u⟯ F := j.toRingHom.toAlgebra
  let J : K →ₐ[k⟮u⟯] F := IsAlgClosed.lift
  refine ⟨J.toRingHom, fun c => (J.commutes (algebraMap k _ c)).trans (j.commutes c), (J.commutes (AdjoinSimple.gen k u)).trans ?_⟩
  show j _ = v
  simp [j]
theorem comap_mem_cusp_set_iff (u : K) (x : k) (V : ValuationSubring K) : V.comap (algebraMap k⟮u⟯ K) ∈ {W : ValuationSubring k⟮u⟯ | ∃ i, ∃ z : k⟮u⟯, z.1 = cu u (algebraMap k K x) i ∧ W.valuation z < 1} ↔
    ∃ i, V.valuation (cu u (algebraMap k K x) i) < 1 :=
  exists_congr fun i => ⟨fun ⟨z, a, b⟩ => a ▸ (comap_valuation_lt_one_iff₁₈ _ V z).1 b, fun a => ⟨⟨_, cuspCoordinate_mem_adjoin u x i⟩, rfl, (comap_valuation_lt_one_iff₁₈ _ V _).2 a⟩⟩
theorem exists_valuation_cu_lt_one_of_div (V : ValuationSubring K) {u y : K} (o : V.valuation y = 1) {i} (a : V.valuation (cu (y / u) y i) < 1) : ∃ j, V.valuation (cu u y j) < 1 := by
  have y0 : y ≠ 0 := fun e => by simp [e] at o
  by_cases u0 : u = 0
  · exact ⟨0, by simp [cu, u0]⟩
  obtain l | l := lt_or_ge 1 (V.valuation u)
  · exact ⟨2, by simpa [cu] using inv_lt_one_of_one_lt₀ l⟩
  obtain l | l := l.lt_or_eq
  · exact ⟨0, l⟩
  fin_cases i
  · simp [cu, o, l] at a
  · refine ⟨3, ?_⟩
    have : u - y = -u * (y / u - 1) := by field_simp; ring
    simpa [cu, this, l] using a
  · simp [cu, o, l] at a
  · refine ⟨1, ?_⟩
    have : u - 1 = -(u / y) * (y / u - y) := by field_simp; ring
    simpa [cu, this, l, o] using a
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem freeSys_three_cusps (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) : SecondMomentDistributions.FreeSys p (⊤ : Subgroup Q) 3 fun i => ⟨S.c i.castSucc (ofAdd 1), trivial⟩ := fun G _ _ o v => by
  obtain ⟨t, ⟨t1, -, -, t2⟩, t3⟩ := S.univ G o nofun nofun ![v 0, v 1, v 2, (v 0 * v 1 * v 2)⁻¹] (by simp [CuspidalExtension.rel, List.ofFn_succ, mul_assoc])
  refine ⟨t.comp (Subgroup.subtype _), ⟨t1.comp_continuous continuous_subtype_val, fun i => (t2 _).trans (by fin_cases i <;> rfl)⟩, fun s ⟨s1, s2⟩ => ?_⟩
  let s' := s.comp ((MonoidHom.id Q).codRestrict ⊤ Subgroup.mem_top)
  have a : ∀ i : Fin 3, s' (S.c i.castSucc (ofAdd 1)) = v i := s2
  have b := congrArg s' S.one
  simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, map_mul, map_one, one_mul, mul_one] at b
  rw [← t3 s' ⟨s1.comp_continuous (continuous_id.subtype_mk _), nofun, nofun, fun i => ?_⟩]
  · rfl
  fin_cases i
  exacts [a 0, a 1, a 2, eq_inv_of_mul_eq_one_right (by rw [← a 0, ← a 1, ← a 2, mul_assoc, mul_assoc]; exact b)]
theorem mem_procyclic_iff_exists [IsTopologicalGroup Q] [T2Space Q] (c : Multiplicative ℤ_[p] →ₜ* Q) (d : Q) : d ∈ ProcyclicUniformWeights.Cyc (c (ofAdd 1)) ↔ ∃ a, c a = d := by
  refine ⟨fun m => Subgroup.topologicalClosure_minimal _ (t := c.toMonoidHom.range) (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range c.continuous).isClosed m, ?_⟩
  rintro ⟨a, rfl⟩
  refine PadicInt.denseRange_natCast.induction_on (p := fun t => c (ofAdd t) ∈ ProcyclicUniformWeights.Cyc (c (ofAdd 1))) (toAdd a)
    ((Subgroup.isClosed_topologicalClosure _).preimage (c.continuous.comp continuous_ofAdd)) fun n => Subgroup.le_topologicalClosure _ ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow]
  exact pow_mem (Subgroup.mem_zpowers _) n
variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F] [IsAlgClosed F] {v : F}
omit [CharZero K] [IsAlgClosed F] in
theorem pl_of_constants_mem_of_ne_top {V : ValuationSubring F} (a : ∀ c, algebraMap K F c ∈ V) (b : V ≠ ⊤) : IsPlaceTrivialOnConstants K V := ⟨b, fun _ o => let ⟨c, e⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o; e ▸ a c⟩
omit [CharZero K] [IsAlgClosed F] [IsAlgClosed K] in
theorem transcendental_of_curve (c : Cv K⟮v⟯ ∅) : Transcendental K v := fun o => by
  have := isAlgebraic_adjoin_simple o.isIntegral
  exact zero_ne_one (trdeg_eq_zero.symm.trans c.2.1)
theorem ker_eq_maxProP_unramified_off_cusps [MeasureValuedCocycles.Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) (hι : Nonempty (K →+* PadicAlgCl p)) (c : Cv K⟮v⟯ ∅) (x : K) {h : Ge K⟮v⟯ →* Q} (hc : Continuous h) (hs : Function.Surjective h)
    (hi : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge K⟮v⟯, (∀ z ∈ V, V.valuation (s.1 z - z) < 1) → h s ≠ 1 → ∃ i, V.valuation (cu v (algebraMap K F x) i) < 1) :
    h.ker = MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : K⟮v⟯, z.1 = cu v (algebraMap K F x) i ∧ W.valuation z < 1} p := by
  classical
  have ha := c.2.2.2.1
  have n := transcendental_of_curve c
  have le : MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : K⟮v⟯, z.1 = cu v (algebraMap K F x) i ∧ W.valuation z < 1} p ≤ h.ker := fun s m => by
    by_contra hn
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {h s}ᶜ) isOpen_compl_singleton fun e => hn e.symm
    refine hN (a := h s) (Subgroup.mem_sInf.1 m (N.toSubgroup.comap h) ⟨N.isNormal'.comap h, N.isOpen'.preimage hc, ?_, fun V a b t d => ?_⟩) rfl
    · rw [Subgroup.index_comap_of_surjective _ hs]
      exact S.pro N.toOpenSubgroup
    · show h t ∈ N.toSubgroup
      rw [show h t = 1 from by_contra fun e => b ((comap_mem_cusp_set_iff v x V).2 (hi V a t d e))]
      exact one_mem _
  let g := AdjoinSimple.gen K v
  have n' : Transcendental K g := fun a => n (isAlgebraic_iff.1 a)
  have tp : K⟮g⟯ = ⊤ := lift_injective _ (by simp [g])
  have sb : ∀ i, {P : Place K K⟮v⟯ | P.1.valuation (cu g (algebraMap K _ x) i) < 1}.Subsingleton := fun i P a P' b =>
    Subtype.ext (ValuationSubring.ext _ _ fun z => mem_iff_mem_of_same_cusp n' P.2.1 P'.2.1 a b (tp.ge trivial))
  let B := Finset.univ.biUnion fun i => (sb i).finite.toFinset
  have s1 : B.card ≤ 4 := Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    Finset.card_le_one.2 fun a b d e => sb i (by simpa using b) (by simpa using e)).trans (by simp))
  have g0 : IsFunctionFieldOfGenus K K⟮v⟯ 0 := ((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _)
    (RatFunc.algEquivOfTranscendental v n).toRingEquiv (AlgEquiv.commutes _) 0).2 rfl
  let ψ : (F ≃ₐ[K⟮v⟯] F) →* Ge K⟮v⟯ := (MonoidHom.id _).codRestrict _ (AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _)
  have c1 : Continuous ψ := continuous_id.subtype_mk _
  have c2 : Function.Surjective ψ := fun s => ⟨s.1, rfl⟩
  have ou : ∀ γ, CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p B γ → ψ γ ∈ MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : K⟮v⟯, z.1 = cu v (algebraMap K F x) i ∧ W.valuation z < 1} p := fun γ o =>
    Subgroup.mem_sInf.2 fun U ⟨u1, u2, u3, u4⟩ => o (U.comap ψ) (u1.comap _) (u2.preimage c1) (by rwa [Subgroup.index_comap_of_surjective _ c2])
      fun X O δ hX ⟨o1, o2⟩ => by
        have k : ∀ a, algebraMap K F a ∈ O := fun a => o1.ge (X.2.1 a)
        have t : O ≠ ⊤ := fun e' => X.2.2 (by rw [← o1, e']; rfl)
        refine u4 O (pl_of_constants_mem_of_ne_top k t) (fun m => hX ?_) (ψ δ) ((mem_iff_map_mem_iff_valuation_sub_lt_one (k := K) O δ.toRingEquiv (fun a => δ.commutes (algebraMap K _ a)) (rational_residue_of_isAlgebraic _ F v ha ⟨O, k, t⟩)).1 o2)
        obtain ⟨i, m⟩ := (comap_mem_cusp_set_iff v x O).1 m
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 ?_⟩
        show X.1.valuation _ < 1
        rw [← o1, comap_valuation_lt_one_iff₁₈, ringHom_map_cuspCoordinate]
        exact m
  exact le_antisymm (fun (s : Ge K⟮v⟯) m => ou s.1 ((FreeGroupTowers.two_mul_genus_add_le_rank_iff_ker_le ha hι g0 (freeSys_three_cusps S) B (h.comp ψ) (hc.comp c1) (hs.comp c2) fun γ o => le (ou γ o)).1 (by omega) s.1 m)) le
theorem permuting_cusps_preserves_proP_quotient (c : Cv K⟮v⟯ ∅) {x : K} (x0 : x ≠ 0) (a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms K F) (ax : a.1.2 x = x) (av : a.1.1 v = v ∨ a.1.1 v = algebraMap K F x / v) :
    ∃ r : Ge K⟮v⟯ → Ge K⟮v⟯, r.Surjective ∧ (∀ s z, a.1.1 ((r s).1 z) = s.1 (a.1.1 z)) ∧
      ∀ s ∈ MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : K⟮v⟯, z.1 = cu v (algebraMap K F x) i ∧ W.valuation z < 1} p, r s ∈ MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : K⟮v⟯, z.1 = cu v (algebraMap K F x) i ∧ W.valuation z < 1} p := by
  have hJ : ∀ c, a.1.1.toRingHom (algebraMap K F c) = algebraMap K F (a.1.2.toRingHom c) := a.2
  have m := mem_adjoin_simple_self K (algebraMap K F x / v)
  obtain ⟨r, r1, r2, r3⟩ := AbsoluteGenusZero.exists_continuous_surjective_restriction₂ hJ c c (Eq.trans (by
    obtain e | e := av
    · exact congrArg (K⟮·⟯) e.symm
    · refine Eq.trans (le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 (div_mem (_root_.algebraMap_mem _ x) (mem_adjoin_simple_self K v)))) (congrArg (K⟮·⟯) e.symm)
      simpa [x0] using div_mem (_root_.algebraMap_mem _ x) m) (adjoin_map_eq_adjoin_image hJ v))
  refine ⟨r, r2, r3, fun s o => ?_⟩
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out] at o ⊢
  refine HyperbolicCurves.restrict_mem_unramifiedKernel_of_comap hJ _ r1 r2 r3 (fun V b ⟨_, d⟩ => (comap_mem_cusp_set_iff v x V).2 ?_) o
  obtain ⟨i, d⟩ := (comap_mem_cusp_set_iff v x _).1 d
  rw [comap_valuation_lt_one_iff₁₈, ringHom_map_cuspCoordinate, hJ] at d
  change V.valuation (cu (a.1.1 v) (algebraMap K F (a.1.2 x)) i) < 1 at d
  rw [ax] at d
  obtain e | e := av <;> rw [e] at d
  exacts [⟨i, d⟩, exists_valuation_cu_lt_one_of_div V (AbsoluteGenusZero.valuation_algebraMap_eq_one_of_mem (fun c => b.2 _ (isAlgebraic_algebraMap c)) x0) d]
end
section
variable {p : ℕ} [Fact p.Prime] {k Q K F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {T : BranchedGaloisCover k Q} {x : k} {u : T.KK}
  {P : Fin 4 → Place k T.KK} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F] [IsAlgClosed F] {ι : k →+* K}
theorem image_stabilizer_eq_conj_cusp_group (H : IsTowerOverFourPuncturedLine S T x u P) {ε : T.KK →+* F} (c : Cv K⟮ε u⟯ ∅) (e1 : ∀ a, ε (algebraMap k _ a) = algebraMap _ F (ι a)) {h : Ge K⟮ε u⟯ →* Q}
    (hh : ∀ s z, ε (T.af (h s) z) = s.1 (ε z)) (hs : Function.Surjective h) (i) (W : ValuationSubring F) (o : IsPlaceTrivialOnConstants K W) (l : W.valuation (cu (ε u) (algebraMap _ F (ι x)) i) < 1) :
    ∃ q, h '' {s | ∀ z ∈ W, s.1 z ∈ W} = Set.range fun a => q * S.c i a * q⁻¹ := by
  obtain ⟨x0, -, t, fe, ⟨p1, p2⟩, pv⟩ := H
  have ha := c.2.2.2.1
  have n := transcendental_of_curve c
  have gl : IsGalois k⟮u⟯ T.KK := fe ▸ tower_isGalois_fixedField_top T
  have ga : ∀ τ : RingAut T.KK, (∀ z : k⟮u⟯, τ z = z) → ∃ d, τ = T.af d := fun τ o =>
    (((ga_holds₂ k Q T).2.1 ⊤ isOpen_univ).2.2 τ fun z m => o ⟨z, fe.ge m⟩).imp fun _ => And.right
  have ec : ∀ i, ε (cu u (algebraMap k _ x) i) = cu (ε u) (algebraMap _ F (ι x)) i := fun i => by rw [ringHom_map_cuspCoordinate, e1]
  have eq : ∀ {d d'}, (∀ z, ε (T.af d z) = ε (T.af d' z)) → d = d' := fun o => T.inj (RingEquiv.ext fun z => ε.injective (o z))
  have h1 : ∀ s, (∀ z, s.1 (ε z) = ε z) → h s = 1 := fun s o => eq fun z => by rw [hh, o, map_one]; rfl
  have rs : ∀ V, IsPlaceTrivialOnConstants K V → ∀ z ∈ V, ∃ c : K, V.valuation (z - algebraMap _ F c) < 1 := fun V o =>
    rational_residue_of_isAlgebraic _ F _ ha ⟨V, fun c => o.2 _ (isAlgebraic_algebraMap c), o.1⟩
  have cs : ∀ V, IsPlaceTrivialOnConstants K V → ∀ a, algebraMap k _ a ∈ V.comap ε := fun V o a => by
    rw [ValuationSubring.mem_comap, e1]; exact o.2 _ (isAlgebraic_algebraMap _)
  rw [← ec, ← comap_valuation_lt_one_iff₁₈] at l
  let O : Place k T.KK := ⟨W.comap ε, cs W o, fun e => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).elim (cuspCoordinate_ne_zero_of_transcendental t x i) fun b => b (e.ge trivial)⟩
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := k⟮u⟯) (P i).1 O.1 (ValuationSubring.ext _ _ fun z => mem_iff_mem_of_same_cusp t (P i).2.1 O.2.1 (pv i) l z.2)
  obtain ⟨q, e⟩ := ga g.toRingEquiv g.commutes
  have m : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af q (P i) O := fun z => e ▸ (hg z).symm
  have pl : ∀ s : Ge K⟮ε u⟯, IsPlaceTrivialOnConstants K (W.comap (s.1 : F →+* F)) := fun s => pl_of_constants_mem_of_ne_top
    (fun a => (s.1.commutes (algebraMap _ _ a)).symm ▸ (o.2 _ (isAlgebraic_algebraMap a)) : ∀ a, s.1 (algebraMap _ F (algebraMap _ K⟮ε u⟯ a)) ∈ W)
    fun e => o.1 (eq_top_iff.2 (s.1.surjective.forall.2 fun z _ => e.ge (ValuationSubring.mem_top z)))
  refine ⟨q, Set.ext fun d => Iff.trans (b := ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) ⟨?_, fun b => ?_⟩ ⟨fun b => ?_, ?_⟩⟩
  · rintro ⟨s, b, rfl⟩ z
    show ε _ ∈ W ↔ ε _ ∈ W
    rw [hh]
    refine ⟨b _, fun w => ?_⟩
    obtain ⟨a, w⟩ := rs _ (pl s) (ε z) w
    have : ε z - algebraMap _ F a ∈ W := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 w).elim (fun e => e ▸ zero_mem W) fun w => (W.mem_or_inv_mem _).resolve_right fun y => w (b _ y)
    simpa using add_mem this (o.2 _ (isAlgebraic_algebraMap a))
  · obtain ⟨s, rfl⟩ := hs d
    obtain ⟨j, cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι ε e1 _ rfl u inferInstance n
    have le : K⟮ε u⟯ ≤ adjoin _ (Set.range ε) := adjoin_simple_le_iff.2 (subset_adjoin _ _ ⟨u, rfl⟩)
    generalize adjoin K (Set.range ε) = E at j cx ej le
    have : Algebra.IsAlgebraic E F := isAlgebraic_intermediateField_of_algebraMap_mem (A := K⟮ε u⟯) E fun z => le z.2
    have := (isGalois_and_compactSpace_of_isAlgClosed E F).1
    let w : ∀ V, IsPlaceTrivialOnConstants K V → Place K E := fun V o => ⟨V.comap (algebraMap E F), fun a => o.2 _ (isAlgebraic_algebraMap a),
      fun e => o.1 (valuationSubring_eq_top_of_isAlgebraic (A := E) V fun z => e.ge (ValuationSubring.mem_top z))⟩
    obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := E) W _ (congrArg Subtype.val ((constantExtension_existsUnique_place k _ ι _ _ j cx (rational_residue_of_isAlgebraic k _ u inferInstance) O).unique (y₁ := w W o) (y₂ := w _ (pl s))
      (ValuationSubring.ext _ _ fun z => iff_of_eq (congrArg (· ∈ W) (ej z))) (ValuationSubring.ext _ _ fun z => by
        show s.1 (j z).1 ∈ W ↔ _
        rw [ej, ← hh]
        exact (b z).symm)))
    let δ : Ge K⟮ε u⟯ := ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun z => γ.commutes ⟨z, le z.2⟩, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ _⟩
    exact ⟨s * δ, fun z y => (hγ z).2 y, by rw [map_mul, h1 δ fun z => ej z ▸ γ.commutes (j z), mul_one]⟩
  · obtain ⟨a, e⟩ := (mem_procyclic_iff_exists _ _).1 ((p1 i _).1 (ram_mul (ram_mul m b) (ram_inv m)))
    exact ⟨a, by simp only [e]; group⟩
  · rintro ⟨a, rfl⟩
    simpa only [mul_assoc] using ram_mul (ram_mul (ram_inv m) ((p1 i _).2 ((mem_procyclic_iff_exists _ _).2 ⟨a, rfl⟩))) m
end
end ProPGrothendieck.FourPuncturedLine.G
