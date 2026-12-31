import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ArithmeticGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
theorem t1_ext {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [CompactSpace H] (ι : H →* G) (ic : Continuous ι) (ii : Function.Injective ι)
    (h : H →* Y.Q) (h1 : Continuous h) (h2 : Function.Surjective h) (hN : (h.ker.map ι).Normal) (ρ : G →* padicAbsGaloisGroup p)
    (ρc : Continuous ρ) (hk : ρ.ker = ι.range) :
    ∃ (Z : Ac Y) (π : G →* Z.E), Continuous π ∧ Function.Surjective π ∧ (∀ s, Z.pr (π s) = ρ s) ∧ ∀ u, Z.j (h u) = π (ι u) := by
  let N := h.ker.map ι
  have hc : IsClosed (N : Set G) := ic.isClosedMap _ (isClosed_singleton.preimage h1)
  let π := QuotientGroup.mk' N
  have hπ : ∀ x, π x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  have πc : Continuous π := QuotientGroup.continuous_mk
  let j : Y.Q →* G ⧸ N := h.liftOfSurjective h2 ⟨π.comp ι, fun x hx => (hπ _).2 ⟨x, hx, rfl⟩⟩
  have hj : ∀ x, j (h x) = π (ι x) := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have jc : Continuous j := (h1.isClosedMap.isQuotientMap h1 h2).continuous_iff.2 (by
    rw [show j ∘ h = π ∘ ι from funext hj]; exact πc.comp ic)
  have ji : Function.Injective j := (injective_iff_map_eq_one _).2 fun q hq => by
    obtain ⟨x, rfl⟩ := h2 q
    obtain ⟨y, hy, e⟩ := (hπ _).1 ((hj x).symm.trans hq)
    obtain rfl : y = x := ii e
    exact hy
  have jr : j.range = ι.range.map π := le_antisymm
    (by rintro _ ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := h2 q; exact ⟨_, ⟨x, rfl⟩, (hj x).symm⟩) (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, hj x⟩)
  obtain ⟨κ, hκ⟩ := exists_conj_action_of_normal_range j ji (by
    rw [jr, ← hk]; exact Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective N))
  have k0 : ∀ x, ρ (ι x) = 1 := fun x => MonoidHom.mem_ker.1 (hk.ge ⟨x, rfl⟩)
  exact ⟨{ E := G ⧸ N
           e6 := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hc
           j := j
           κ := κ
           pr := QuotientGroup.lift N ρ (by rintro _ ⟨x, -, rfl⟩; exact k0 x)
           con := ⟨jc, ji, Continuous.quotient_lift ρc _⟩
           inn := fun e q => ⟨hκ e q, by obtain ⟨x, rfl⟩ := h2 q; rw [hj]; exact k0 x⟩ },
    π, πc, QuotientGroup.mk'_surjective N, fun _ => rfl, hj⟩
theorem t1_aut {A Ω : Type} [Field A] [Field Ω] (ε : A →+* Ω) (s : Ω ≃+* Ω) (h1 : ∀ z, s (ε z) ∈ Set.range ε) (h2 : ∀ z, s.symm (ε z) ∈ Set.range ε) :
    ∃ τ : RingAut A, ∀ z, ε (τ z) = s (ε z) := by
  choose f hf using h1
  choose g hg using h2
  exact ⟨⟨⟨f, g, fun z => ε.injective (by simp [hf, hg]), fun z => ε.injective (by simp [hf, hg])⟩,
    fun a b => ε.injective (by simp [hf]), fun a b => ε.injective (by simp [hf])⟩, hf⟩
theorem t1_nu {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) {p : ℕ} (hp : p.Prime) (s : Ω ≃+* Ω)
    (hs : ∀ x, IsAlgebraic K x → IsAlgebraic K (s.symm x)) (r : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge L) (hc : Continuous r) (hr : ∀ t x, (r t).1 x = s (t.1 (s.symm x))) :
    MaxProPUnramifiedKernel L ∅ p ≤ (MaxProPUnramifiedKernel L ∅ p).comap r := fun n hn => by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, he⟩, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hn (U.comap r) ⟨h1.comap r, h2.preimage hc, exists_eq_pow_of_dvd_prime_pow (e := e) hp ?_, fun V hV _ t ht => ?_⟩
  · rw [Subgroup.index_comap, ← he]
    exact Subgroup.relIndex_dvd_index_of_normal U _
  · have hm : ∀ x, x ∈ V.comap (s.symm : Ω →+* Ω) ↔ s.symm x ∈ V := fun _ => Iff.rfl
    refine h4 (V.comap (s.symm : Ω →+* Ω)) ⟨fun e => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 _ (hs x hx)⟩
      (Set.notMem_empty _) (r t) fun x hx => ?_
    · have : s x ∈ V.comap (s.symm : Ω →+* Ω) := e ▸ trivial
      rwa [hm, s.symm_apply_apply] at this
    · have := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (ht _ ((hm x).1 hx))
      have e : s.symm ((r t).1 x - x) = t.1 (s.symm x) - s.symm x := by
        rw [hr, map_sub, s.symm_apply_apply]
      rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, hm, map_inv₀, e, ← map_eq_zero_iff _ s.symm.injective, e]
      exact this
theorem t1_tw {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {M : IntermediateField K Ω}
    (ι : Qb p ≃+* algebraicClosure K Ω) {h : ProPGrothendieck.Ge M →* Y.Q} (hC : Cv M ∅) (hq : IsStableUnramifiedProPQuotient M ∅ p h) (hk : h.ker = MaxProPUnramifiedKernel M ∅ p) :
    ∃ (T : BranchedGaloisCover (Qb p) Y.Q) (ε : T.KK →+* Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ c, ε (algebraMap _ _ c) = ι c) ∧ (∀ u z, ε (T.af (h u) z) = u.1 (ε z)) ∧
      ∀ x, x ∈ Set.range ε ↔ ∀ s ∈ h.ker, s.1 x = x := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨⟨T0, e, hR⟩, -⟩ := br1_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq
  have h2 := (gk_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq ⟨ι.symm⟩ T0 e hR).2 hk
  obtain ⟨T, J, hJ⟩ := bcx_holds _ (Qb p) Y.Q (ι.symm : _ →+* _) T0
  have h3 : ∀ c, J (algebraMap _ _ (ι c)) = algebraMap _ _ c := fun c => (hJ.cst _).trans (congrArg _ (ι.symm_apply_apply c))
  have h4 : Function.Surjective J := fun z => by
    have : adjoin (Qb p) (Set.range J) ≤ J.fieldRange.toIntermediateField fun c => ⟨_, h3 c⟩ := adjoin_le_iff.2 fun _ h => h
    exact this (hJ.gen ▸ mem_top)
  let J' := RingEquiv.ofBijective J ⟨J.injective, h4⟩
  have h5 : ∀ z, J'.symm (J z) = z := J'.symm_apply_apply
  refine ⟨T, e.toRingHom.comp J'.symm.toRingHom, ((glu_holds₂ _ (Qb p) Y.Q _ T0 T0 T T J J hJ hJ).2.2.2.2 _).1 h2, fun c => ?_, fun u z => ?_,
    fun x => Iff.trans ⟨fun ⟨z, k⟩ => ⟨_, k⟩, fun ⟨z, k⟩ => ⟨J z, (congrArg e (h5 z)).trans k⟩⟩ (hR.1 x)⟩
  · show e (J'.symm _) = _
    rw [← h3, h5, e.commutes]
    rfl
  · obtain ⟨z, rfl⟩ := h4 z
    show e (J'.symm _) = u.1 (e (J'.symm _))
    rw [← hJ.eqv, h5, h5, hR.2]
theorem t1_gen {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} (hC : Cv M ∅) :
    ∃ (B : Set X.Ω) (t : X.Ω), B.Finite ∧ t ∈ B ∧ Transcendental (Qb p) t ∧ adjoin (Qb p) B = M := by
  obtain ⟨⟨B, hB⟩, h1, -⟩ := hC
  obtain ⟨t, ht⟩ : ∃ t : M, Transcendental (Qb p) t := by
    by_contra k
    have : Algebra.IsAlgebraic (Qb p) M := ⟨fun t => not_not.1 fun e => k ⟨t, e⟩⟩
    rw [trdeg_eq_zero] at h1
    exact zero_ne_one h1
  refine ⟨insert t.1 B, t, B.finite_toSet.insert _, Set.mem_insert _ _, (transcendental_algebraMap_iff (algebraMap M X.Ω).injective).2 ht,
    le_antisymm (adjoin_le_iff.2 (Set.insert_subset t.2 (adjoin_le_iff.1 hB.le))) (hB.ge.trans (adjoin.mono _ _ _ (Set.subset_insert _ _)))⟩
theorem t1_keep {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {B : Set X.Ω} {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup B) {x : X.Ω} (hx : x ∈ adjoin (Qb p) B) : s x ∈ adjoin (Qb p) B := by
  induction hx using adjoin_induction with
  | mem x hx => rw [mem_Fx_iff_forall_apply_eq.1 hs x hx]; exact subset_adjoin _ _ hx
  | algebraMap a => exact c_res_apply s a ▸ (adjoin (Qb p) B).algebraMap_mem (X.res s a)
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv x _ h => rw [map_inv₀]; exact inv_mem h
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
theorem placeModelReduction_holds₂ : T1 := by
  classical
  rintro p _ Y X M h ⟨hC, h1, h2, h3⟩
  obtain ⟨B, t, bf, tB, ht, rfl⟩ := t1_gen hC
  have := hC.2.2.2.1
  have := compactSpace_Ge (adjoin (Qb p) B)
  have := isGalois_intermediateField_of_mem ev_holds₂ Y.odd ht (subset_adjoin ℚ_[p] B tB)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (X.Ω ≃ₐ[adjoin ℚ_[p] B] X.Ω) ≃* X.PointwiseFixingSubgroup B, ∀ s x, (ψ s).1 x = s x :=
    ⟨(galEquivFixingSubgroup _).trans (MulEquiv.subgroupCongr (Fx_adjoin_eq B)), fun _ _ => rfl⟩
  have hψ' : ∀ s x, ψ.symm s x = s.1 x := fun s x => by rw [← hψ, ψ.apply_symm_apply]
  have hle : ∀ x ∈ adjoin ℚ_[p] B, x ∈ adjoin (Qb p) B := fun x hx => (mem_adjoin_Qb_iff_mem_adjoin_union_Cs B x).2 (adjoin.mono _ _ _ Set.subset_union_left hx)
  obtain ⟨ι, hι⟩ : ∃ ι : ProPGrothendieck.Ge (adjoin (Qb p) B) →* (X.Ω ≃ₐ[adjoin ℚ_[p] B] X.Ω), ∀ u x, ι u x = u.1 x :=
    ⟨MonoidHom.mk' (fun u => { u.1.toRingEquiv with commutes' := fun z => u.1.commutes ⟨z.1, hle _ z.2⟩ }) fun _ _ => rfl, fun _ _ => rfl⟩
  have ic : Continuous ι := continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have := continuous_subtype_val.continuousAt (x := (1 : ProPGrothendieck.Ge (adjoin (Qb p) B))) ((mem_nhds_one_galois_iff_exists_finset {s | ∀ x ∈ S, s x = x}).2 ⟨S, fun _ k => k⟩)
    exact Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun u hu => hS _ fun x hx => (hι u x).trans (hu x hx))
  have ii : Function.Injective ι := fun u v e => Subtype.ext (AlgEquiv.ext fun x => by rw [← hι, ← hι, e])
  let ρ := X.res.comp ((X.PointwiseFixingSubgroup B).subtype.comp ψ.toMonoidHom)
  have hρ : ∀ s a, X.c (ρ s a) = s (X.c a) := fun s a => (c_res_apply _ a).trans (hψ _ _)
  have ρc : Continuous ρ := continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
    exact ⟨S.image X.c, fun s hs => hS _ fun x hx => c_injective₂ ((hρ s x).trans (hs _ (Finset.mem_image_of_mem _ hx)))⟩
  have hk : ρ.ker = ι.range := by
    refine le_antisymm (fun s hs => ?_) ?_
    · have k : (ψ s).1 ∈ X.PointwiseFixingSubgroup (adjoin (Qb p) B) := by
        rw [Fx_adjoin_Qb_eq_Fx_union_Cs, Fx_union_eq_inf]
        exact ⟨(ψ s).2, res_eq_one_iff_mem_Fx_Cs.1 hs⟩
      refine ⟨⟨{ s.toRingEquiv with commutes' := fun z => (hψ s _).symm.trans (mem_Fx_iff_forall_apply_eq.1 k z.1 z.2) }, (mem_Ge_iff_fixes_algebraic _ _).2 fun x hx => ?_⟩, AlgEquiv.ext fun x => hι _ x⟩
      exact (hψ s _).symm.trans (mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_mem_Fx_Cs.1 hs) x (isAlgebraic_Qb_iff_mem_Cs.1 hx))
    · rintro _ ⟨u, rfl⟩
      exact AlgEquiv.ext fun a => c_injective₂ ((hρ _ a).trans ((hι _ _).trans ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, rfl⟩))))
  obtain ⟨c, hc⟩ := exists_conj_action_of_normal_range ι ii (hk ▸ inferInstance)
  have hc' : ∀ s u x, (c s u).1 (s x) = s (u.1 x) := fun s u x => by
    rw [← hι, hc, ← hι]
    simp
  have hK : ∀ s, ∀ n ∈ h.ker, c s n ∈ h.ker := fun s n hn => by
    rw [h3] at hn ⊢
    refine t1_nu _ Fact.out s.toRingEquiv (fun x hx => ?_) (c s).toMonoidHom ((ic.isClosedEmbedding ii).isInducing.continuous_iff.2 ?_) (fun u x => ?_) hn
    · obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hx
      exact isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, hρ s⁻¹ a⟩
    · rw [show ι ∘ (c s).toMonoidHom = fun q => s * ι q * s⁻¹ from funext (hc s)]
      fun_prop
    · exact (congrArg _ (s.apply_symm_apply x).symm).trans (hc' s u _)
  obtain ⟨Z, π, πc, πs, e1, e3⟩ := t1_ext Y ι ic ii h h1 h2 ⟨by
    rintro _ ⟨n, hn, rfl⟩ s
    exact ⟨c s n, hK s n hn, hc s n⟩⟩ ρ ρc hk
  have e4 : ∀ s u, h (c s u) = Z.κ (π s) (h u) := fun s u => Z.con.2.1 (by
    rw [(Z.inn _ _).1, e3, e3, hc, map_mul, map_mul, map_inv])
  have e5 : ∀ U : Subgroup Z.E, IsOpen (U : Set Z.E) ↔ ∃ S : Finset X.Ω, ∀ s, (∀ x ∈ S, s x = x) → π s ∈ U := fun U => by
    rw [← (πc.isClosedMap.isQuotientMap πc πs).isOpen_preimage]
    exact ⟨fun k => (mem_nhds_one_galois_iff_exists_finset _).1 (k.mem_nhds (U.comap π).one_mem), fun k => (U.comap π).isOpen_of_mem_nhds ((mem_nhds_one_galois_iff_exists_finset _).2 k)⟩
  have e6 : ∀ s : X.PointwiseFixingSubgroup B, Z.pr (π (ψ.symm s)) = X.res s := fun s => (e1 _).trans (congrArg (fun u : X.PointwiseFixingSubgroup B => X.res u) (ψ.apply_symm_apply s))
  refine ⟨Z, B, π.comp ψ.symm.toMonoidHom, bf, ⟨le_antisymm (fun e he => ?_) ?_, ?_⟩, ?_, πs.comp ψ.symm.surjective,
    fun s => ⟨e6 s, fun x => ⟨fun k => ?_, t1_keep s.2⟩⟩, fun U => (e5 U).trans ⟨fun ⟨S, k⟩ => ⟨S, S.finite_toSet, fun s m => k _ fun x hx => (hψ' s x).trans (mem_Fx_iff_forall_apply_eq.1 m x hx)⟩,
      fun ⟨S, f, k⟩ => ⟨f.toFinset, fun s m => ?_⟩⟩, fun s u v e => ?_⟩
  · obtain ⟨s, rfl⟩ := πs e
    obtain ⟨u, rfl⟩ := hk.le ((e1 s).symm.trans he)
    exact ⟨_, e3 u⟩
  · rintro _ ⟨q, rfl⟩
    exact (Z.inn 1 q).2
  · obtain ⟨V, pl, -⟩ := (((ev_holds₂ p X Y.odd).2 t ht).2.1 0).1
    obtain ⟨U, hU⟩ := ((ev_holds₂ p X Y.odd).1 V pl).2.2.2 B bf
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun σ hσ => ?_) U.isOpen
    obtain ⟨s, hs, -, k⟩ := hU σ hσ
    exact ⟨_, (e6 ⟨s, hs⟩).trans k⟩
  · obtain ⟨θ, hθ⟩ := exists_algEquiv_algebraicClosure_eq_algHom (Algebra.ofId (Qb p) X.Ω)
    obtain ⟨T, ε, t1, t2, t3, t4⟩ := t1_tw Y θ.toRingEquiv hC ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu _ ∅ p⟩ h3
    replace t2 : ∀ a, ε (algebraMap _ _ a) = X.c a := fun a => (t2 a).trans (hθ a)
    have t5 : ∀ (s : X.Ω ≃ₐ[adjoin ℚ_[p] B] X.Ω) z, s (ε z) ∈ Set.range ε := fun s z => (t4 _).2 fun n hn => by
      have := hc' s (c s⁻¹ n) (ε z)
      rwa [(t4 _).1 ⟨z, rfl⟩ _ (hK s⁻¹ n hn), ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
    refine ⟨T, t1, fun D => ⟨⟨(fixingSubgroup _ (D.image ε : Set X.Ω)).map π, (e5 _).2 ⟨D.image ε, fun s m => ⟨s, (_root_.mem_fixingSubgroup_iff _).2 m, rfl⟩⟩⟩, ?_⟩⟩
    rintro _ - ⟨s, m, rfl⟩
    obtain ⟨τ, hτ⟩ := t1_aut ε s.toRingEquiv (t5 s) (t5 s⁻¹)
    replace hτ : ∀ z, ε (τ z) = s (ε z) := hτ
    refine ⟨τ, fun a => ε.injective ?_, fun d z => ε.injective ?_, fun z hz => ε.injective ?_⟩
    · rw [hτ, t2, t2, e1, hρ]
    · obtain ⟨u, rfl⟩ := h2 d
      rw [hτ, t3, ← e4, t3, hτ, hc']
    · exact (hτ z).trans ((_root_.mem_fixingSubgroup_iff _).1 m _ (Finset.mem_image_of_mem _ hz))
  · exact s.1.symm_apply_apply x ▸ t1_keep s⁻¹.2 k
  · have := k (ψ s) (mem_Fx_iff_forall_apply_eq.2 fun x hx => (hψ s x).trans (m x (f.mem_toFinset.2 hx)))
    exact ψ.symm_apply_apply s ▸ this
  · obtain rfl : v = c (ψ.symm s) u := Subtype.ext (AlgEquiv.ext fun x => by
      obtain ⟨y, rfl⟩ := s.1.surjective x
      rw [e, ← hψ', ← hψ', hc'])
    exact e4 _ u
end ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
