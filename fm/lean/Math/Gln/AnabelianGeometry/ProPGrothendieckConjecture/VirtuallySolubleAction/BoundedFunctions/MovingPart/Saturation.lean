import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.InverseCharacter

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical commutatorElement
variable {p : ℕ} [Fact p.Prime]
section
variable (p) (V : Type) [Group V] [TopologicalSpace V]
def saturationProperties : Prop := ∀ M : Fa p V, (∀ ψ, TwistedCoboundaries ψ ≤ M ψ) → sat (sat M) = sat M ∧ (∃ W ≤ CocycleSectionsAlongFamily (uc p V), ∀ Ψ : ContinuousCharacterPoint p V, sat M Ψ.1 = vs (vl Ψ) W) ∧ (∀ W ≤ CocycleSectionsAlongFamily (uc p V), (∀ Ψ : ContinuousCharacterPoint p V, M Ψ.1 = TwistedCoboundaries Ψ.1 ⊔ vs (vl Ψ) W) → HoldsOffThinSet fun ψ => sat M ψ = M ψ) ∧
  (sat M = M → (∀ M', sat M' = M' → ∀ ψ, IsGenericPointOf Set.univ ψ → M ψ ≤ M' ψ → M ≤ M') ∧ HoldsOffThinSet (fun ψ => ∀ χ, χ * ψ = 1 → pp M ψ = pq ψ (M χ)) ∧ pp (pp M) = M)
def h3P : Prop := ∀ ψ χ : Pt p V, Continuous ψ → ψ * χ = 1 → pq χ (ContinuousTwistedCocycles ψ) = TwistedCoboundaries χ ∧ pq χ (TwistedCoboundaries ψ) = ContinuousTwistedCocycles χ ∧ ∃ B : _ →ₗ[ℂ_[p]] _ →ₗ[ℂ_[p]] ℂ_[p], ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, (∃ b, IsCupProductPrimitive₂ ψ χ v c b) ↔ B v c = 0
variable {p V} {N : Set (V → V)} {ψ : Pt p V} {A S : Submodule ℂ_[p] (V → ℂ_[p])}
theorem coboundaries_le_cocycles₃ (c : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := le_sup_left.trans (h3_sz (M := TwistedCoboundaries) c)
theorem movingPart_le_self (s : IsStableCocycleSubmodule N ψ S) : yk N ψ S ≤ S := sup_le s.1 (span_le.2 (by rintro _ ⟨k, m, c, n, rfl⟩; exact sub_mem (s.2.2 k m c n) n))
omit [TopologicalSpace V] in
theorem comp_sub_mem_movingPart {k c} (m : k ∈ N) (n : c ∈ S) : c ∘ k - c ∈ yk N ψ S := mem_sup_right (subset_span ⟨k, m, c, n, rfl⟩)
theorem stable_movingPart (s : IsStableCocycleSubmodule N ψ S) : IsStableCocycleSubmodule N ψ (yk N ψ S) := ⟨le_sup_left, (movingPart_le_self s).trans s.2.1, fun k m c n => by simpa using add_mem (comp_sub_mem_movingPart m (movingPart_le_self s n)) n⟩
theorem h3_top [FiniteDimensional ℂ_[p] S] (a : IsStableCocycleSubmodule N ψ A) (s : IsStableCocycleSubmodule N ψ S) (l : A < S) : ∃ S', A ≤ S' ∧ IsSimpleStep₃ N ψ S' S := by
  obtain ⟨T, ⟨t, u, v⟩, o⟩ := (measure fun T : Submodule ℂ_[p] (V → ℂ_[p]) => finrank ℂ_[p] S - finrank ℂ_[p] T).wf.has_min {T | IsStableCocycleSubmodule N ψ T ∧ A ≤ T ∧ T < S} ⟨A, a, le_rfl, l⟩
  refine ⟨T, u, t, s, v, fun W w x y => y.eq_of_not_lt fun z => o W ⟨w, u.trans x.le, z⟩ ?_⟩
  have := finiteDimensional_of_le y
  exact Nat.sub_lt_sub_left (finrank_lt_finrank_of_lt v) (finrank_lt_finrank_of_lt x)
theorem h3_gt {R R' R'' : Pt p V → Prop} (h : HoldsAtGeneralFiniteOrderPoints R) (h' : HoldsAtGeneralFiniteOrderPoints R') (k : ∀ ψ ∈ FiniteOrderCharacters₂ p V, R ψ → R' ψ → R'' ψ) : HoldsAtGeneralFiniteOrderPoints R'' :=
  let ⟨S, a, b⟩ := h
  let ⟨T, c, d⟩ := h'
  ⟨S ∪ T, Finset.forall_mem_union.2 ⟨a, c⟩, fun ψ m e f => k ψ m (b ψ m e (Finset.forall_mem_union.1 f).1) (d ψ m e (Finset.forall_mem_union.1 f).2)⟩
theorem h3_lr [IsTopologicalGroup V] [CompactSpace V] (fv : HasFreeFiniteRankHomology p (V × V)) {R : Pt p V → Prop} (h : HoldsOffThinSet R) : (HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (.inl _ _))) ∧ HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (.inr _ _)) :=
  ⟨holdsOffThinSet_pullback_of_surjective fv (ζ := 1) (IsLocallyConstant.const 1) (.prodMk_left 1) (fun _ _ => (mul_one _).symm) (fun ψ c => ⟨ψ.comp (.fst _ _), c.comp continuous_fst, rfl⟩) h,
    holdsOffThinSet_pullback_of_surjective fv (ζ := 1) (IsLocallyConstant.const 1) (.prodMk_right 1) (fun _ _ => (mul_one _).symm) (fun ψ c => ⟨ψ.comp (.snd _ _), c.comp continuous_snd, rfl⟩) h⟩
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G K : Subgroup (MulAut Q)} {U O : Subgroup Q}
variable (p G) in
def h3C : Prop := MulAut.conj.range ≤ G ∧ (∀ O O', O' ≤ O → IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → HomologyTrivialStabilizer p G O' ≤ HomologyTrivialStabilizer p G O) ∧ ∀ U : Subgroup Q, IsOpen (U : Set Q) → HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U) ∧ saturationProperties p U ∧ h3P p U ∧ HoldsOffThinSet (fun ψ : Pt p U => ψ ≠ 1) ∧
  (∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → ContinuousTwistedCocycles ψ ≤ sat ContinuousTwistedCocycles ψ) ∧ HoldsForDeepAutomorphismGroups p G fun K => h3A p K U ∧ K ≤ HomologyTrivialStabilizer p G U ∧ G ≤ Subgroup.normalizer (K : Set (MulAut Q))
theorem h3_c (kp : PrimitivesFromValuesAndPairing) (ks : SaturatedFamilies₂) : ForAllGroupsAndCharacteristicLayers fun p _ _ _ _ _ G _ => h3C p G := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 _ h8 _
  have ke := deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 ⊤ h8 ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  refine ⟨h8, fun O O' l c c' => ((ke O le_top c.1).2 O' l c').1, fun U o => ?_⟩
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U U o o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  obtain ⟨N, l, cr⟩ := exists_characteristic_le_of_isOpen (SurfaceGroupOuterActions.M.mk_dense h2 h3) o
  have F : ∃ (j : U → U) (ζ : Pt p U), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p U ∧ ∀ Ψ y, vl Ψ (uc p U y) = Ψ.1 (j y) * ζ y := ⟨id, 1, continuous_id, IsLocallyConstant.const 1, fun _ _ => (mul_one _).symm⟩
  refine ⟨f1, f2, fun M m => ?_, fun ψ ω c e => ?_, ?_, fun ψ c n => ?_, N, 0, cr, fun O l' d _ c => ?_⟩
  · obtain ⟨a1, ⟨W, a2, -, -, a3, -⟩, a4, a5⟩ := ks p Q g a b G₀ h1 h2 h3 h4 h5 U (uc p U) M o (fun _ _ => rfl) fun ψ _ => m ψ
    exact ⟨a1, ⟨W, a2, a3⟩, a4, fun s => ⟨fun M' s' => (a5 M' s s').1, holdsOffThinSubset_mono (a5 M s s).2.1 fun _ _ _ o => o.2.2, (a5 M s s).2.2⟩⟩
  · obtain rfl : h3i ψ = ω := by rw [← mul_one (h3i ψ), ← e, ← mul_assoc, h3_i, one_mul]
    obtain ⟨k, -, q⟩ := kp p Q g a b G₀ h1 h2 h3 h4 h5 U h x χ U u f1 (uc p U) (h3i (uc p U)) F ⟨Inv.inv, 1, continuous_inv, IsLocallyConstant.const 1, fun _ _ => (mul_one _).symm⟩
    obtain ⟨q1, q2⟩ := q ⟨ψ, c⟩ ψ (h3i ψ) (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl)
    refine ⟨(q2 e).1, (q2 e).2, ∑ i, ∑ j, vl ⟨ψ, c⟩ (k i j) • (LinearMap.mul ℂ_[p] ℂ_[p]).compl₁₂ (.proj (x i)) (.proj (x j)), fun v m d n => ?_⟩
    have z : ∀ w, SurfaceGroupOuterActions.mu ((ψ * h3i ψ) ∘ x - 1) w = 0 := fun w => by simp [SurfaceGroupOuterActions.mu, show ∀ y, ψ y * h3i ψ y = 1 from DFunLike.congr_fun e]
    simp only [z] at q1
    refine Iff.trans ⟨fun ⟨b, r⟩ => (q1 v m d n _).1 ⟨b, r, rfl⟩, fun r => ((q1 v m d n 0).2 r).imp fun _ => And.left⟩ ?_
    simp [LinearMap.sum_apply, mul_assoc, eq_comm]
  · obtain ⟨e, c, d, -⟩ := exists_continuous_eval_hasSum (I := Fin h ⊕ Fin h) (fun _ => (p : ℂ_[p])) fun _ => by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
    have i : Fin h := ⟨0, two_pos.trans_le u.2.1.1⟩
    exact ⟨_, sub_mem (character_apply_mem_boundedFunctions (x (.inl i))) (character_apply_mem_boundedFunctions 1), ⟨e.toMonoidHom.comp χ, trivial, c.comp u.2.2.1, by simp [u.2.2.2, d, hp.out.ne_zero]⟩, by rintro _ _ _ n rfl; simp at n⟩
  · have z := fun Ψ : ContinuousCharacterPoint p U => (sectionsFoxVectorsFibres_holds p Q g a b G₀ h1 h2 h3 h4 h5 U h x χ U u f1 _ F).2.2 Ψ Ψ.1 (MonoidHom.ext fun _ => rfl)
    exact ((z ⟨ψ, c⟩).2.1 n).1.trans_le (h3_le (M := ContinuousTwistedCocycles) le_rfl (fun Ψ => span_le.2 (by rintro _ ⟨s, m, rfl⟩; exact (z Ψ).1 s m)) ⟨ψ, c⟩)
  · obtain ⟨a1, a2, a3⟩ := (ke U le_top o).2 O (l'.trans l) c
    exact ⟨a3 _ ((dr_le_self d).trans a1), (dr_le_self d).trans a1, (a2 d).1⟩
omit [IsTopologicalGroup Q] in
theorem stable_restrictedMaps_cocycles (a : h3A p K U) {ψ : Pt p U} (c : Continuous ψ) : IsStableCocycleSubmodule (rs K U) ψ (ContinuousTwistedCocycles ψ) := by
  obtain ⟨r, e, a⟩ := a
  refine ⟨coboundaries_le_cocycles₃ c, le_rfl, e ▸ Set.forall_mem_range.2 fun k d m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (a k).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, (a k).2.2 ψ c]⟩⟩
theorem h3_st (fv : HasFreeFiniteRankHomology p U) (a : h3A p K U) {M : Fa p U} (h : HoldsOffThinSet fun ψ => ∀ k ∈ rs K U, ∀ c ∈ M ψ, c ∘ k ∈ M ψ) (ψ : Pt p U) (c : Continuous ψ) : IsStableCocycleSubmodule (rs K U) ψ (sat M ψ) := by
  obtain ⟨r, e, a⟩ := a
  simp only [e, Set.forall_mem_range] at h
  refine ⟨le_sup_left, h3_sz c, e ▸ Set.forall_mem_range.2 fun k => ?_⟩
  have f : ∀ ψ : Pt p U, Continuous ψ → ψ.comp (r k : U →* U) = ψ := fun ψ c => MonoidHom.ext ((a k).2.2 ψ c)
  have := h3_sat fv (M := M) (M' := M) (r k) (a k).1 (by have := (a k⁻¹).1; rwa [map_inv] at this) (holdsOffThinSubset_mono h fun ψ _ c o => (f ψ c).symm ▸ o k) ψ
  rwa [f ψ c] at this
omit [IsTopologicalGroup Q] in
theorem movingPart_commutator_le_orthogonal (a : h3A p K U) (P : h3P p U) {ψ χ : Pt p U} (c : Continuous ψ) (c' : Continuous χ) (e : χ * ψ = 1) {X} (l : X ≤ ContinuousTwistedCocycles χ) (h : yk (rs K U) χ X ≤ TwistedCoboundaries χ) : yk (rs ⁅K, K⁆ U) ψ (ContinuousTwistedCocycles ψ) ≤ pq ψ X := by
  obtain ⟨p1, p2, B, hB⟩ := P χ ψ c' e
  have e' := DFunLike.congr_fun e
  have z := (stable_restrictedMaps_cocycles a c).2.2
  refine sup_le (fun d m => (mem_pq_iff_of_mul_eq_one e').2 (((mem_pq_iff_of_mul_eq_one e').1 (p1.ge m)).imp_right fun o v n => o v (l n))) (span_le.2 ?_)
  rintro _ ⟨k, m, d, n, rfl⟩
  have q := sub_mem (z k (restrictedMaps_mono (Subgroup.commutator_le_self K) m) d n) n
  refine (mem_pq_iff_of_mul_eq_one e').2 ⟨q, fun v u => (hB v (l u) _ q).2 (commutator_acts_trivially_mod a z (Z := LinearMap.ker (B v)) ?_ k m d n)⟩
  have s : ∀ k ∈ rs K U, ∀ d ∈ ContinuousTwistedCocycles ψ, B v d = 0 → B v (d ∘ k) = 0 := fun k m d n o => by
    have t := h (comp_sub_mem_movingPart m u)
    have t1 := (hB _ (coboundaries_le_cocycles₃ c' t) _ (z k m d n)).1 (((mem_pq_iff_of_mul_eq_one e').1 (p2.ge (z k m d n))).2 _ t)
    obtain ⟨b, t2, t3⟩ := (hB v (l u) d n).2 o
    rw [map_sub, LinearMap.sub_apply, (hB _ ((stable_restrictedMaps_cocycles a c').2.2 k m v (l u)) _ (z k m d n)).1, zero_sub, neg_eq_zero] at t1
    · exact t1
    obtain ⟨r, e, a⟩ := a
    obtain ⟨k, rfl⟩ := e.le m
    exact ⟨b ∘ r k, t2.comp (a k).1, fun x y => by simp [t3, (a k).2.2 ψ c, (a k).2.2 χ c']⟩
  have w : ∀ k ∈ rs K U, ∀ k' ∈ rs K U, ∀ d ∈ ContinuousTwistedCocycles ψ, B v d * B v (d ∘ k ∘ k') = B v (d ∘ k) * B v (d ∘ k') := fun k m k' m' d n => by
    have := s k' m' (B v d • d ∘ k - B v (d ∘ k) • d) (sub_mem (smul_mem _ _ (z k m d n)) (smul_mem _ _ n)) (by simp [mul_comm])
    rwa [show (B v d • d ∘ k - B v (d ∘ k) • d) ∘ k' = B v d • d ∘ k ∘ k' - B v (d ∘ k) • d ∘ k' from rfl, map_sub, map_smul, map_smul, sub_eq_zero] at this
  intro k m k' m' d n
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  by_cases o : B v d = 0
  · exact (s k' m' _ (z k m d n) (s k m d n o)).trans (s k m _ (z k' m' d n) (s k' m' d n o)).symm
  · exact mul_left_cancel₀ o (by rw [w k m k' m' d n, w k' m' k m d n, mul_comm])
end ProPGrothendieck.VirtuallySolubleAction
