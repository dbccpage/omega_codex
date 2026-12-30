import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.Saturation

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical commutatorElement
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G K : Subgroup (MulAut Q)} {U O U₀ : Subgroup Q}
theorem HoldsForDeepGroups.ek {R : Set (U → U) → Prop} (h : HoldsForDeepGroups p G U R) : HoldsForDeepAutomorphismGroups p G fun K => R (rs K U) := h
theorem HoldsForDeepAutomorphismGroups.ev {R : Set (U → U) → Prop} (h : HoldsForDeepAutomorphismGroups p G fun K => R (rs K U)) : HoldsForDeepGroups p G U R := h
theorem IsRationalStableFamily.bl {M : Fa p U} (r : IsRationalStableFamily G M) (ψ) : TwistedCoboundaries ψ ≤ M ψ := r.1 ▸ le_sup_left
variable [IsTopologicalGroup Q]
theorem h3_up (fv : HasFreeFiniteRankHomology p U) (h : IsOpenAbelianQuotient O U) {R : Pt p U → Prop} (r : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => ∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion h.2.1) = 1 → R (ψ * ζ) ∧ (ψ * ζ).comp (Subgroup.inclusion h.2.1) = ψ.comp (Subgroup.inclusion h.2.1) :=
  holdsOffThinSubset_mono (h3_tr fv (O := O.subgroupOf U) (h.1.preimage continuous_subtype_val) r) fun ψ _ _ a ζ e => ⟨a ζ fun y m => (DFunLike.congr_fun e ⟨y, m⟩ :), by rw [MonoidHom.mul_comp, e, mul_one]⟩
omit [IsTopologicalGroup Q] [TopologicalSpace Q] in
theorem h3_yn {N N' : Set (U → U)} {ψ : U →* ℂ_[p]} {X X'} (h : N ⊆ N') (l : X ≤ X') : yk N ψ X ≤ yk N' ψ X' := sup_le_sup_left (span_mono (by rintro _ ⟨k, m, z, n, e⟩; exact ⟨k, h m, z, l n, e⟩)) _
omit [IsTopologicalGroup Q] in
theorem sat_movingPart_eq_offThinSet (S : saturationProperties p U) {X : Fa p U} (r : sat X = X) {N : Set (U → U)} (s : ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (X ψ)) {y : Fa p U} (hy : ∀ ψ, y ψ = yk N ψ (X ψ)) :
    HoldsOffThinSet (fun ψ => sat y ψ = y ψ) ∧ ∀ ψ : Pt p U, Continuous ψ → y ψ ≤ sat y ψ := by
  obtain ⟨W, w1, w2⟩ := (S X fun ψ => le_sup_left.trans_eq (congrFun r ψ)).2.1
  replace w2 : ∀ Ψ : ContinuousCharacterPoint p U, X Ψ.1 = vs (vl Ψ) W := fun Ψ => (congrFun r _).symm.trans (w2 Ψ)
  have v : ∀ (Ψ : ContinuousCharacterPoint p U) (k : U → U) (t : U → Br p U), vl Ψ ∘ (t ∘ k - t) = (vl Ψ ∘ t) ∘ k - vl Ψ ∘ t := fun Ψ k t => funext fun _ => map_sub _ _ _
  have l : span (Br p U) {t | ∃ k ∈ N, ∃ s ∈ W, t = s ∘ k - s} ≤ CocycleSectionsAlongFamily (uc p U) := span_le.2 (by
    rintro _ ⟨k, m, t, n, rfl⟩
    refine sub_mem (subset_span fun Ψ => ?_) (w1 n)
    rw [show (vl Ψ).toMonoidHom.comp (uc p U) = Ψ.1 from MonoidHom.ext fun _ => rfl]
    exact (s _ Ψ.2).2.1 ((s _ Ψ.2).2.2 k m _ ((w2 Ψ).ge (comp_mem_valueSpan _ n))))
  have e : ∀ Ψ : ContinuousCharacterPoint p U, y Ψ.1 = TwistedCoboundaries Ψ.1 ⊔ vs (vl Ψ) (span (Br p U) {t | ∃ k ∈ N, ∃ s ∈ W, t = s ∘ k - s}) := fun Ψ => by
    rw [hy, yk, valueSpan_span, w2]
    refine congrArg (TwistedCoboundaries Ψ.1 ⊔ ·) (le_antisymm (span_le.2 ?_) (span_mono ?_))
    · rintro _ ⟨k, m, d, n, rfl⟩
      refine mem_comap (f := LinearMap.funLeft ℂ_[p] ℂ_[p] k - LinearMap.id).1 (span_le.2 ?_ n)
      rintro _ ⟨t, n, rfl⟩
      exact subset_span ⟨_, ⟨k, m, t, n, rfl⟩, v Ψ k t⟩
    · rintro _ ⟨_, ⟨k, m, t, n, rfl⟩, rfl⟩
      exact ⟨k, m, _, comp_mem_valueSpan _ n, v Ψ k t⟩
  exact ⟨(S y fun ψ => le_sup_left.trans_eq (hy ψ).symm).2.2.1 _ l e, fun ψ d => (e ⟨ψ, d⟩).trans_le (sup_le le_sup_left (h3_le l (fun Ψ => le_sup_right.trans_eq (e Ψ).symm) ⟨ψ, d⟩))⟩
omit [IsTopologicalGroup Q] in
theorem movingPart_derived_le_movingPart_movingPart (a : h3A p K U) {ψ : Pt p U} {X} (s : IsStableCocycleSubmodule (rs K U) ψ X) : yk (rs (dr K 1) U) ψ X ≤ yk (rs K U) ψ (yk (rs K U) ψ X) := by
  rw [dr_succ, dr_zero]
  refine sup_le le_sup_left (span_le.2 ?_)
  rintro _ ⟨k, m, z, n, rfl⟩
  refine commutator_acts_trivially_mod a s.2.2 (fun k m k' m' z n => Set.mem_of_eq_of_mem ?_ (sub_mem (comp_sub_mem_movingPart m' (comp_sub_mem_movingPart m n)) (comp_sub_mem_movingPart m (comp_sub_mem_movingPart m' n)))) k m z n
  ext; simp; ring
variable (c : h3C p G)
include c
theorem h3_y (o : IsOpen (U : Set Q)) {X : Fa p U} (r : IsRationalStableFamily G X) : ∃ Y, IsRationalStableFamily G Y ∧ Y ≤ X ∧ Tm G Y ∧ HoldsForDeepGroups p G U fun N => (HoldsOffThinSet fun ψ => yk N ψ (X ψ) = Y ψ) ∧ ∀ ψ : Pt p U, Continuous ψ → yk N ψ (X ψ) ≤ Y ψ := by
  obtain ⟨fv, -, S, -, -, -, A⟩ := c.2.2 U o
  have := h3_dom fv
  obtain ⟨ψ₀, gp⟩ := exists_general_point_univ fv
  obtain ⟨_, fd⟩ := h3_fd fv
  have := (fd ψ₀).1
  obtain ⟨y, hy⟩ : ∃ y : Subgroup (MulAut Q) → Fa p U, ∀ K ψ, y K ψ = yk (rs K U) ψ (X ψ) := ⟨_, fun _ _ => rfl⟩
  have B := A.and r.2.ek
  obtain ⟨K₀, b, m⟩ := B.min c.2.1 fun K => finrank ℂ_[p] (sat (y K) ψ₀)
  have ss : ∀ K, sat (sat (y K)) = sat (y K) := fun K => (S (y K) fun ψ => le_sup_left.trans_eq (hy K ψ).symm).1
  have F : HoldsForDeepAutomorphismGroups p G fun K => h3A p K U ∧ (∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule (rs K U) ψ (X ψ)) ∧ sat (y K) = sat (y K₀) := (B.and m).mono fun K ⟨a, l, n⟩ => by
    have q : sat (y K) ≤ sat (y K₀) := i1_sat fun ψ _ _ o => by
      rw [hy] at o ⊢
      exact h3_yn (restrictedMaps_mono l) le_rfl o
    have := finiteDimensional_of_le (h3_sz (M := y K₀) gp.2.1)
    exact ⟨a.1.1, a.2, q.antisymm (((S (sat (y K₀)) fun _ => le_sup_left).2.2.2 (ss K₀)).1 _ (ss K) ψ₀ gp (eq_of_le_of_finrank_le (q ψ₀) n).ge)⟩
  have l : sat (y K₀) ≤ X := (sat_mono_of_holdsOffThinSet_le (Th_of_forall_continuous fun ψ d => (hy K₀ ψ).trans_le (movingPart_le_self (b.2 ψ d)))).trans_eq r.1
  have ss := ss K₀
  generalize sat (y K₀) = Y at F l ss
  have F' : HoldsForDeepAutomorphismGroups p G fun K => (HoldsOffThinSet fun ψ => yk (rs K U) ψ (X ψ) = Y ψ) ∧ ∀ ψ : Pt p U, Continuous ψ → yk (rs K U) ψ (X ψ) ≤ Y ψ := F.mono fun K ⟨_, s, e⟩ => by
    obtain ⟨u, v⟩ := sat_movingPart_eq_offThinSet S r.1 s (hy K)
    rw [e] at u v
    exact ⟨holdsOffThinSubset_mono u fun ψ _ _ q => (hy K ψ).symm.trans q.symm, fun ψ d => (hy K ψ).ge.trans (v ψ d)⟩
  refine ⟨Y, ⟨ss, (F.mono fun K ⟨a, s, e⟩ => ?_).ev⟩, l, ((F.and (F'.and (F'.sh 1))).mono fun K ⟨⟨a, s, _⟩, ⟨t, _⟩, t', _⟩ => holdsOffThinSubset_mono (Th_and_of_isDomain t t') fun ψ _ d ⟨u, u'⟩ => ?_).ev, F'.ev⟩
  · rw [← e]
    exact h3_st fv a (Th_of_forall_continuous fun ψ d => by rw [hy]; exact (stable_movingPart (s ψ d)).2.2)
  · have := u'.ge.trans (movingPart_derived_le_movingPart_movingPart a (s ψ d))
    have q := movingPart_le_self (stable_movingPart (s ψ d))
    rw [u] at this q
    exact q.antisymm this
theorem splitting_of_le_orthogonal (o : IsOpen (U : Set Q)) (sw : ∀ N ⊆ rs (HomologyTrivialStabilizer p G U) U, ∀ (ψ χ ω : Pt p U) A C D, Continuous ψ → Continuous χ → χ ≠ 1 → ω ≠ 1 → ψ * χ * ω = 1 → IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N χ C → IsStableCocycleSubmodule N (ψ * χ) D → HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D →
    (ψ ≠ 1 → HasInvariantPrimitives N χ ψ C (TwistedCoboundaries ψ) A D) ∧ HasInvariantPrimitives N ψ ω A (TwistedCoboundaries ω) (pq ω D) (pq (ψ * ω) C)) {M C : Fa p U} (r : IsRationalStableFamily G M) (r' : IsRationalStableFamily G C) (l : C ≤ pp M) (h : SplitsOffThinSet G ContinuousTwistedCocycles TwistedCoboundaries M M) : SplitsOffThinSet G M C C C := by
  obtain ⟨fv, f2, S, P, n, -, A⟩ := c.2.2 U o
  have := h3_dom fv
  have := h3_dom f2
  have := fv.1
  refine ((A.and (r.2.ek.and h.ek)).mono fun K ⟨a, s, t⟩ => holdsOffThinSubset_mono (Th_and_of_isDomain (holdsOffThinSet_pullback_of_surjective f2 (ζ := 1) (j := fun y : U × U => (y.1⁻¹, 1) * (1, y.1⁻¹) * (y.2, 1))
    (ω := fun Ψ => (h3i (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))).coprod (Ψ.comp (.inl _ _))) (IsLocallyConstant.const 1) (by fun_prop) (fun Ψ y => by rw [map_mul, map_mul]; exact (mul_one _).symm)
    (fun Φ d => ⟨(Φ.comp (.inr _ _)).coprod (h3i (Φ.comp (.inr _ _) * Φ.comp (.inl _ _))), show Continuous fun y : U × U => Φ (1, y.1) * (Φ (1, y.2⁻¹) * Φ (y.2⁻¹, 1)) by fun_prop, MonoidHom.ext fun y => by
      rw [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]
      show Φ (1, y.1⁻¹) * (Φ (1, y.1⁻¹⁻¹) * Φ (y.1⁻¹⁻¹, 1)) * Φ (1, y.2) = Φ y
      simp [← map_mul]⟩) (Th_and_of_isDomain t (Th_and_of_isDomain (h3_lr f2 n).1 (h3_lr f2 n).2))) (h3_lr f2 (Th_and_of_isDomain n ((S M r.bl).2.2.2 r.1).2.1)).2) ?_).ev
  rintro Ψ - d ⟨⟨q, n1, n2⟩, n3, e⟩ χ ω hχ hω
  rw [MonoidHom.coprod_comp_inl] at q n1
  rw [MonoidHom.coprod_comp_inr] at q n2
  have c1 : Continuous χ := hχ ▸ d.comp (.prodMk_left 1)
  have c2 : Continuous ω := hω ▸ d.comp (.prodMk_right 1)
  rw [← hχ, ← hω] at q n1
  rw [← hχ] at n2
  rw [← hω] at n3 e
  have i := h3_i (χ * ω)
  have c3 : Continuous (h3i (χ * ω)) := (c1.mul c2).comp continuous_inv
  generalize h3i (χ * ω) = ψ at *
  have c4 := s (ψ * χ) (c3.mul c1)
  obtain ⟨B, b⟩ := (sw _ (restrictedMaps_mono a.2.1) χ ψ ω _ _ _ c1 c3 n1 n3 (by rw [mul_comm χ, mul_assoc, i]) (s χ c1) (stable_restrictedMaps_cocycles a.1 c3) (mul_comm ψ χ ▸ c4)
    ((sw _ (restrictedMaps_mono a.2.1) ψ χ ω _ _ _ c3 c1 n2 n3 (by rw [mul_assoc, i]) (stable_restrictedMaps_cocycles a.1 c3) (s χ c1) c4 (q _ _ rfl rfl)).1 n1)).2
  rw [(P ψ _ c3 i).1, ← e _ (by rw [mul_assoc, i])] at b
  exact ⟨B, fun v m z k => let b := b v m z (l ω k); ⟨b.1, b.2.1, b.2.2.1, fun j u => ⟨r'.bl _ (b.2.2.2 j u).1, by rw [if_pos k]; exact (b.2.2.2 j u).1⟩⟩⟩
variable [CompactSpace Q] [T2Space Q]
theorem isRisingFamily_sat_cocycles : IsRisingFamily G U₀ fun U => (sat ContinuousTwistedCocycles : Fa p U) := by
  refine ⟨fun U _ o k m ψ _ => ?_, fun U _ o => ?_⟩
  · obtain ⟨e, rfl, c1, c2, -⟩ := h3_eq o m
    exact h3_sat (c.2.2 U o).1 e c1 c2 (Th_of_forall_continuous fun _ _ _ n => comp_mem_cocycles_comp₂ n (j := (e : U →* U)) c1) ψ
  obtain ⟨fv, -, S, -, n, -, A⟩ := c.2.2 U o
  have := h3_dom fv
  have e : sat (TwistedCoboundaries ⊔ ContinuousTwistedCocycles) = (sat ContinuousTwistedCocycles : Fa p U) := (i1_sat fun _ _ m _ => m).antisymm (i1_sat fun _ _ m _ => mem_sup_right m)
  refine ⟨⟨by have := (S (TwistedCoboundaries ⊔ ContinuousTwistedCocycles) fun _ => le_sup_left).1; rwa [e] at this, (A.mono fun K a => h3_st fv a.1 (Th_of_forall_continuous fun _ d => (stable_restrictedMaps_cocycles a.1 d).2.2)).ev⟩, fun O h => holdsOffThinSubset_mono (h3_up fv h (holdsOffThinSubset_mono n fun ψ _ d m => And.intro d m)) fun ψ _ d q => ?_⟩
  have ci : Continuous (Subgroup.inclusion h.2.1) := continuous_subtype_val.subtype_mk _
  refine iSup₂_le fun ζ z => ?_
  rintro _ ⟨v, m, rfl⟩
  exact (c.2.2 O h.1).2.2.2.2.2.1 _ (d.comp ci) (fun u => (q (h3i ψ) (MonoidHom.ext fun y => DFunLike.congr_fun u y⁻¹)).1.2 (by rw [mul_comm, h3_i])) ((q ζ z).2 ▸ comp_mem_cocycles_comp₂ (h3_sz (q ζ z).1.1 m) ci)
theorem exists_isRisingFamily_eq_movingPart {X : ∀ U : Subgroup Q, Fa p U} (r : IsRisingFamily G U₀ X) : ∃ Y, IsRisingFamily G U₀ Y ∧ ∀ U ≤ U₀, IsOpen (U : Set Q) → Y U ≤ X U ∧ Tm G (Y U) ∧ HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => yk N ψ (X U ψ) = Y U ψ := by
  choose! Y y1 y2 y3 y4 using fun U l o => h3_y c o (r.2 U l o).1
  refine ⟨Y, ⟨fun U l o k m ψ _ => ?_, fun U l o => ⟨y1 U l o, fun O h => ?_⟩⟩, fun U l o => ⟨y2 U l o, y3 U l o, ev_mono₃ (y4 U l o) fun _ => And.left⟩⟩
  · obtain ⟨e, rfl, c1, c2, nm⟩ := h3_eq o m
    obtain ⟨K, a, t, u⟩ := ((c.2.2 U o).2.2.2.2.2.2.and (y4 U l o).ek).ex
    rw [← (y1 U l o).1]
    refine h3_sat (c.2.2 U o).1 e c1 c2 (holdsOffThinSubset_mono t fun χ _ d q => q ▸ (sup_le (span_le.2 ?_) (span_le.2 ?_) : _ ≤ (Y U (χ.comp (e : U →* U))).comap (LinearMap.funLeft _ _ e))) ψ
    · rintro _ rfl
      exact (y1 U l o).bl _ (sub_one_mem_coboundaries₂ _)
    · rintro _ ⟨n, b, z, w, rfl⟩
      refine u (χ.comp (e : U →* U)) (d.comp c1) (Set.mem_of_eq_of_mem ?_ (comp_sub_mem_movingPart (nm K (c.1.trans a.2.2) n b) (r.1 U l o _ m χ d z w)))
      ext; simp [LinearMap.funLeft]
  · have fv := (c.2.2 U o).1
    have := h3_dom fv
    have l' := h.2.1.trans l
    obtain ⟨K, ⟨⟨s, s1, s2⟩, -⟩, ⟨t, -⟩, -, u⟩ := ((c.2.2 O h.1).2.2.2.2.2.2.and ((y4 U l o).ek.and (y4 O l' h.1).ek)).ex
    refine holdsOffThinSubset_mono (Th_and_of_isDomain (h3_up fv h t) ((r.2 U l o).2 O h)) fun ψ _ d ⟨q, w⟩ => iSup₂_le fun ζ z => map_le_iff_le_comap.2 ((q ζ z).1.ge.trans (sup_le (span_le.2 ?_) (span_le.2 ?_)))
    · rintro _ rfl
      exact (y1 O l' h.1).bl _ ((q ζ z).2 ▸ sub_one_mem_coboundaries₂ _)
    · rintro _ ⟨n, ⟨k, b, e⟩, v, m, rfl⟩
      refine u (ψ.comp (Subgroup.inclusion h.2.1)) (d.comp (continuous_subtype_val.subtype_mk _)) (Set.mem_of_eq_of_mem ?_ (comp_sub_mem_movingPart (s1.ge ⟨⟨k, b⟩, rfl⟩) (w (mem_iSup_of_mem ζ (mem_iSup_of_mem z (mem_map_of_mem m))))))
      exact funext fun y => congrArg (v · - _) (Subtype.ext ((e _).trans ((s2 ⟨k, b⟩).2.1 y).symm))
end ProPGrothendieck.VirtuallySolubleAction
