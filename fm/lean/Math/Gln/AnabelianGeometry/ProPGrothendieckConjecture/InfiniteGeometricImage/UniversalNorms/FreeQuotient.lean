import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem freeQuotient_comap_of_surjective {A C : Type} [Group A] [TopologicalSpace A] [Group C] [TopologicalSpace C] [CompactSpace A] [T2Space C] (ψ : A →* C) (c : Continuous ψ) (s : Function.Surjective ψ) {L : Subgroup C} (f : IsFreeProPQuotient p L) :
    IsFreeProPQuotient p (L.comap ψ) := by
  obtain ⟨n, x, h⟩ := f
  refine ⟨n, fun i => Function.surjInv s (x i), fun P _ _ g α => ?_⟩
  obtain ⟨t, ⟨a, b, e⟩, u⟩ := h P g α
  refine ⟨t.comp ψ, ⟨a.comp_continuous c, fun y m => b m, funext fun i => (congrArg t (Function.surjInv_eq s (x i))).trans (congrFun e i)⟩, fun t' ⟨a', b', e'⟩ => ?_⟩
  have k : ψ.ker ≤ t'.ker := fun y m => b' (show ψ y ∈ L from (MonoidHom.mem_ker.1 m) ▸ L.one_mem)
  have hτ := ψ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨t', k⟩
  generalize ψ.liftOfRightInverse _ (Function.rightInverse_surjInv s) ⟨t', k⟩ = τ at hτ
  have q := c.isClosedMap.isQuotientMap c s
  have lτ : IsLocallyConstant τ := fun S => q.isOpen_preimage.1 ((show ψ ⁻¹' (τ ⁻¹' S) = t' ⁻¹' S from Set.ext fun y => by simp only [Set.mem_preimage, hτ]) ▸ a' S)
  have w := u τ ⟨lτ, fun z m => by
    obtain ⟨y, rfl⟩ := s z
    exact MonoidHom.mem_ker.2 ((hτ y).trans (b' m)), funext fun i => by
    rw [Function.comp_apply, ← Function.surjInv_eq s (x i), hτ]
    exact congrFun e' i⟩
  exact MonoidHom.ext fun y => (hτ y).symm.trans (congrArg (fun r : C →* P => r (ψ y)) w)
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {H U : Subgroup Y.Q}
theorem nm_of_universalNorm_subgroupOf (oU : IsOpen (U : Set Y.Q)) {f : U →* Multiplicative ℤ_[p]} {l : Y.Q → ℤ_[p]} (hl : IsZeroExtendedHom U l) (e : ∀ y : U, l y = (f y).toAdd) (u : IsUniversalNormHom (H.subgroupOf U) f) : C.IsUniversalNormForm H U l := by
  intro O' l' o' lH
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := V.profinite_of_isClosed₃ (U.isClosed_of_isOpen oU)
  have oN : IsOpen (O'.subgroupOf U : Set U) := o'.preimage continuous_subtype_val
  have := V.finiteIndex_of_isOpen_subgroup oN
  obtain ⟨m, cm, km, rfl⟩ := u _ oN fun y hy => lH hy
  obtain ⟨l₁, a, b⟩ := IR.exists_extension_of_additive_on_open o' (fun y => (m ⟨Subgroup.inclusion l' y, y.2⟩).toAdd) (cm.comp ((continuous_inclusion l').subtype_mk _)) fun x y => by
    rw [← toAdd_mul, ← map_mul]; rfl
  refine ⟨l₁, ⟨hl, a, fun z w => ?_⟩, fun y i => (b ⟨y, lH i⟩).trans (toAdd_eq_zero.2 (km (show _ ∈ H from i)))⟩
  have i : z ∈ U := l' (by simpa using w 1 (one_mem _))
  exact (e ⟨z, i⟩).trans (V.transfer_on_core_eq_sum_conjugates (φ := MonoidHom.id U) Function.surjective_id (fun y => Iff.rfl) oN cm (fun y j => b ⟨y, j⟩) ⟨z, i⟩ w)
variable (Kq : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V], Subgroup V)
def CanonicalFreeQuotientProperties : Prop := AV fun p _ V _ _ => IsClosed (Kq p V : Set V) ∧ IsFreeProPQuotient p (Kq p V) ∧ ∀ (V' : Type) [Group V'] [TopologicalSpace V'] (e : V ≃ₜ* V'), ∀ y ∈ Kq p V, e y ∈ Kq p V'
def secondFreeQuotientProperty : Prop := AV fun p _ V _ _ => ∃ W₀ : OpenSubgroup V, ∀ W ≤ W₀.toSubgroup, IsOpen (W : Set V) → W.Normal → ∀ t : V →* Multiplicative ℤ_[p], IsUniversalNormHom ⊥ t → ∀ y ∈ Kq p W, t y = 1
variable {Kq}
theorem exists_layer_freeQuotient_killing_universalNorms (q1 : CanonicalFreeQuotientProperties Kq) (q2 : secondFreeQuotientProperty Kq) (cH : IsClosed (H : Set Y.Q)) (nH : H.Normal) (oU : IsOpen (U : Set Y.Q)) (le : H ≤ U) :
    ∃ V K : Subgroup Y.Q, V.Normal ∧ K.Normal ∧ IsOpen (V : Set Y.Q) ∧ IsClosed (K : Set Y.Q) ∧ K ≤ V ∧ V ≤ U ∧ IsFreeProPQuotient p (K.subgroupOf V) ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → C.IsUniversalNormForm H U l → ∀ y ∈ K, l y = 0 := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨s0, d⟩ := exists_finset_dense_subgroup_closure Y
  have := V.profinite_of_isClosed₃ (U.isClosed_of_isOpen oU)
  have cHU : IsClosed (H.subgroupOf U : Set U) := cH.preimage continuous_subtype_val
  have := V.profinite_quo (H.subgroupOf U) cHU
  have := V.profinite_t2Space (B := U ⧸ H.subgroupOf U)
  let φ : U →* U ⧸ H.subgroupOf U := QuotientGroup.mk' _
  have c : Continuous φ := QuotientGroup.continuous_mk
  have s : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have kf : ∀ y : U, φ y = 1 ↔ y.1 ∈ H := fun y => QuotientGroup.eq_one_iff y
  obtain ⟨tU, dU⟩ := V.fg_sub d oU
  obtain ⟨prB, sB, dB⟩ := V.proP_finitelyGenerated_of_surjective (V.pro_sub (proP_surfaceGroup Y) U) dU φ c s
  obtain ⟨W₀, w⟩ := q2 p _ sB prB dB
  obtain ⟨O₀, l₀, o₀, lH₀, e₀⟩ := V.exists_open_subgroup_preimage_of_isOpen (N := W₀.toSubgroup) c oU kf le W₀.isOpen
  obtain ⟨O₁, o₁, n₁, l₁⟩ := V.exists_open_normal_subset₂ o₀ O₀.one_mem
  have nV : (O₁ ⊔ H).Normal := Subgroup.sup_normal O₁ H
  have oV : IsOpen ((O₁ ⊔ H : Subgroup Y.Q) : Set Y.Q) := Subgroup.isOpen_mono le_sup_left o₁
  have lV₀ : O₁ ⊔ H ≤ O₀ := sup_le l₁ lH₀
  have lHV : H ≤ O₁ ⊔ H := le_sup_right
  generalize O₁ ⊔ H = Vv at nV oV lV₀ lHV
  have lVU := lV₀.trans l₀
  obtain ⟨N, oN, eN⟩ := V.exists_open_subgroup_image_of_le s c oU kf oV lHV
  have lNW : N ≤ W₀.toSubgroup := fun z hz => by
    obtain ⟨y, rfl⟩ := s z
    exact (e₀ y).1 (lV₀ ((eN y).2 hz))
  have nN : N.Normal := ⟨fun z hz g => by
    obtain ⟨y, rfl⟩ := s z
    obtain ⟨g, rfl⟩ := s g
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (eN _).1 (nV.conj_mem _ ((eN y).2 hz) _)⟩
  have := V.profinite_of_isClosed₃ (N.isClosed_of_isOpen oN)
  have := V.profinite_t2Space (B := N)
  have := V.profinite_of_isClosed₃ (Vv.isClosed_of_isOpen oV)
  obtain ⟨a1, a3, a6⟩ := V.property_of_open_subgroup q1 prB dB oN
  let ψ : Vv →* N := (φ.comp (Subgroup.inclusion lVU)).codRestrict N fun y => (eN _).1 y.2
  have cψ : Continuous ψ := (c.comp (continuous_inclusion lVU)).subtype_mk _
  have sψ : Function.Surjective ψ := fun ⟨z, hz⟩ => by
    obtain ⟨y, rfl⟩ := s z
    exact ⟨⟨y, (eN y).2 hz⟩, rfl⟩
  have kψ : ∀ y : Vv, ψ y = 1 ↔ y.1 ∈ H := fun y => Subtype.ext_iff.trans (kf (Subgroup.inclusion lVU y))
  have hK : ∀ y : Vv, y.1 ∈ ((Kq p N).comap ψ).map Vv.subtype ↔ ψ y ∈ Kq p N := fun _ => Subgroup.mem_map_iff_mem Subtype.val_injective
  have lK : ((Kq p N).comap ψ).map Vv.subtype ≤ Vv := Subgroup.map_subtype_le _
  refine ⟨Vv, ((Kq p N).comap ψ).map Vv.subtype, nV, ⟨fun y hy q => ?_⟩, oV, (Vv.isClosed_of_isOpen oV).isClosedEmbedding_subtypeVal.isClosedMap _ (a1.preimage cψ), lK, lVU, ?_, fun l hl nm y hy => ?_⟩
  · let r : Vv →* Vv := ((MulAut.conj q).toMonoidHom.comp Vv.subtype).codRestrict Vv fun y => nV.conj_mem _ y.2 q
    have cr : Continuous r := ((hasMultiplier_conj_one q).1.comp continuous_subtype_val).subtype_mk _
    obtain ⟨t, ct, ht⟩ := V.exists_continuous_factor_of_ker_le₂ ψ cψ sψ (ψ.comp r) (cψ.comp cr) fun y m => (kψ _).2 (nH.conj_mem _ ((kψ y).1 m) q)
    let e := MulEquiv.ofBijective t ⟨(injective_iff_map_eq_one t).2 (sψ.forall.2 fun y m => (kψ y).2 (by
        have := nH.conj_mem _ ((kψ (r y)).1 ((ht y).symm.trans m)) q⁻¹
        simpa [r, mul_assoc] using this)),
      sψ.forall.2 fun y => ⟨ψ ⟨q⁻¹ * y * q, by simpa using nV.conj_mem _ y.2 q⁻¹⟩, (ht _).trans (congrArg ψ (Subtype.ext (by simp [r, mul_assoc])))⟩⟩
    exact (hK (r ⟨y, lK hy⟩)).2 ((ht ⟨y, lK hy⟩).subst (motive := (· ∈ Kq p N)) (a6 _ ⟨e, ct, ct.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)⟩ _ ((hK ⟨y, lK hy⟩).1 hy)))
  · rw [show (((Kq p N).comap ψ).map Vv.subtype).subgroupOf Vv = (Kq p N).comap ψ from Subgroup.ext fun y => hK y]
    exact freeQuotient_comap_of_surjective ψ cψ sψ a3
  · obtain ⟨l', ⟨-, -, b⟩, z⟩ := nm U le_rfl oU le
    have zH : ∀ y ∈ H, l y = 0 := fun y m => (b y fun x i => mul_mem (mul_mem (inv_mem i) (le m)) i).trans (finsum_eq_zero_of_forall_eq_zero fun q => z _ (by simpa using nH.conj_mem _ m (q.out : Y.Q)⁻¹))
    obtain ⟨t, -, ht⟩ := V.exists_continuous_factor_of_ker_le₂ φ c s (.mk' (fun y => ofAdd (l y)) fun x y => hl.2.2 _ x.2 _ y.2) (hl.1.comp continuous_subtype_val) fun y m => zH _ ((kf y).1 m)
    have ht' : ∀ y : U, l y = (t (φ y)).toAdd := fun y => (congrArg toAdd (ht y)).symm
    have un := (V.nm_iff_universalNorm_bot s c oU kf le hl ht').1 nm
    exact (ht' ⟨y, lVU (lK hy)⟩).trans (toAdd_eq_zero.2 (w N lNW oN nN t un _ ((hK ⟨y, lK hy⟩).1 hy)))
end ProPGrothendieck.SO.U
