import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.FreeQuotientDegreeTwo
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Norm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.TransferSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralizerNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Transfer.NormDivisibility

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {H U : Subgroup Y.Q} {Kq : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V], Subgroup V}
theorem exists_layer_norms_vanish (q1 : CanonicalFreeQuotientProperties Kq) (q2 : secondFreeQuotientProperty Kq) (cH : IsClosed (H : Set Y.Q)) (nH : H.Normal) (oU : IsOpen (U : Set Y.Q)) (le : H ≤ U) :
    ∃ V K : Subgroup Y.Q, V.Normal ∧ K.Normal ∧ IsOpen (V : Set Y.Q) ∧ IsClosed (K : Set Y.Q) ∧ K ≤ V ∧ V ≤ U ∧ H ≤ K ∧ IsFreeProPQuotient p (K.subgroupOf V) ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → C.IsUniversalNormForm H U l → ∀ y ∈ K, l y = 0 := by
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
  refine ⟨Vv, ((Kq p N).comap ψ).map Vv.subtype, nV, ⟨fun y hy q => ?_⟩, oV, (Vv.isClosed_of_isOpen oV).isClosedEmbedding_subtypeVal.isClosedMap _ (a1.preimage cψ), lK, lVU, fun y m => (hK ⟨y, lHV m⟩).2 ((kψ ⟨y, lHV m⟩).2 m ▸ one_mem _), ?_, fun l hl nm y hy => ?_⟩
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
theorem continuous_toZMod₄ : Continuous (PadicInt.toZMod (p := p)) := continuous_of_continuousAt_zero _ (Filter.tendsto_def.2 fun s m => Filter.mem_of_superset ((IsLocalRing.isOpen_maximalIdeal ℤ_[p]).mem_nhds (zero_mem _)) fun a o => by
  rw [Set.mem_preimage, show PadicInt.toZMod a = _ from PadicInt.ker_toZMod.ge o]; simpa using m)
theorem transfer_toAdd_eq_of_corestriction {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] {φ : U →* B} (s : Function.Surjective φ) {N W : Subgroup Y.Q} {N' : Subgroup B} [N'.FiniteIndex] (e : ∀ y : U, y.1 ∈ N ↔ φ y ∈ N') (o : IsOpen (N' : Set B)) (cW : IsOpenCharacteristicSubgroup W) (le : W ≤ N)
    {m : N' →* Multiplicative ℤ_[p]} (c : Continuous m) {l l' : Y.Q → ℤ_[p]} (h : ∀ (y : U) a, l' y = (m ⟨φ y, a⟩).toAdd) (co : SO.C.IsNormOfForm U N l l') (y : U) : (m.transfer (φ y)).toAdd = l y := by
  have := normal_of_Cr cW
  have := W.quotient_finite_of_isOpen cW.1
  have k : ∀ x ∈ U, x⁻¹ * (y ^ W.index).1 * x ∈ N := fun x _ => le (‹W.Normal›.conj_mem' _ (W.pow_index_mem _) x)
  refine nsmul_right_injective W.index_ne_zero_of_finite ?_
  simp only
  rw [← toAdd_pow, ← map_pow, ← map_pow, V.transfer_on_core_eq_sum_conjugates s e o c h _ k, ← co.2.2 _ k, ← u_n co.1 y.2]; rfl
theorem nestedLayerNormStatement_of_virtuallyFreeTransfers (t1 : SO.U.T1) (hz : VirtuallyFreeTransfers) : NestedLayerNormStatement := by
  rintro p hp Y D hD vu X U V O l l' m y ⟨tw, td⟩ cU cV cO lOV lVU co nz nd
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  have nO := normal_of_Cr cO
  obtain ⟨tA, -, -⟩ := SO.U.t0_of p Y X O tw cO.1
  obtain ⟨F, K, nF, nK, oF, cK, lKF, lFO, lHK, fq, kl⟩ := exists_layer_norms_vanish (Kq := fun p _ G _ _ => SO.V.DetectingSubgroupsIntersection p G) (fun p _ G _ _ _ s a b => let z := SO.V.q1_holds p G s a b; ⟨z.1, z.2.2.1, z.2.2.2.2.2⟩) SO.V.q2_holds (H := FrattiniTowerIntersection X O)
    (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun i => (FrattiniTowerStep X O i).isClosed_of_isOpen (tA i).1) ⟨fun y hy q => Subgroup.mem_iInf.2 fun i =>
      ((tA i).2.2.2 (MulAut.conj q) (hasMultiplier_conj_one q).1 (tw.2 _ ⟨q, rfl⟩) (Subgroup.Normal.map_conj_eq O q)).le ⟨y, Subgroup.mem_iInf.1 hy i, rfl⟩⟩ cO.1 (iInf_le (fun i => FrattiniTowerStep X O i) 0)
  have lKV := lKF.trans (lFO.trans lOV)
  have zK (y) (a : y ∈ K) : l' y = 0 := zC_injective ((Set.indicator_of_mem (lFO (lKF a)) (zC p ∘ l')).symm.trans (((Submodule.span_le (p := LinearMap.ker (LinearMap.proj y))).2 (by
    rintro _ ⟨f, u, w, rfl⟩; exact (congrArg _ (kl f u w y a)).trans (map_zero (zC p))) nz).trans (map_zero _).symm))
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨s0, d⟩ := exists_finset_dense_subgroup_closure Y
  have := SO.V.profinite_of_isClosed₃ (U.isClosed_of_isOpen cU.1)
  have := SO.V.profinite_quo (K.subgroupOf U) (cK.preimage continuous_subtype_val)
  have := SO.V.profinite_t2Space (B := U ⧸ K.subgroupOf U)
  obtain ⟨φ, c, s, kf⟩ : ∃ φ : U →* U ⧸ K.subgroupOf U, Continuous φ ∧ Function.Surjective φ ∧ ∀ y : U, φ y = 1 ↔ y.1 ∈ K := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _, fun y => QuotientGroup.eq_one_iff y⟩
  obtain ⟨tU, dU⟩ := SO.V.fg_sub d cU.1
  obtain ⟨pr, sB, dB⟩ := SO.V.proP_finitelyGenerated_of_surjective (SO.V.pro_sub (proP_surfaceGroup Y) U) dU φ c s
  have dn (A : Subgroup Y.Q) (n : A.Normal) (o : IsOpen (A : Set Y.Q)) (a : K ≤ A) (b : A ≤ U) : ∃ (N : Subgroup _) (ψ : A →* N), IsOpen (N : Set (U ⧸ K.subgroupOf U)) ∧ N.Normal ∧ (∀ y : U, y.1 ∈ A ↔ φ y ∈ N) ∧ Continuous ψ ∧ Function.Surjective ψ ∧
      ψ.ker = K.subgroupOf A ∧ ∀ y, (ψ y).1 = φ ⟨y, b y.2⟩ := by
    obtain ⟨N, oN, e⟩ := SO.V.exists_open_subgroup_image_of_le s c cU.1 kf o a
    exact ⟨N, (φ.comp (Subgroup.inclusion b)).codRestrict N fun y => (e _).1 y.2, oN, ⟨s.forall.2 fun y u => s.forall.2 fun g => by rw [← map_inv, ← map_mul, ← map_mul]; exact (e _).1 (n.conj_mem _ ((e y).2 u) _)⟩, e,
      (c.comp (continuous_inclusion b)).subtype_mk _, fun ⟨z, u⟩ => by obtain ⟨y, rfl⟩ := s z; exact ⟨⟨y, (e y).2 u⟩, rfl⟩, Subgroup.ext fun y => Subtype.ext_iff.trans (kf (Subgroup.inclusion b y)), fun _ => rfl⟩
  obtain ⟨F', ψ, oF', nF', -, c1, s1, k1, -⟩ := dn F nF oF lKF (lFO.trans (lOV.trans lVU))
  obtain ⟨V', χ, oV', nV', eV, c2, s2, k2, e2⟩ := dn V (normal_of_Cr cV) cV.1 lKV lVU
  have := SO.V.profinite_of_isClosed₃ (F.isClosed_of_isOpen oF)
  have := SO.V.profinite_of_isClosed₃ (V.isClosed_of_isOpen cV.1)
  have := SO.V.finiteIndex_of_isOpen_subgroup oV'
  obtain ⟨t, ct, ht⟩ := SO.V.exists_continuous_factor_of_ker_le₂ χ c2 s2 (.mk' (fun y => ofAdd (l' y)) fun x y => co.2.1.2.2 _ x.2 _ y.2) (co.2.1.1.comp continuous_subtype_val) fun y a => zK _ (k2.le a)
  have yU : y ∈ U := by_contra fun o => nd (co.1.2.1 y o ▸ dvd_zero _)
  have := mt (hz p _ sB pr dB F' oF' nF' (SO.V.freeQuotient_bot_of_dense_in_ker ψ c1 s1 k1.ge (k1 ▸ subset_closure) fq) V' t m nV' oV' ct) fun o => nd (transfer_toAdd_eq_of_corestriction s eV oV' cV le_rfl ct (fun y a =>
    (congrArg toAdd (ht ⟨y, (eV y).2 a⟩)).symm.trans (congrArg (fun z => (t z).toAdd) (Subtype.ext (e2 _)))) co ⟨y, yU⟩ ▸ o (φ ⟨y, yU⟩))
  push Not at this
  obtain ⟨N', l1, _, g, ix, cg, z, hz⟩ := this
  obtain ⟨z, rfl⟩ := s z
  have oN' := Subgroup.isOpen_mono l1 oV'
  obtain ⟨N, lNU, oN, lKN, eN⟩ := SO.V.exists_open_subgroup_preimage_of_isOpen c cU.1 kf (lKV.trans lVU) oN'
  have lVN : V ≤ N := fun x a => (eN ⟨x, lVU a⟩).2 (l1 ((eV _).1 a))
  obtain ⟨G, hG, eG⟩ := exists_extension_of_additive_on_open oN (fun x => (g ⟨φ ⟨x, lNU x.2⟩, (eN _).1 x.2⟩).toAdd) (cg.comp ((c.comp (continuous_inclusion lNU)).subtype_mk _)) fun a b => by
    rw [← toAdd_mul, ← map_mul]; exact congrArg (fun z => (g z).toAdd) (Subtype.ext (map_mul φ ⟨a, _⟩ ⟨b, _⟩))
  obtain ⟨w, wN, rfl⟩ := ((hI N oN).1 G).1 hG
  rw [transfer_toAdd_eq_of_corestriction s eN oN' cV lVN cg (fun y a => eG ⟨y, (eN y).2 a⟩) ((hI U cU.1).2.2.2.1 N lNU oN w wN), (hI U cU.1).2.1, dvd_neg] at hz
  have hf := u_ho hI cU.1 z.2
  refine ⟨N, lVN, ?_, lNU, w, Subgroup.subset_closure ⟨wN, fun k mk => ?_⟩, PadicInt.toZMod ∘ I U z, ⟨continuous_toZMod₄.comp hf.1, fun x a => by simp [hf.2.1 x a], fun x a y b => by simp [hf.2.2 x a y b]⟩, fun o => hz ?_⟩
  · rw [← Subgroup.relIndex_subgroupOf lNU, show V.subgroupOf U = V'.comap φ from Subgroup.ext eV, show N.subgroupOf U = N'.comap φ from Subgroup.ext eN, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective s]
    exact ix.le
  · have ck := (hD k mk).2.1
    obtain ⟨n, n0, q, mq, u⟩ := t1 p Y X O k tw cO.1 ck (fun a b => vu a (Subgroup.zpowers_le.2 mk b)) (td k mk).1 (td k mk).2
    have := normal_of_Cr cV
    obtain ⟨r, r0, r1, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cV (continuous_coe_pow ck n))
    have ke : IsOpenInvariant ((k ^ n) ^ r) N := ⟨oN, fun z => by rw [← mul_inv_cancel_left z (((k ^ n) ^ r) z), N.mul_mem_cancel_right (lVN (r1 z))]⟩
    have lON := lOV.trans lVN
    have f1 (x) (a : x ∈ O) : I N w ((k ^ n) x) = I N w x := by
      have b := nO.conj_mem' x a q
      have e := lHK (((u _ rfl).1.2 _).2 b)
      rw [show (k ^ n * MulAut.conj q) (q⁻¹ * x * q) = (k ^ n) x by simp [mul_assoc]] at e
      rw [← inv_mul_cancel_right ((k ^ n) x) (q⁻¹ * x * q), hG.2.2 _ (lKN e) _ (lON b), (eG ⟨_, lKN e⟩).trans (congrArg (fun z => (g z).toAdd) (Subtype.ext (a2 := (1 : N')) ((kf ⟨_, lNU (lKN e)⟩).2 e))), ← congrFun (form_comp_conj hG (lON (inv_mem mq))) x]
      simp
    have f2 (i : ℕ) : ∀ x ∈ O, I N w (((k ^ n) ^ i) x) = I N w x := i.rec (fun _ _ => rfl) fun i h x a => by rw [pow_succ, MulAut.mul_apply, h _ (cO.2 _ (continuous_coe_pow ck n) x a), f1 x a]
    rw [← pow_mul] at ke
    refine ⟨n * r, mul_ne_zero n0 r0, le_antisymm (by rintro _ ⟨x, a, rfl⟩; exact (ke.2 x).2 a) fun x a => ⟨_, (ke.inv.2 x).2 a, (k ^ (n * r)).apply_symm_apply x⟩, form_fixed_of_pairs_zero_with_moved hI cO.1 (by simpa using hasMultiplier_pow (hD k mk).2 (n * r)) ke fun x a b => ?_⟩
    rw [(hI N oN).2.1, neg_eq_zero, ← add_left_inj (I N w x), ← hG.2.2 _ (mul_mem ((ke.2 x).2 b) (inv_mem b)) _ b, inv_mul_cancel_right, pow_mul, f2 r x a, zero_add]
  · rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
theorem virtuallyFreeTransfers_holds : VirtuallyFreeTransfers := fun p _ B _ _ _ s a b F o n f V _ t m u v c h => prime_pow_dvd_transfer p B s a b F o n f V m v u (fun N _ c l => h N l c) t c
end ProPGrothendieck.SO.A
