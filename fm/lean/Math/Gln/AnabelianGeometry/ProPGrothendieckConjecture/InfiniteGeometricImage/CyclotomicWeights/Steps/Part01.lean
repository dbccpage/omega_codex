import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer ProPGrothendieck.VirtuallySolubleAction
theorem g1_lim {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} [D.Normal] {n} {μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (h : IsOuterHomologyQuotient D μ) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : Tendsto (fun k : ℕ => μ e ^ p ^ k) atTop (𝓝 1) :=
  (tendsto_iff_ultrafilter _ _ _).2 fun u l => by
    obtain ⟨c, P, f, -, sp, h⟩ := h
    have := P.isNormal'
    obtain ⟨x, -, a⟩ := isCompact_univ.ultrafilter_le_nhds (u.map fun i => e ^ p ^ i) (by simp)
    have t : Tendsto (fun i => e ^ p ^ i) u (𝓝 x) := a
    have k : Z.κ x = 1 := MulEquiv.ext fun y => tendsto_nhds_unique ((((F.k_con Z).comp (.prodMk_left y)).tendsto x).comp t) (((tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s y).mono_left l).congr fun i => by simp)
    have := (c.tendsto x).comp t
    rw [show μ x = 1 from toLin'.injective (LinearMap.ext_on sp (by
      rintro _ ⟨d, m, rfl⟩
      have m' : x * d * x⁻¹ * d⁻¹ ∈ D ⊓ P.toSubgroup := mul_mem (Subgroup.Normal.conj_mem inferInstance d m x) (inv_mem m)
      have e := (h _ m').1 d m
      rw [inv_mul_cancel_right, (h d m).2.1, (h _ m').2.2 (by rw [map_mul Z.κ, map_mul Z.κ, map_mul Z.κ, map_inv Z.κ, map_inv Z.κ, k, one_mul, inv_one, mul_one, mul_inv_cancel]; exact one_mem _), zero_add] at e
      simpa using e))] at this
    exact this.congr fun i => map_pow μ e _
theorem g1_pt {k : Type} [Field k] [CharZero k] {T : Set k} (c : Cardinal.mk k ≤ Cardinal.continuum) (h : AlgebraicIndependent ℚ ((↑) : T → k)) : IsFiniteOverPurelyTranscendental₂ (adjoin ℚ T) := by
  have e : (adjoin ℚ T).val '' ((↑) ⁻¹' T) = T := Set.image_preimage_eq_of_subset fun x m => ⟨⟨x, subset_adjoin _ _ m⟩, rfl⟩
  have := h.comp (fun x : (Subtype.val ⁻¹' T : Set (adjoin ℚ T)) => (⟨x.1.1, x.2⟩ : T)) fun _ _ e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
  refine ⟨(Cardinal.mk_subtype_le _).trans c, Subtype.val ⁻¹' T, .of_comp (adjoin ℚ T).val this, ?_⟩
  rw [show adjoin ℚ ((↑) ⁻¹' T : Set (adjoin ℚ T)) = ⊤ from map_injective (adjoin ℚ T).val ((adjoin_map _ _ _).trans ((congrArg _ e).trans (lift_top ℚ _).symm))]
  exact .of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩
theorem g1_b (lg : ∀ (p : ℕ) [Fact p.Prime], ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u) (ff : InvariantFormsVanish) (nn : NN) (sg : RepresentationFamilyStatement) {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
    {K Ω E C : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {A : Finset Ω} [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] [Group E] [Group C] [TopologicalSpace C] [MeasureValuedCocycles.Pf C] (pt : IsFiniteOverPurelyTranscendental₂ K) (td : Algebra.trdeg K Ω = 1)
    {L : C →* MulAut Y.Q} {J : Y.Q →* C} {η : C →* ℤ_[p]ˣ} {U : OpenSubgroup C} (tor : ∀ u : ℤ_[p]ˣ, IsOfFinOrder u → u ^ (p - 1) = 1) (li : Function.Injective L) (LJ : ∀ q, L (J q) = MulAut.conj q) (cJ : Continuous J) (cη : Continuous η)
    (hη : ∀ u v, SingleIrreducibleLayer.MapActsOnSecondHomologyBy p Y.a Y.b (L u) v ↔ η u = v) (iJ : Function.Injective J) (hU : ∀ q, ∀ u ∈ U, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (L (J q * u))) (δ : E →* C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (cΔ : IsClosed (Set.range δ)) (dj : ∀ q, (J q, 1) ∈ δ.range)
    (N : Subgroup _) (c0 : IsClosed (N : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)))) (nN : ∀ x, x ∈ N ↔ ∀ d ∈ δ.range, x * d * x⁻¹ ∈ δ.range) (χ : _ →* ℤ_[p]ˣ) (eχ : χ = (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ Ω))
    (X : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) (eX : X = (η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).eqLocus (χ.comp (.snd C _))) (o1 : IsOpen ((N ⊓ X).map (.snd C _) : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) (ge : δ.range.map (.snd C _) = Ge _)
    (ie : ∀ d ∈ δ.range, IsInertiaAtClosedPoint A d.2 → ∃ q, J q = d.1) (χ1 : ∀ e, χ (δ e).2 = 1) {G} (rg : G = δ.range.map (L.comp (.fst C _))) : ∃ (Z : Ac Y) (D : Subgroup Z.E) (χ : _), IsCyclotomicWeightSubgroup D χ ∧ D.map Z.κ ≤ G ∧ (D.map Z.κ).relIndex G ≠ 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have : MeasureValuedCocycles.Pf (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) := {}
  have cχ : Continuous χ := eχ ▸ cyclotomicCharacter.continuous p _ Ω
  have mX : ∀ x, x ∈ X ↔ η x.1 = χ x.2 := fun x => eX ▸ .rfl
  have cX : IsClosed (X : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := eX ▸ isClosed_eq (cη.comp continuous_fst) (cχ.comp continuous_snd)
  have dN : δ.range ≤ N := fun x u => (nN x).2 fun d m => mul_mem (mul_mem u m) (inv_mem u)
  have ηJ : ∀ q, η (J q) = 1 := fun q => (hη _ _).1 fun l m _ _ => by simp [LJ, om]
  have mi : ∀ {B : Type} [Group B] (f : C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) →* B) {H H' : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))}, H.relIndex H' ≠ 0 → (H.map f).relIndex (H'.map f) ≠ 0 := fun f _ _ i z =>
    i (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map f _) ((Subgroup.relIndex_comap _ f _).trans z))
  have ov : ∀ H ≤ N, IsOpen (H.map (.snd C _) : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) → H.relIndex δ.range ≠ 0 → HasOpenGeometricImage A ((MonoidHom.snd C _).comp H.subtype) (δ.range.subgroupOf H) := fun H l o i =>
    ⟨continuous_snd.comp continuous_subtype_val, by rwa [MonoidHom.range_comp, Subgroup.range_subtype], cΔ.preimage continuous_subtype_val, ⟨fun d m x => (nN _).1 (l x.2) _ m⟩, by
      rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, ← ge]; exact ⟨Subgroup.map_mono inf_le_left, mi _ (by rwa [Subgroup.inf_relIndex_left])⟩⟩
  have pf : ∀ H : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)), IsClosed (H : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) → MeasureValuedCocycles.Pf H := fun H c => have := isCompact_iff_compactSpace.1 c.isCompact; {}
  have fin : ∀ e, η (δ e).1 ^ (p - 1) = 1 := fun e => tor _ (by_contra fun z => by
    obtain ⟨l, cl, hl⟩ := lg p
    have := pf N c0
    refine one_ne_zero (ff p K Ω N A _ _ Y.odd pt td (ov N le_rfl (Subgroup.isOpen_mono (Subgroup.map_mono inf_le_left) o1) (by simp [Subgroup.relIndex_eq_one.2 dN])) 1 1 ⟨continuous_const, ⟨⊤, inferInstanceAs (⊤ : Subgroup N).Normal⟩,
      fun x _ => (l (η x.1.1)).toAdd, (continuous_pi fun _ => continuous_subtype_val.comp (cl.comp (cη.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn, ?_,
      fun d m => ⟨fun _ _ => funext fun _ => by simp, fun _ => funext fun _ => by simp, fun t => funext fun _ => (ie _ m.1 t).elim fun q u => by simp [show η d.1.1 = 1 from (congrArg η u).symm.trans (ηJ q)]⟩⟩ (.of_forall fun _ => rfl))
    refine eq_top_iff.2 fun v _ => ?_
    have n : ((l (η (δ e).1)).toAdd : ℚ_[p]) ≠ 0 := fun t => z ((hl _).1 (Subtype.ext t))
    rw [show v = (v 0 / _) • fun _ => ((l (η (δ e).1)).toAdd : ℚ_[p]) from funext fun i => by rw [Subsingleton.elim i 0]; exact (div_mul_cancel₀ _ n).symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨δ e, dN ⟨e, rfl⟩⟩, ⟨⟨e, rfl⟩, trivial⟩, rfl⟩))
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  have : J.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, JL e q⟩⟩
  let V := (J.range ⊔ U.toSubgroup).comap (MonoidHom.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))
  have oV : IsOpen (V : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := (Subgroup.isOpen_mono le_sup_right U.isOpen).preimage continuous_fst
  have iV : ∀ H, V.relIndex H ≠ 0 := fun H z => have := V.quotient_finite_of_isOpen oV; V.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z)
  have cH : IsClosed ((N ⊓ X ⊓ V :) : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := (c0.inter cX).inter (V.isClosed_of_isOpen oV)
  have iH : (N ⊓ X ⊓ V).relIndex δ.range ≠ 0 := Subgroup.relIndex_inf_ne_zero (fun z => by
    have : NeZero (p - 1) := ⟨by have := hp.out.two_le; omega⟩
    rw [← Subgroup.index_comap] at z
    have := Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le (H := ((η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).comp δ).ker) fun e m => by exact ⟨dN ⟨e, rfl⟩, (mX _).2 (Eq.trans m (χ1 e).symm)⟩)
    rw [Subgroup.index_ker] at this
    exact Nat.card_ne_zero.2 ⟨inferInstance, .of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity (p - 1) ℤ_[p]) (by rintro _ ⟨e, rfl⟩; exact fin e))⟩ this) (iV _)
  have o := ov _ (inf_le_left.trans inf_le_left) (by
    have := Subgroup.quotient_finite_of_isOpen _ o1
    have : ((N ⊓ X ⊓ V).map (.snd C _)).FiniteIndex := ⟨by
      rw [← Subgroup.relIndex_top_right]
      exact Subgroup.relIndex_ne_zero_trans (mi _ (by rw [Subgroup.inf_relIndex_left]; exact iV _)) (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (cH.isCompact.image continuous_snd).isClosed) iH
  have := pf _ cH
  let Z : Ac Y := { E := ↥(N ⊓ X ⊓ V), j := (J.prod 1).codRestrict _ fun q => ⟨⟨dN (dj q), (mX _).2 ((ηJ q).trans (map_one χ).symm)⟩, Subgroup.mem_sup_left ⟨q, rfl⟩⟩, κ := (L.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).comp (Subgroup.subtype _), pr := 1
                    con := ⟨(cJ.prodMk continuous_const).subtype_mk _, fun _ _ e => iJ (congrArg (·.1.1) e), continuous_const⟩, inn := fun e q => ⟨Subtype.ext (Prod.ext (JL _ _) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)), rfl⟩ }
  have bm : ∀ {n μ}, IsOuterHomologyQuotient (n := n) (Z := Z) (δ.range.subgroupOf _) μ → IsCoverHomologyQuotient A ((MonoidHom.snd C _).comp (Subgroup.subtype _)) (δ.range.subgroupOf _) μ := fun ⟨c, P, f, u, v, w⟩ =>
    ⟨c, P, f, u, v, fun d m => ⟨(w d m).1, (w d m).2.1, fun t => (w d m).2.2 ((ie _ m.1 t).imp fun q e => (LJ q).symm.trans (congrArg L e))⟩⟩
  have sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e => by
    obtain ⟨_, ⟨q, rfl⟩, u, m, t⟩ := Subgroup.mem_sup_of_normal_left.1 e.2.2
    exact (congrArg L t ▸ hU q u m :)
  have := o.2.2.2.1
  clear eX
  subst eχ
  refine ⟨Z, δ.range.subgroupOf _, ((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ Ω)).comp ((MonoidHom.snd C _).comp (Subgroup.subtype _)), ⟨o.2.2.1, this, by rintro _ ⟨q, rfl⟩; exact dj q, fun d ⟨e, t⟩ => (congrArg _ (congrArg Prod.snd t)).symm.trans (χ1 e),
    cχ.comp o.1, fun e => ⟨sm e, (sm e).1, (hη _ _).2 ((mX _).1 e.2.1.2)⟩, fun n μ h => ⟨ff p K Ω _ A _ _ Y.odd pt td o n μ (bm h), nn p K Ω _ A _ _ Y.odd pt td o n μ (bm h)⟩,
    fun n μ P h => sg p K Ω _ A _ _ Y.odd pt td o n μ P fun i => ⟨bm (h i).1, fun e => g1_lim (h i).1 (sm e), (h i).2⟩⟩, ?_⟩
  rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, rg]
  exact ⟨Subgroup.map_mono inf_le_left, mi _ (by rwa [Subgroup.inf_relIndex_left])⟩
theorem g1_of (au : S.CompactAutomorphismMultiplier) (lg : ∀ (p : ℕ) [Fact p.Prime], ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u) (ff : InvariantFormsVanish) (nn : NN) (sg : RepresentationFamilyStatement) : S.G1 := by
  rintro p hp Y k _ _ _ T ck tb Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu φ κ hκ d1 ⟨S, ar⟩
  let K := adjoin ℚ T
  have pt : IsFiniteOverPurelyTranscendental₂ K := g1_pt ck tb.1
  have : Algebra.IsAlgebraic K k := by have := tb.isAlgebraic_field; rwa [Subtype.range_coe] at this
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := f1_alg (K := K) (k := k) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have td : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K k, trdeg_eq_zero, zero_add, ← re_deg (adjoin k (A : Set Ω)), d1]
  have : MeasureValuedCocycles.Pf (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) := {}
  obtain ⟨r, r3⟩ := re_res (k := K) (L := k) (A : Set Ω)
  obtain ⟨tor, C, _, _, _, L, J, η, U, li, lift, LJ, cJ, cη, hη, into, iJ, hU⟩ := au p Y
  have kc := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding (j := j.comp φ.toMonoidHom) (hj.comp φ.continuous_toFun) (ij.comp φ.injective) hκ
  choose a ha using fun e => lift (κ e) (kc.comp (.prodMk_right e))
  let δ := (MonoidHom.mk' a fun x y => li (by simp [ha])).prod (r.toMonoidHom.comp π)
  have ca : Continuous a := into E a fun x => by simp only [ha]; exact kc.comp (.prodMk_left x)
  have cΔ : IsClosed (δ.range : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := (isCompact_range (ca.prodMk (r.continuous.comp hπ))).isClosed
  have kj : ∀ q, κ (j (φ q)) = MulAut.conj q := fun q => MulEquiv.ext fun y => φ.injective (ij (by rw [hκ]; simp))
  have dj : ∀ q, δ (j (φ q)) = (J q, 1) := fun q => Prod.ext (li ((ha _).trans ((kj q).trans (LJ q).symm))) ((congrArg r (hk.ge ⟨_, rfl⟩)).trans (map_one r))
  have c0 : IsClosed {x | ∀ d ∈ δ.range, x * d * x⁻¹ ∈ δ.range} := by
    simp only [Set.ofPred_forall]; exact isClosed_biInter fun d _ => cΔ.preimage (by fun_prop)
  let N₀ : Submonoid (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := ⟨⟨{x | ∀ d ∈ δ.range, x * d * x⁻¹ ∈ δ.range}, fun u v d m => by simpa only [_root_.mul_inv_rev, mul_assoc] using u _ (v d m)⟩, fun d m => by simpa only [one_mul, inv_one, mul_one] using m⟩
  let N : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := ⟨N₀, fun {x} u => closure_minimal (by rintro _ ⟨n, rfl⟩; exact pow_mem (S := N₀) u n) c0 ((closure_range_zpow_eq_pow x).le (subset_closure ⟨-1, zpow_neg_one x⟩))⟩
  let χ : (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) →* ℤ_[p]ˣ := (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ Ω)
  let X : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := (η.comp (.fst C (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))).eqLocus (χ.comp (.snd C _))
  have o1 : IsOpen ((N ⊓ X).map (.snd C _) : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := Subgroup.isOpen_of_mem_nhds (g := 1) _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun s m => by
    obtain ⟨c, u, v, w⟩ := ar s.toRingEquiv m fun z o => (s.restrictScalars K).commutes ⟨z, o⟩
    obtain ⟨x, hx⟩ := lift (MulAut.congr φ.toMulEquiv.symm c) (φ.continuous_invFun.comp (u.comp φ.continuous_toFun))
    have e : ∀ y, φ (L x y) = c (φ y) := fun y => by rw [hx]; exact φ.apply_symm_apply _
    refine ⟨(x, s), ⟨?_, (hη _ _).1 fun l l' b b' => ?_⟩, rfl⟩
    · rintro _ ⟨g, rfl⟩
      refine (w g).imp fun g' t => eq_mul_inv_of_mul_eq (Prod.ext (li (MulEquiv.ext fun y => φ.injective (ij ?_))) (AlgEquiv.ext fun z => (r3 _ _).trans ((t.1 z).trans (congrArg s (r3 _ _).symm))))
      change j (φ (L (a g' * x) y)) = j (φ (L (x * a g) y))
      rw [map_mul, map_mul, ha, ha, MulAut.mul_apply, MulAut.mul_apply, hκ, e, e, t.2 _ _ (hκ g y)]
    · have := v (l.comp φ.symm.toMonoidHom) (l'.comp φ.symm.toMonoidHom) (b.comp φ.continuous_invFun) (b'.comp φ.continuous_invFun)
      simp only [om, Function.comp, MonoidHom.comp_apply, ← e, show ∀ y, φ.symm.toMonoidHom (φ y) = y from φ.symm_apply_apply] at this
      exact this⟩)
  have fx : ∀ e c, r (π e) (algebraMap k Ω c) = algebraMap k Ω c := fun e c => (r3 _ _).trans (((π e).restrictScalars k).commutes c)
  have ge : δ.range.map (.snd C _) = Ge _ := le_antisymm (by rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩; exact (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => (f1_cst (k := k) x o).elim fun c t => t ▸ fx e c) fun s m => by
    obtain ⟨t, ht⟩ := re_up (L := k) _ s fun x => (mem_Ge_iff_fixes_algebraic _ _).1 m _ (f1_int x).isAlgebraic
    obtain ⟨e, rfl⟩ := ho t
    exact ⟨_, ⟨e, rfl⟩, AlgEquiv.ext fun z => (r3 _ _).trans (ht z)⟩
  have ie : ∀ d ∈ δ.range, IsInertiaAtClosedPoint A d.2 → ∃ q, J q = d.1 := by
    rintro _ ⟨e, rfl⟩ ⟨m, hm, h⟩
    obtain ⟨m', m1, m2⟩ := exists_maximal_sub_mem_of_ne_top (fun z => (mem_integralClosure_adjoin_iff (K := K) (k := k) (A : Set Ω) z).2) _ m hm.ne_top h
    obtain ⟨x, u, w⟩ := hu m' m1 (π e) fun y z t => m2 y z (t.trans (r3 _ _).symm)
    obtain ⟨q, t⟩ := hk.le (show π (e * x⁻¹) = 1 by simp [u])
    obtain ⟨q, rfl⟩ := φ.surjective q
    exact ⟨q, li (by rw [LJ, ← kj, t, map_mul, map_inv, show κ x = 1 from MulEquiv.ext fun y => φ.injective (ij (by rw [hκ, w]; simp)), inv_one, mul_one]; exact (ha e).symm)⟩
  have χ1 : ∀ e, χ (δ e).2 = 1 := fun e => (CurvesBelowTowersStatements.chi_eq p (algebraMap k Ω) 1 (r (π e)).toRingEquiv fun c => (fx e c).symm).trans (map_one _)
  exact g1_b lg ff nn sg pt td tor li LJ cJ cη hη iJ hU δ cΔ (fun q => ⟨_, dj q⟩) N c0 (fun _ => .rfl) χ rfl X rfl o1 ge ie χ1 (by rw [MonoidHom.map_range]; exact congrArg _ (MonoidHom.ext fun e => (ha e).symm))
end ProPGrothendieck.SO.S
