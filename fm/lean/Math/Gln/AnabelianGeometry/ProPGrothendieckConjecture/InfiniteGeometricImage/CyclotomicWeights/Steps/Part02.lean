import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleInduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.ConstantField

noncomputable section
namespace ProPGrothendieck.SO.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer Cardinal
theorem trdeg_le_one_of_isAlgebraic_adjoin {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] {v : Ω} (h : ∀ x, IsAlgebraic k⟮v⟯ (algebraMap L Ω x)) : Algebra.trdeg k Ω ≤ 1 := by
  have : Algebra.IsAlgebraic (algebraicClosure k⟮v⟯ Ω) Ω := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := L) z).ringHom_of_comp_eq ((algebraMap L Ω).codRestrict (algebraicClosure k⟮v⟯ Ω) fun x => mem_algebraicClosure_iff.2 (h x)) (RingHom.id Ω) (RingHom.injective _) rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k {v}) Ω := isAlgebraic_adjoin_iff_top.1 (Algebra.IsAlgebraic.trans k⟮v⟯ (algebraicClosure k⟮v⟯ Ω) Ω)
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k (A := Ω) {v}
theorem weightSubgroupForOpenImage_succ (g1 : S.G1) (n : ℕ) (ih : S.WeightSubgroupForOpenImage fun c => c ≠ 0 ∧ c ≤ n) : S.WeightSubgroupForOpenImage fun c => c ≠ 0 ∧ c ≤ (n + 1 : ℕ) := by
  intro p _ Y k _ _ _ T ck tb Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj hi hπ ho hk hu φ κ hκ ⟨h0, d⟩ ar
  by_cases h1 : Algebra.trdeg k F = 1
  · exact g1 p Y k T ck tb Ω Q E F A R j π hF hR hj hi hπ ho hk hu φ κ hκ h1 ar
  subst hF hR
  have h2 := two_le_iff_one_lt.2 (lt_of_le_of_ne (Cardinal.one_le_iff_ne_zero.2 h0) (Ne.symm h1))
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero (adjoin k (A : Set Ω))
  have kc := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding (j := j.comp φ.toMonoidHom) (hj.comp φ.continuous_toFun) (hi.comp φ.injective) hκ
  have kj : ∀ q, κ (j (φ q)) = MulAut.conj q := fun q => MulEquiv.ext fun y => φ.injective (hi (by rw [hκ]; simp))
  let N := κ.ker.map π
  have : N.Normal := .map inferInstance _ ho
  have : MeasureValuedCocycles.Pf (Ω ≃ₐ[adjoin k (A : Set Ω)] Ω) := {}
  obtain ⟨B, _, _, _, ν, -, hν⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq N inferInstance ((IsClosed.isCompact (s := (κ.ker : Set E)) (by
    simp only [show (κ.ker : Set E) = {e | ∀ y, κ e y = y} from Set.ext fun _ => MulEquiv.ext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (kc.comp (.prodMk_left y)) continuous_const)).image hπ).isClosed
  obtain ⟨v, -, hv, hz⟩ := genericFibreSurjective_of sc_holds k Ω B _ A ν ck rfl (fun m hm e he => (hu m hm e he).elim fun x u => hν.ge ⟨x, MulEquiv.ext fun y => φ.injective (hi (by rw [hκ, u.2]; simp)), u.1⟩) h2
  obtain ⟨L, _, _, _, _, _, _, _, cL, l2⟩ := re_ex' ck v hv
  have : Algebra.IsAlgebraic (adjoin L (A : Set Ω)) Ω := re_alg (k := k) _
  obtain ⟨s, s3⟩ := re_res (k := k) (L := L) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin L (A : Set Ω))
  obtain ⟨T', tb', hT⟩ := exists_isTranscendenceBasis_extending_image (L := L) T tb
  have : T2Space (Ω ≃ₐ[adjoin L (A : Set Ω)] Ω) := krullTopology_t2
  let E' : Subgroup (E × _) := (π.comp (.fst _ _)).eqLocus (s.toMonoidHom.comp (.snd _ _))
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (isClosed_eq (hπ.comp continuous_fst) (s.continuous.comp continuous_snd)).isCompact
  have : T2Space E' := Topology.IsEmbedding.subtypeVal.t2Space
  have pj : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  have up : ∀ e, (∀ x, π e (algebraMap L Ω x) = algebraMap L Ω x) → ∃ t, (e, t) ∈ E' := fun e h => (re_up (L := L) _ _ h).imp fun t u => AlgEquiv.ext fun z => ((s3 _ _).trans (u z)).symm
  have rg : (κ.comp ((MonoidHom.fst _ _).comp E'.subtype)).range = κ.range := le_antisymm (by rintro _ ⟨e, rfl⟩; exact ⟨_, rfl⟩) (by
    rintro _ ⟨e, rfl⟩
    obtain ⟨t, t1, t2⟩ := hz (π e)
    obtain ⟨x, x1, x2⟩ := hν.le (show (π e)⁻¹ * t ∈ _ from (map_mul ν _ _).trans (by rw [map_inv]; exact inv_mul_eq_one.2 t1.symm))
    obtain ⟨u, w⟩ := up (e * x) fun z => by rw [map_mul, x2, mul_inv_cancel_left]; exact t2 _ (l2 z)
    exact ⟨⟨_, w⟩, (map_mul κ e x).trans (by rw [x1, mul_one])⟩)
  refine rg ▸ ih p Y L T' cL tb' Ω Q E' _ A _ ((j.prod 1).codRestrict E' fun q => (pj q).trans (map_one s).symm) ((MonoidHom.snd _ _).comp E'.subtype) rfl rfl
    ((hj.prodMk continuous_const).subtype_mk _) (fun x y e => hi (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val) (fun t => (ho (s t)).elim fun e u => ⟨⟨(e, t), u⟩, rfl⟩)
    (le_antisymm (fun e o => (hk.le (e.2.trans ((congrArg s o).trans (map_one s)))).imp fun q u => Subtype.ext (Prod.ext u o.symm)) (by rintro _ ⟨q, rfl⟩; rfl)) (fun m hm e he => ?_) φ _
    (fun e q => Subtype.ext (Prod.ext (hκ _ _) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp))) ⟨fun z => ?_, re_dn _ n d⟩ (ar.imp fun S ar σ a b => ?_)
  · obtain ⟨m', m1, m2⟩ := exists_maximal_sub_mem_of_ne_top (fun z => re_int (k := k) (L := L) (A : Set Ω)) e m hm.ne_top he
    obtain ⟨x, u, w⟩ := hu m' m1 (s e) fun y z h => m2 y z (h.trans (s3 _ _))
    exact ⟨⟨(x, e), u⟩, rfl, fun q => Subtype.ext (Prod.ext (w q) ((mul_one e).trans (one_mul e).symm))⟩
  · have : Algebra.IsAlgebraic L Ω := trdeg_eq_zero_iff.1 (re_deg (adjoin L (A : Set Ω)) ▸ z)
    exact absurd (h2.trans ((re_deg _).le.trans (trdeg_le_one_of_isAlgebraic_adjoin l2))) (by simp)
  have : Algebra.IsAlgebraic (adjoin ℚ T').toSubfield L := by have := tb'.isAlgebraic_field; rwa [Subtype.range_coe] at this
  obtain ⟨τ, hτ⟩ := exists_restrict_to_algebraicClosure (adjoin ℚ T').toSubfield σ b
  obtain ⟨c, c1, c2, c3⟩ := ar σ a fun z m => IsScalarTower.algebraMap_apply k L Ω z ▸ b (algebraMap k L z) ((adjoin_le_iff (T := (adjoin ℚ T').comap (algebraMap k L).toRatAlgHom)).2 (fun y u => subset_adjoin ℚ T' (hT y u)) m)
  refine ⟨c, c1, c2, fun e => ?_⟩
  obtain ⟨x, x1, x2⟩ := c3 e.1.1
  have e1 : ∀ z, π e.1.1 z = e.1.2 z := fun z => (DFunLike.congr_fun e.2 z).trans (s3 _ z)
  obtain ⟨u, w⟩ := up x (τ.surjective.forall.2 fun z => (congrArg _ (hτ z).symm).trans ((x1 _).trans ((congrArg σ ((e1 _).trans ((e.1.2.restrictScalars L).commutes z))).trans (hτ z))))
  exact ⟨⟨_, w⟩, fun z => ((DFunLike.congr_fun w _).trans (s3 _ _)).symm.trans ((x1 z).trans (congrArg σ (e1 z))),
    fun y y' h => Subtype.ext (Prod.ext (x2 y y' (congrArg (·.1.1) h)) (show 1 = u * 1 * u⁻¹ by simp))⟩
theorem weightSubgroupAnyDimension_of (g1 : S.G1) : WeightSubgroupAnyDimension := by
  rintro p _ Y k _ _ _ T ck tb Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl hR hj hi hπ ho hk hu φ κ hκ h0
  obtain ⟨n, hn⟩ := re_fin (k := k) A
  refine (n.rec ?_ (weightSubgroupForOpenImage_succ g1) : S.WeightSubgroupForOpenImage fun c => c ≠ 0 ∧ c ≤ n) p Y k T ck tb Ω Q E _ A R j π rfl hR hj hi hπ ho hk hu φ κ hκ ⟨h0, hn⟩
  intro p _ Y k _ _ _ T _ _ Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π _ _ _ _ _ _ _ _ φ κ _ h
  exact (h.1 (by simpa using h.2)).elim
end ProPGrothendieck.SO.S
