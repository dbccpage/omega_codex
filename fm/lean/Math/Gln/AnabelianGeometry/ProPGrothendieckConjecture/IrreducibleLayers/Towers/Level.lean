import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CuspidalActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.LevelTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.InnerKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InertiaFixesConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CyclotomicCharacter.SubPadicFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.ConstantField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.MarkedGroups.ReferenceCurve

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem k5_of (sk : ProPGrothendieck.IR.SubPadicSubfieldExists) (bh : ProPGrothendieck.IR.LevelsDetermineUnderLargerGroup) (og : ProPGrothendieck.IR.OneLayerGivesAllLayers) (z1 : ProPGrothendieck.IR.Z1) (hif : ProPGrothendieck.IR.IrreducibleLayersCriterion) : ProPGrothendieck.IR.K5 := by
  rintro p _ P k _ _ _ hp hP hc Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu 𝓘 rf kp ⟨S₀, ar⟩ lv
  obtain ⟨K, _, sK⟩ := sk p k hc
  have fi := irreducibleLayersFiniteIndex_of_gram universalStatement_holds foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : T2Space Q := .of_injective_continuous ij hj
  have := f1_alg (K := K) (k := k) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have sF : IsSubPadic p (adjoin K (A : Set Ω)) := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K _ sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have ι := (emb p Ω _ sF).1
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  have kq : IsStableUnderAction κ (⋃₀ 𝓘) := fun e x hx => by
    obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  obtain ⟨tg, zc, cJ⟩ : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) ∧ (∀ d : Q, (∀ v, d * v = v * d) → d = 1) ∧ IsClosed (⋃₀ 𝓘) := by
    obtain ⟨Ω₀, _, _, _, M, C, h, mc⟩ := rf
    obtain ⟨-, _, _, _, _, T₀, -, ty, rfl⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
    exact ⟨(tg_top_and_center_trivial_of_ty ty).1, (tg_top_and_center_trivial_of_ty ty).2, isClosed_sUnion_marks T₀ fun q x m => by simpa only [kj, MulAut.conj_apply] using kq (j q) x m⟩
  obtain ⟨ϖ, w1, w2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin K (A : Set Ω)) π hπ fun e x =>
    (π e).commutes ⟨x, (adjoin_le_iff.2 (subset_adjoin k _) : _ ≤ (adjoin k (A : Set Ω)).restrictScalars K) x.2⟩
  replace w2 : ∀ e x, ϖ e x = π e x := fun e => DFunLike.congr_fun (w2 e)
  have w3 : ϖ.ker = j.range := hk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans ((forall_congr' fun x => by rw [w2]; rfl).trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm)
  obtain ⟨H, _, _, _, _, _, μ, ρ, δ, cμ, cρ, cδ, a1, a2, a3, _, a5⟩ := exists_normalizer_preserving_marks (endomorphismsEquicontinuous_of_top tg) cJ κ ϖ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ) w1 kq
  have kc : ∀ h, Continuous (μ h) := fun h => cμ.comp (Continuous.prodMk_right h)
  have mj : ∀ q, μ (δ.comp j q) = MulAut.conj q := fun q => (a1 _).1.trans (kj q)
  have hD : δ.range ⊓ ρ.ker = (δ.comp j).range := le_antisymm (by
    rintro _ ⟨⟨e, rfl⟩, a⟩
    exact (w3.le ((a1 e).2.symm.trans a)).imp fun q b => congrArg δ b) (by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨_, rfl⟩, (a1 _).2.trans (w3.ge ⟨q, rfl⟩)⟩)
  have ar' : ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω), ∃ h, ρ h = s ∧ ∀ (l : ProPLevel p (⋃₀ 𝓘)) c', MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → l.In (μ h) c' → ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' →
      om p (c' ∘ l.Y.a) (c' ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p (ρ h).toRingEquiv : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m' := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S₀, fun s m => by
    obtain ⟨σ, hσ⟩ := exists_restrict_to_algebraicClosure K s.toRingEquiv fun z o => (s.restrictScalars K).commutes ⟨z, o⟩
    obtain ⟨c, u, t, v, w⟩ := ar s.toRingEquiv σ m hσ
    obtain ⟨h, rfl, rfl⟩ := a5 c s u t fun e => (w e).imp fun e' r => ⟨eq_mul_inv_of_mul_eq (MulEquiv.ext fun y => ij ((hκ _ _).trans (r.2 y _ (hκ e y)).symm)), eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, w2, w2]
      exact r.1 z)⟩
    exact ⟨h, rfl, v⟩⟩
  obtain ⟨s₀, hs⟩ := exists_not_isOfFinOrder_cyclotomicCharacter_subPadic (Ω := Ω) hp sF
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra fun x => (mem_integralClosure_adjoin_iff _ x).symm
  have key : ∀ l : ProPLevel p (⋃₀ 𝓘), MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → G1 p {c | ∃ e, InducesOnLevel j l e c} → HasInfiniteOuterImageOnLevel j π l ∧ ∃ T : BranchedGaloisCover Ω l.Y.Q, l.ActsOnLevelTowerNearOne ρ μ T := fun l cr g1 => by
    have ko : IsStableUnderAction μ l.O := fun h => cr.2 _ (kc h)
    obtain ⟨α, a⟩ := exists_action_on_level₂ l kc a3 ko
    have ai : ∀ h, l.In (μ h) (α h) := fun h => ((a h).2 _).2 rfl
    have ad : ∀ e c, InducesOnLevel j l e c ↔ c = α.comp δ e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a1 e).1 ▸ (a (δ e)).2 d)
    have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
    have c1 : Continuous (Prod.map id l.q : H × _ → H × _) := continuous_id.prodMap l.con
    have cα : Continuous fun z : H × l.Y.Q => α z.1 z.2 := (c1.isClosedMap.isQuotientMap c1 (Function.surjective_id.prodMap l.sur)).continuous_iff.2
      ((l.con.comp ((cμ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk fun z => ko z.1 _ z.2.2)).congr fun z => ai z.1 z.2 _ rfl)
    rw [show {c | ∃ e, InducesOnLevel j l e c} = cs (δ.range.map α) from Set.ext fun c =>
      ⟨fun ⟨e, b⟩ => ⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, ((ad e c).1 b).symm⟩, by rintro ⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, rfl⟩; exact ⟨e, (ad e _).2 rfl⟩⟩] at g1
    obtain ⟨S, cS, hS⟩ := exists_subgroup_acting_by_character l.Y α cα (((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ Ω)).comp ρ) ((cyclotomicCharacter.continuous p _ Ω).comp cρ)
    have oS : IsOpen (S.map ρ : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := (S.map ρ).isOpen_of_mem_nhds (g := 1) (ar'.mono fun s ⟨h, u, v⟩ => ⟨h, (hS h).2 (v l _ cr (ai h)), u⟩)
    have := (S.map ρ).quotient_finite_of_isOpen oS
    obtain ⟨n, n0, -, h₀, m₀, e₀⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (S.map ρ).index_ne_zero_of_finite s₀
    obtain ⟨inn, b⟩ := exists_subgroup_ker_inner_on_level tg zc l (δ.comp j) μ ρ α cμ (fun h => (a h).1) ko ai mj δ.range hD
    obtain ⟨gl, N₀, h0⟩ := irreducibleOnCofinalLayers_and_discrete_centralizer l.Y α cα δ.range (isCompact_range cδ).isClosed og z1 fi inn g1 h₀ _ (fun f => hs (by
      rw [MonoidHom.comp_apply, e₀, map_pow] at f
      exact f.of_pow n0.ne')) ((hS h₀).1 m₀)
    obtain ⟨R, r1, r2, r3⟩ := b N₀ h0
    obtain ⟨T, t1, t2⟩ := exists_tower_of_level l.Y α cα δ.range hif fi sK A ι ρ cρ (by
      rintro _ ⟨e, rfl⟩
      refine (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => ?_
      obtain ⟨c, rfl⟩ := f1_cst (k := k) x o
      rw [(a1 e).2, w2]
      exact ((π e).restrictScalars k).commutes c) gl S cS oS hS R r1 r2 fun s m hm h => by
      obtain ⟨t, ht⟩ := f1_fix (k := k) A _ m hm.ne_top (s.restrictScalars K) h fun x o => s.commutes ⟨x, subset_adjoin _ _ o⟩
      replace ht : ∀ x, t x = s x := ht
      obtain ⟨e, rfl, c⟩ := hu (m.comap φ) (Ideal.comap_isMaximal_of_equiv φ) t fun y z o => by
        rw [Ideal.mem_comap, map_sub]
        exact h _ _ (by rw [hφ, hφ, o, ht])
      have k1 : μ (δ e) = 1 := (a1 e).1.trans (MulEquiv.ext fun q => ij (by rw [hκ, c, mul_inv_cancel_right]; rfl))
      exact ⟨δ e, r3 _ k1, AlgEquiv.ext fun x => by rw [(a1 e).2, w2, ht], MulEquiv.ext (l.sur.forall.2 fun u => (ai _ u u (by rw [k1]; rfl)).symm)⟩
    refine ⟨(hasInfiniteOuterImageOnLevel_iff π ad).2 ⟨cr, Subgroup.relIndex_eq_zero_of_le_right (K := δ.range.map α) ?_ (by_contra fun z => ?_)⟩, T, t1, fun B => (t2 B).imp fun U u h m => (u h m).imp fun τ o => ⟨_, o, ai h⟩⟩
    · rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
      refine ⟨e, (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => ?_, rfl⟩
      obtain ⟨c, rfl⟩ := f1_cst (k := k) x o
      exact ((π e).restrictScalars k).commutes c
    · refine inner_group_not_irreducible_on_layer foxVectorStatement_holds p l.Y.Q _ l.Y.a l.Y.b _ hp (fun U o _ => l.Y.pro ⟨U, o⟩) l.Y.sf le_rfl ?_
        (Gl_of_relIndex_ne_zero_of_conj_range_le g0_holds fi l.Y _ _ (by rintro _ ⟨d, -, rfl⟩; exact (a d).1) inn le_rfl z gl)
      rintro _ ⟨q, rfl⟩
      exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
  refine ⟨?_, let ⟨l, _, b, c⟩ := lv ⊤; ⟨l, (key l b c).1⟩⟩
  obtain ⟨T, Φ, ty, rfl, sl, e⟩ := bh p Ω Q hp ι _ H (δ.comp j) ρ μ P 𝓘 sF (cδ.comp hj) ((injective_iff_map_eq_one _).2 fun q e => zc q fun v => mul_inv_eq_iff_eq_mul.1 (by
      rw [← MulAut.conj_apply, ← mj, e, map_one]; rfl)) cρ (ρ.range.isOpen_of_mem_nhds (g := 1) (ar'.mono fun s ⟨h, u, _⟩ => ⟨h, u⟩)) (hD.ge.trans inf_le_right)
    (fun h q => a2 _ _ (MulEquiv.ext fun x => by rw [map_mul, map_mul, mj, mj]; simp) (by rw [map_mul, map_mul, (hD.ge ⟨_, rfl⟩).2, (hD.ge ⟨_, rfl⟩).2]; simp)) hP rf a3
    fun U => (lv U).imp fun l ⟨a, b, c⟩ => ⟨a, fun h => b.2 _ (kc h), (key l b c).2⟩
  exact Gm_of_fixed_field hp ι j π hj ij hk ho P T (Φ.comp δ) ty (fun e c => (sl.1 _ c).trans (by rw [(a1 e).2, w2])) (fun z => (sl.2 z).preimage cδ) e
end ProPGrothendieck.IR
