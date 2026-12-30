import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Normalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.NormalSubgroupDescent

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.TowerLevels₃ ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.SO.M Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup
theorem finiteOrbitPassesToNormalizer_of (mu : ForallSurfaceGroups fun _ _ Y => ∀ k : MulAut Y.Q, Continuous k → ∃ u, HasMultiplier₂ k u) (ng : SurfaceGraphMultiplier.FiniteOrbitFamilyNormalizer) : FiniteOrbitPassesToNormalizer := by
  intro p hp Y E _ _ _ _ α Γ c nΓ cΓ i z ka x x1 V v
  have kc := fun e => c.comp (Continuous.prodMk_right e)
  obtain ⟨u, cu, hu⟩ : ∃ u : E →* ℤ_[p]ˣ, Continuous u ∧ ∀ e, HasMultiplier₂ (α e) (u e) := by
    choose u hu using fun e => mu p Y (α e) (kc e)
    obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
    refine ⟨.mk' u fun x y => Units.ext (multiplier_unique_of_form_scaling (hu _) fun l m a b => ?_), Continuous.of_coeHom_comp ((show Continuous fun e => om p (α e ∘ Y.a) (α e ∘ Y.b) l m from ?_).congr fun e => ((hu e).2 l m cl cm).trans (by rw [o, mul_one]; rfl)), hu⟩
    · rw [Units.val_mul, mul_comm (u x).1, mul_assoc, ← (hu x).2 l m a b, map_mul]
      exact (hu y).2 (l.comp (α x).toMonoidHom) (m.comp (α x).toMonoidHom) (a.comp (hu x).1) (b.comp (hu x).1)
    have t := fun (l : Y.Q →* Multiplicative ℤ_[p]) (d : Continuous l) y => continuous_toAdd.comp (d.comp (c.comp (.prodMk_left y)))
    exact continuous_finsetSum _ fun i _ => ((t l cl _).mul (t m cm _)).sub ((t l cl _).mul (t m cm _))
  have u1 : ∀ e, α e ∈ In Y → u e = 1 := fun e ⟨q, a⟩ => Units.ext (multiplier_unique_of_form_scaling (hu e) fun l m _ _ => by simp [← a, om])
  have fo : ∀ w : ℤ_[p]ˣ, IsOfFinOrder w → w ^ (p - 1) = 1 := fun w h => let ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 h; by_contra fun o => (FinitelyGeneratedFields.ab p ℂ _ Y.odd o).1 n a.ne' b
  have p1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.1.one_lt
  replace ka := fun e m => fo _ ((ka ((powMonoidHom (p - 1)).comp u) (cu.pow _) (fun e n n0 a => fo _ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, map_pow u e n ▸ u1 _ (map_pow α e n ▸ a)⟩)) e m).of_pow p1)
  obtain ⟨G, hG⟩ : ∃ G, G = u.ker ⊓ Γ := ⟨_, rfl⟩
  have : G.Normal := hG ▸ inferInstance
  have le : G ≤ Γ := hG ▸ inf_le_right
  have := isCompact_iff_compactSpace.1 (show IsClosed (G : Set E) from hG ▸ (isClosed_singleton.preimage cu).inter cΓ).isCompact
  replace i : In Y ≤ G.map α := fun k m => let ⟨e, a, b⟩ := i m; ⟨e, hG.ge ⟨u1 e (b ▸ m), a⟩, b⟩
  replace z : (In Y).relIndex (G.map α) = 0 := by_contra fun n => Subgroup.relIndex_ne_zero_trans n (fun y => by
    rw [← Subgroup.relIndex_comap] at y
    replace y := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map α G) y
    rw [hG, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker] at y
    have := NeZero.mk p1
    exact Nat.card_ne_zero.2 ⟨inferInstance, .of_injective _ (Subgroup.inclusion_injective (show Γ.map u ≤ rootsOfUnity (p - 1) _ by rintro _ ⟨e, m, rfl⟩; exact ka e m))⟩ y) z
  have r : (α.comp G.subtype).range = G.map α := by rw [MonoidHom.range_comp, G.range_subtype]
  obtain ⟨S, s1, s2, s3, s4⟩ := ng p Y G (α.comp G.subtype) (V.comap (Subgroup.inclusion le) (continuous_subtype_val.subtype_mk _)) (c.comp (continuous_subtype_val.prodMap continuous_id)) (r ▸ i) (r ▸ z) (fun e => (show u e = 1 from (hG.le e.2).1) ▸ hu e) x x1 fun e m => v _ m
  rw [r] at s4
  replace s4 := fun e => s4 (α e) (Subgroup.le_normalizer_map α ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) (kc e)
  obtain ⟨k, g, k0, -, -, t⟩ := exists_graphOfGroups_edges_roots s1 s2 s3 fun q a m => let ⟨e, _, u⟩ := i ⟨q, rfl⟩; (show α e a = q * a * q⁻¹ from DFunLike.congr_fun u a) ▸ s4 e a m
  obtain ⟨y, my, a, aS, ay⟩ : ∃ y, tbR S y := ⟨g.c ⟨0, k0⟩, (t _).2 ⟨⟨0, k0⟩, 1, by simp⟩⟩
  obtain ⟨H, cl, hH⟩ := mk_H c y (O := ⊤) isClosed_univ fun _ _ _ => trivial
  choose f q f2 using fun e => (t (α e y)).1 ⟨as_max _ (kc e) my, _, s4 e a aS, mk_mp (α e).toMonoidHom (kc e) (self_mem_cyc₆ _) ay⟩
  have : Finite (E ⧸ H) := .of_injective (fun s => f s.out) fun s s' w => by
    rw [← s.out_eq', ← s'.out_eq']
    have := mem_cyc_conj_iff₅.1 ((f2 s'.out).le (self_mem_cyc₆ _))
    rw [← show f s.out = f s'.out from w] at this
    exact QuotientGroup.eq.2 ((hH _).2 ⟨α s.out⁻¹ (q s'.out * (q s.out)⁻¹), trivial, by
      simpa [mul_assoc] using mk_mp (α s.out⁻¹).toMonoidHom (kc _) (y := y) (by simpa using self_mem_cyc₆ y) ((f2 s.out).ge ((mem_cyc_conj_iff₅ (z := q s.out * ((q s'.out)⁻¹ * α s'.out y * q s'.out) * (q s.out)⁻¹)).2 (by simpa [mul_assoc] using this)))⟩)
  have := H.finiteIndex_of_finite_quotient
  exact ⟨y, my.1, ⟨H, H.isOpen_of_isClosed_of_finiteIndex cl⟩, fun e m => ((hH e).1 m).imp fun _ u => mem_cyc_conj_iff₅.2 u.2⟩
theorem nodesOnTwoLevelsComplexBase_of (k0 : K0 NormalizesUnramifiedExtension) (nx : FrameNodesOnTwoLevels NormalizesUnramifiedExtension) (pe : PairsStatement) (nt : FiniteOrbitPassesToNormalizer) (ka : LevelMultipliersFinite NormalizesUnramifiedExtension) : NodesOnTwoLevelsComplexBase := by
  intro p _ k _ _ _ hp hc P hP Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 hj ij hπ ho hk hu rf ak l₀ l le i₀ i n₀ n
  obtain ⟨H, _, _, _, _, _, δ, κ, cδ, iδ, ax⟩ := pe p k hp hc P hP Ω Q E F A R j π a1 a2 hj ij hπ ho hk hu rf ak
  have : T2Space Q := .of_injective_continuous ij hj
  obtain ⟨cj, ij', hκ, nΓ, cΓ, -⟩ := k0 p Q H _ κ _ hp ax
  have id : ∀ (l : UnmarkedLevel p Q) e c, IR.InducesOnLevel (δ.comp j) l (δ e) c ↔ IR.InducesOnLevel j l e c := fun l e c => forall₂_congr fun u v => imp_congr_left (by simp only [MonoidHom.comp_apply, ← map_inv, ← map_mul, iδ.eq_iff])
  have iw : ∀ l : UnmarkedLevel p Q, IR.HasInfiniteOuterImageOnLevel j π l → IsInfiniteOnLevel (δ.comp j) δ.range l := fun l h => ⟨h.1, fun S => (h.2 S).elim fun e a => ⟨_, ⟨e, rfl⟩, fun c m y => mt (id ..).1 (a.2 c m y)⟩⟩
  have nl : ∀ l : UnmarkedLevel p Q, IR.HasInfiniteOuterImageOnLevel j π l → M.NoFiniteCyclicOrbitOnLevel (δ.comp j) l → M.NoFiniteCyclicOrbitOnLevel j l := fun l h w x x1 V => by_contra fun n => by
    obtain ⟨α, cα, a, b, t⟩ := w_act ij' hκ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cj ij' hκ) l h.1
    have := l.O.toSubgroup.finiteIndex_of_finite_quotient
    obtain ⟨y, y1, U, u⟩ := nt p l.Y H α δ.range cα nΓ cΓ (by rintro _ ⟨q, rfl⟩; obtain ⟨s, rfl⟩ := l.sur q; exact ⟨_, ⟨_, rfl⟩, b s⟩) ((t _).1 (iw l h)) (fun v cv z => ka p Q H _ κ _ hp ax v cv (sup_le (by
        rintro _ ⟨q, rfl⟩; exact z _ _ this.1 ⟨_, by rw [← map_pow, ← map_pow]; exact (b ⟨_, l.O.toSubgroup.pow_index_mem q⟩).symm⟩) fun e m => z e 1 one_ne_zero ⟨1, by
        rw [map_one, pow_one]; exact DFunLike.coe_injective ((a e _).1 fun u v o => congrArg l.q (Subtype.ext (ij' (by rw [o, ← hκ, m]; rfl))))⟩)) x x1
      ⟨V.toSubgroup.map δ.rangeRestrict, (MonoidHom.isOpenQuotientMap_of_isQuotientMap ((cδ.subtype_mk _).isClosedMap.isQuotientMap (cδ.subtype_mk _) δ.rangeRestrict_surjective)).isOpenMap _ V.isOpen⟩ (by
        rintro _ ⟨e, m, rfl⟩; exact by_contra fun o => n ⟨e, m, _, (id ..).1 ((a _ _).2 rfl), not_exists.1 o⟩)
    obtain ⟨e, m, c, d, f⟩ := w y y1 U
    exact (u e m).elim fun q o => f q ((a e c).1 d ▸ o)
  obtain ⟨k, G, b1, b2, b3, b4, b5⟩ := nx p Q H _ κ _ hp ax P hP rf l₀ l le (iw _ i₀) (iw _ i) (mt (nl _ i₀) n₀) (mt (nl _ i) n)
  exact ⟨k, G, b1, b2, b3, fun e c o => b4 _ c ((id ..).2 o), b5⟩
theorem nodesOnTwoLevels_of (ax : ∀ {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {j : Q →* E} {κ Γ}, IsUnramifiedGaloisExtension j κ Γ → NormalizesUnramifiedExtension Q E j κ Γ) (pf : SingleIrreducibleLayer.FiniteOverTranscendentalClosure) (nx : FrameNodesOnTwoLevels NormalizesUnramifiedExtension) : NodesOnTwoLevels := by
  rintro p _ K _ _ hp kk P hP Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu rf
  have : T2Space Q := .of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  exact nx p Q E j κ _ hp (ax ⟨K, Ω, _, ‹_›, _, _, ‹_›, A, ‹_›, π, kk.elim id (pf K).1, ⟨hj, ij, hπ, by rw [MonoidHom.range_eq_top.2 ho]; exact isOpen_univ, hk, hκ⟩, fun s ⟨n, a, b⟩ _ => (hu n a s b).imp fun e c =>
    ⟨c.1, MulEquiv.ext fun q => ij (by rw [hκ, c.2, mul_inv_cancel_right]; rfl)⟩, rfl⟩) P hP rf
end ProPGrothendieck.SO.W
