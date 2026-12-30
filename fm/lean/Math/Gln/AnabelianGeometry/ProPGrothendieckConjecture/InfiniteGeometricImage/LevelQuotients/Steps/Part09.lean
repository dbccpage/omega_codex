import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TowerLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.Level

noncomputable section
namespace ProPGrothendieck.SO
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (α : H →* MulAut Y.Q) (cα : Continuous fun z : H × Y.Q => α z.1 z.2) [CompactSpace H] (D : Subgroup H) (cD : IsClosed (D : Set H))
include cα cD
theorem exists_open_subgroup_inner_of_centralizes (z1 : Z1) (fi : IR.IrreducibleLayersFiniteIndex) (inn : MulAut.conj.range ≤ D.map α) (gl : IrreducibleOnCofinalLayers p (cs (D.map α))) :
    ∃ N : OpenSubgroup Y.Q, ∀ c, IR.CentralizesModuloInner (D.map α) c → (∀ q, (c q)⁻¹ * q ∈ N) → c ∈ MulAut.conj.range := by
  obtain ⟨A, _, _, _, _, _, K, ki, kc, -, into⟩ := exists_compact_continuous_aut_group (endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf)
  obtain ⟨k, ck, hk⟩ := into H α cα
  obtain ⟨J, -, hJ⟩ := into Y.Q MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)
  have : CompactSpace (D.map k) := isCompact_iff_compactSpace.1 (cD.isCompact.image ck)
  have c1 : Continuous fun z : D.map k × Y.Q => K.comp (D.map k).subtype z.1 z.2 := kc.comp (continuous_subtype_val.prodMap continuous_id)
  obtain ⟨S, a, b⟩ := exists_subgroup_acting_by_character Y _ c1 1 continuous_const
  have e : (K.comp (D.map k).subtype).range = D.map α := by rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_map, show K.comp k = α from MonoidHom.ext hk]
  have := (centralizer_discrete_and_Gl_open_subgroup Y (J.codRestrict (D.map k) fun q => (inn ⟨q, rfl⟩).imp fun d r => ⟨r.1, ki ((hk d).trans (r.2.trans (hJ q).symm))⟩) z1 fi _ c1 hJ (e ▸ gl) S a b).1
  exact e ▸ this
omit cD in
theorem exists_branchedGaloisCover_lifting (l0 : A.L0) (hif : IrreducibleLayersCriterion) (fi : IR.IrreducibleLayersFiniteIndex) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (pt : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (ι : Nonempty (Ω →+* Qb p)) (ρ : H →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (cρ : Continuous ρ) (hD : ∀ d ∈ D, ρ d ∈ Ge _) (gl : IrreducibleOnCofinalLayers p (cs (D.map α))) (oρ : IsOpen (ρ.range : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)))
    (inf : MulAut.conj.range.relIndex (D.map α) = 0) (nf : ∀ x ≠ 1, ∀ V : OpenSubgroup H, ∃ h ∈ V, ∀ q : Y.Q, α h x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure) (R : OpenSubgroup H)
    (r1 : ∀ y, ∃ d ∈ D, d ∈ R ∧ ρ d = 1 ∧ α d = MulAut.conj y) (r2 : ∀ h ∈ R, ρ h = 1 → α h ∈ MulAut.conj.range)
    (r3 : ∀ (s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) (n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)), n.IsMaximal → (∀ y z, z.1 = s y.1 → z - y ∈ n) → ∃ h ∈ R, ρ h = s ∧ α h = 1) :
    ∃ T : BranchedGaloisCover Ω Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup H, ∀ h ∈ U, ∃ τ, T.LiesOverWithActionFixing (ρ h) τ (α h) B := by
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨G, _, _, _, _, _, L, ki, kc, -, into⟩ := exists_compact_continuous_aut_group (endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf)
  obtain ⟨k, ck, hk⟩ := into H α cα
  obtain ⟨J, cJ, hJ⟩ := into Y.Q MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)
  have o1 := isOpen_map_inf_of_isOpen_map ρ cρ ⊤ R isClosed_univ R.isOpen (MonoidHom.range_eq_map ρ ▸ oρ)
  have s2 : ∀ h ∈ R, ρ h ∈ (⊤ ⊓ R.toSubgroup).map ρ → h ∈ ⊤ ⊓ R.toSubgroup := fun h m _ => ⟨trivial, m⟩
  have s4 : ⊤ ⊓ R.toSubgroup ≤ R := inf_le_right
  generalize ⊤ ⊓ R.toSubgroup = N at o1 s2 s4
  have oN : IsOpen (N : Set H) := Subgroup.isOpen_mono (H₁ := R.toSubgroup ⊓ (N.map ρ).comap ρ) (fun h m => s2 h m.1 m.2) (R.isOpen.inter (o1.preimage cρ))
  let M := N.map (k.prod ρ)
  have : CompactSpace M := isCompact_iff_compactSpace.1 ((N.isClosed_of_isOpen oN).isCompact.image (ck.prodMk cρ))
  let m : N →* M := ((k.prod ρ).comp N.subtype).codRestrict M fun n => ⟨n, n.2, rfl⟩
  have cm : Continuous m := ((ck.prodMk cρ).comp continuous_subtype_val).subtype_mk _
  have ms : Function.Surjective m := fun ⟨_, n, a, rfl⟩ => ⟨⟨n, a⟩, rfl⟩
  let j : Y.Q →* M := (J.prod 1).codRestrict M fun y => let ⟨d, _, a, b, c⟩ := r1 y; ⟨d, s2 d a (b ▸ one_mem _), Prod.ext (ki ((hk d).trans (c.trans (hJ y).symm))) b⟩
  let π : M →* _ := (MonoidHom.snd _ _).comp M.subtype
  let κ : M →* _ := L.comp ((MonoidHom.fst _ _).comp M.subtype)
  have km : ∀ n, κ (m n) = α n := fun n => hk n
  have kj : ∀ y, κ (j y) = MulAut.conj y := hJ
  have ij : Function.Injective j := (injective_iff_map_eq_one _).2 fun y e => eq_one_of_centralizes_openSubgroup Y ⊤ y fun v _ => mul_inv_eq_iff_eq_mul.1 (by
    rw [← MulAut.conj_apply, ← kj, e, map_one]; rfl)
  have hκ : ∀ e y, j (κ e y) = e * j y * e⁻¹ := fun e y => Subtype.ext (Prod.ext (ki (MulEquiv.ext fun x => by
    show κ (j _) x = κ (e * j y * e⁻¹) x
    simp [kj])) (show 1 = π (e * j y * e⁻¹) by rw [map_mul, map_mul, show π (j y) = 1 from rfl]; simp))
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨(cJ.prodMk continuous_const).subtype_mk _, ij, continuous_snd.comp continuous_subtype_val,
    Subgroup.isOpen_mono (by rintro _ ⟨n, a, rfl⟩; exact ⟨m ⟨n, a⟩, rfl⟩) o1, le_antisymm (ms.forall.2 fun n a => (r2 n (s4 n.2) a).imp fun y b =>
      Subtype.ext (Prod.ext (ki ((hJ y).trans (b.trans (hk n).symm))) a.symm)) (by rintro _ ⟨y, rfl⟩; rfl), hκ⟩
  have ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n} := (by
      rintro s ⟨n, a, b⟩ ⟨e, c⟩
      obtain ⟨e, rfl⟩ := ms e
      obtain ⟨h, u, v, w⟩ := r3 s n a b
      exact ⟨m ⟨h, s2 h u ⟨e, e.2, c.trans v.symm⟩⟩, v, (km _).trans w⟩)
  have ix : (((Ge _).comap π).map κ).relIndex (D.map α) ≠ 0 := (fun z => by
      rw [← Subgroup.relIndex_comap] at z
      have z' := Subgroup.relIndex_eq_zero_of_le_left (H := N ⊓ D) (fun e a => by exact ⟨m ⟨e, a.1⟩, hD e a.2, km _⟩) z
      rw [Subgroup.inf_relIndex_right] at z'
      have := N.quotient_finite_of_isOpen oN
      exact N.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z'))
  obtain ⟨-, T, t1, t2⟩ := (irreducibleOnCofinalLayers_of_relIndex_eq_zero hif (SingleIrreducibleLayer.subPadic_of_finiteOverPurelyTranscendental p pt) A ι Y (j := j) (π := π) (κ := κ) ex ce (hx_of_relIndex_eq_zero_of_nf l0 pt A Y ex ce _ rfl (by_contra fun z => Subgroup.relIndex_ne_zero_trans z ix inf) fun x o V => by
      obtain ⟨_, ⟨e, he, rfl⟩, v⟩ := nf x o ⟨(V.toSubgroup.comap m).map N.subtype, oN.isOpenMap_subtype_val _ (V.isOpen.preimage cm)⟩
      exact ⟨_, he, fun q w => v q (by rwa [← hκ, km, Subgroup.mem_map_iff_mem ij] at w)⟩) _ rfl).1 (Gl_of_relIndex_ne_zero_of_conj_range_le g0_holds fi Y (D.map α) _ (by rintro _ ⟨d, -, rfl⟩; exact cα.comp (Continuous.prodMk_right d))
      (by rintro _ ⟨y, rfl⟩; exact (r1 y).imp fun d r => ⟨r.1, r.2.2.2⟩) (by rintro _ ⟨y, rfl⟩; exact ⟨j y, one_mem (Ge _), kj y⟩) ix gl)
  refine ⟨T, t1, fun B => ?_⟩
  obtain ⟨U, hU⟩ := t2 B
  refine ⟨⟨(U.toSubgroup.comap m).map N.subtype, oN.isOpenMap_subtype_val _ (U.isOpen.preimage cm)⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, a⟩ := hU _ he
  rw [km] at a
  exact ⟨τ, a⟩
end
open AbsoluteGrothendieck.ResiduesAndForms.C.Res in
set_option maxHeartbeats 400000 in
theorem p1_of (l0 : A.L0) (l1 : A.L1) (bh : IR.LevelsDetermineUnderLargerGroup) (z1 : IR.Z1) (hif : IR.IrreducibleLayersCriterion) (f4 : IR.F4) (k6 : IR.K6) : M.P1 := by
  rintro p _ k _ _ _ hp hc P hP Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu 𝓘 rf kp
  obtain ⟨T₁, hT⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨K, _, sK, pt, -, -⟩ := SingleIrreducibleLayer.f0_fld p hc hT
  refine ⟨fun ⟨⟨S₀, ar⟩, lv⟩ => ⟨?a, (lv ⊤).imp fun _ b => b.2.1⟩, fun ⟨gm, l₀, iv⟩ => ⟨(k6 p P k hp hP hc Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu 𝓘 rf kp gm).1.imp fun _ b s σ u v => (b s σ u v).imp fun _ w => ⟨⟨w.1, w.2.2.2⟩, w.2.1⟩, fun U => ?b⟩⟩
  case a =>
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
    have ar' : ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω), ∃ h, ρ h = s := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S₀, fun s m => by
      obtain ⟨σ, hσ⟩ := exists_restrict_to_algebraicClosure K s.toRingEquiv fun z o => (s.restrictScalars K).commutes ⟨z, o⟩
      obtain ⟨c, ⟨u, w⟩, t⟩ := ar s.toRingEquiv σ m hσ
      obtain ⟨h, rfl, rfl⟩ := a5 c s u t fun e => (w e).imp fun e' r => ⟨eq_mul_inv_of_mul_eq (MulEquiv.ext fun y => ij ((hκ _ _).trans (r.2 y _ (hκ e y)).symm)), eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, w2, w2]
        exact r.1 z)⟩
      exact ⟨h, rfl⟩⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra fun x => (mem_integralClosure_adjoin_iff _ x).symm
    have key : ∀ l : ProPLevel p (⋃₀ 𝓘), IR.HasInfiniteOuterImageOnLevel j π l → M.NoFiniteCyclicOrbitOnLevel j l → ∃ T : BranchedGaloisCover Ω l.Y.Q, l.ActsOnLevelTowerNearOne ρ μ T := fun l iv nl => by
      have cr := iv.1
      have ko : IsStableUnderAction μ l.O := fun h => cr.2 _ (kc h)
      obtain ⟨α, a⟩ := exists_action_on_level₂ l kc a3 ko
      have ai : ∀ h, l.In (μ h) (α h) := fun h => ((a h).2 _).2 rfl
      have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α.comp δ e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a1 e).1 ▸ (a (δ e)).2 d)
      have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
      have c1 : Continuous (Prod.map id l.q : H × _ → H × _) := continuous_id.prodMap l.con
      have cα : Continuous fun z : H × l.Y.Q => α z.1 z.2 := (c1.isClosedMap.isQuotientMap c1 (Function.surjective_id.prodMap l.sur)).continuous_iff.2
        ((l.con.comp ((cμ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk fun z => ko z.1 _ z.2.2)).congr fun z => ai z.1 z.2 _ rfl)
      have gl := ((nl_of_iv_of_towers l1 hc Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu tg zc _ κ l (α.comp δ) hκ kq cr fun e d => (a1 e).1 ▸ (a (δ e)).2 d).1 ⟨S₀, ar⟩).2 f4 iv nl
      rw [MonoidHom.range_comp] at gl
      obtain ⟨inn, b⟩ := exists_subgroup_ker_inner_on_level tg zc l (δ.comp j) μ ρ α cμ (fun h => (a h).1) ko ai mj δ.range hD
      obtain ⟨N₀, h0⟩ := exists_open_subgroup_inner_of_centralizes l.Y α cα δ.range (isCompact_range cδ).isClosed z1 fi inn gl
      obtain ⟨R, r1, r2, r3⟩ := b N₀ h0
      obtain ⟨T, t1, t2⟩ := exists_branchedGaloisCover_lifting l.Y α cα δ.range l0 hif fi pt A ι ρ cρ (by
        rintro _ ⟨e, rfl⟩
        refine (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => ?_
        obtain ⟨c, rfl⟩ := f1_cst (k := k) x o
        rw [(a1 e).2, w2]
        exact ((π e).restrictScalars k).commutes c) gl (ρ.range.isOpen_of_mem_nhds (g := 1) ar') (Subgroup.relIndex_eq_zero_of_le_right (by rintro _ ⟨e, -, rfl⟩; exact ⟨_, ⟨e, rfl⟩, rfl⟩) ((hasInfiniteOuterImageOnLevel_iff π ad).1 iv).2)
        (fun x o V => let ⟨e, u, _, v, w⟩ := nl x o (V.comap δ cδ); ⟨δ e, u, fun q z => w q ((ad _ _).1 v ▸ z)⟩) R r1 r2 fun s m hm h => by
        obtain ⟨t, ht⟩ := f1_fix (k := k) A _ m hm.ne_top (s.restrictScalars K) h fun x o => s.commutes ⟨x, subset_adjoin _ _ o⟩
        replace ht : ∀ x, t x = s x := ht
        obtain ⟨e, rfl, c⟩ := hu (m.comap φ) (Ideal.comap_isMaximal_of_equiv φ) t fun y z o => by
          rw [Ideal.mem_comap, map_sub]
          exact h _ _ (by rw [hφ, hφ, o, ht])
        have k1 : μ (δ e) = 1 := (a1 e).1.trans (MulEquiv.ext fun q => ij (by rw [hκ, c, mul_inv_cancel_right]; rfl))
        exact ⟨δ e, r3 _ k1, AlgEquiv.ext fun x => by rw [(a1 e).2, w2, ht], MulEquiv.ext (l.sur.forall.2 fun u => (ai _ u u (by rw [k1]; rfl)).symm)⟩
      exact ⟨T, t1, fun B => (t2 B).imp fun U u h m => (u h m).imp fun τ o => ⟨_, o, ai h⟩⟩
    obtain ⟨T, Φ, ty, rfl, sl, e⟩ := bh p Ω Q hp ι _ H (δ.comp j) ρ μ P 𝓘 sF (cδ.comp hj) ((injective_iff_map_eq_one _).2 fun q e => zc q fun v => mul_inv_eq_iff_eq_mul.1 (by
        rw [← MulAut.conj_apply, ← mj, e, map_one]; rfl)) cρ (ρ.range.isOpen_of_mem_nhds (g := 1) ar') (hD.ge.trans inf_le_right)
      (fun h q => a2 _ _ (MulEquiv.ext fun x => by rw [map_mul, map_mul, mj, mj]; simp) (by rw [map_mul, map_mul, (hD.ge ⟨_, rfl⟩).2, (hD.ge ⟨_, rfl⟩).2]; simp)) hP rf a3
      fun U => (lv U).imp fun l ⟨a, b, c⟩ => ⟨a, fun h => b.1.2 _ (kc h), key l b c⟩
    exact Gm_of_fixed_field hp ι j π hj ij hk ho P T (Φ.comp δ) ty (fun e c => (sl.1 _ c).trans (by rw [(a1 e).2, w2])) (fun z => (sl.2 z).preimage cδ) e
  clear kp rf
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : T2Space Q := .of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have ak : ∀ c, IsAlgebraic K (algebraMap k Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω := isAlgebraic_of_mem_algebraicClosure (adjoin k (A : Set Ω)) fun x =>
    (adjoin_le_iff (T := (algebraicClosure (adjoin K (A : Set Ω)) Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((ak c).tower_top _))).2
      (fun y o => (algebraicClosure (adjoin K (A : Set Ω)) Ω).algebraMap_mem ⟨y, subset_adjoin _ _ o⟩) x.2
  have ι := (emb p Ω _ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K (adjoin K (A : Set Ω)) sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, ty, rfl, te, S, hS⟩ := exists_tower_of_curve hp hP ι ij hκ gm
  obtain ⟨⟨N, hN⟩, lv⟩ := lv_of_f0 curveTower_F0 p Ω Q hp ι P T ty
  have act : ∀ l : ProPLevel p (⋃₀ PlaceStabilizers Ω T.af), MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → ∃ T1 : BranchedGaloisCover Ω l.Y.Q, T1.IsFreeOnPlacesWithGenus l.Y.g ∧ ∀ (s : Ω ≃+* Ω) τ c, T.LiesOverWithActionFixing s τ c ∅ → ∀ c', l.In c c' →
      ∃ (τ1 : _) (c1 : MulAut l.Y.Q), c' = c1 ∧ T1.LiesOverWithActionFixing s τ1 c1 ∅ := fun l cr => by
    obtain ⟨T1, i, q, f⟩ := lv l
    obtain ⟨α, a⟩ := exists_action_on_level₂ l (κ := (continuousStabilizerAut _).subtype) (fun c => c.2.1) (fun c x => (c.2.2 x).2) fun c => cr.2 _ c.2.1
    refine ⟨T1, f, fun s τ c o c' n => ?_⟩
    obtain rfl := ((a ⟨c, continuous_and_preserves_marks o⟩).2 c').1 n
    obtain ⟨τ1, w⟩ := exists_action_on_tower_of_preserved_level o l q (fun x => ⟨fun m => show x ∈ l.O.toOpenSubgroup by simpa using cr.2 _ ((continuousStabilizerAut _).inv_mem (continuous_and_preserves_marks o)).1 _ m, cr.2 _ (continuous_and_preserves_marks o).1 x⟩) n
    exact ⟨τ1, _, rfl, w⟩
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨hj, ij, hπ, by rw [MonoidHom.range_eq_top.2 ho]; exact isOpen_univ, hk, hκ⟩
  have kc := continuous_action_of_isGaloisExtensionBy ex
  have kp : IsStableUnderAction κ (⋃₀ PlaceStabilizers Ω T.af) := fun e x => let ⟨_, o⟩ := te e; ((continuous_and_preserves_marks (s := (π e).toRingEquiv) o).2 x).2
  obtain ⟨C, -, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis (tg_top_and_center_trivial_of_ty ty).1
  obtain ⟨n, hn⟩ := c3 (U ⊓ (N.toOpenSubgroup ⊓ l₀.O.toOpenSubgroup))
  obtain ⟨l, e⟩ := hN (C n) fun x hx => (hn hx).2.1
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup := ⟨l.O.isOpen, e ▸ c2 n⟩
  rw [← e] at hn
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α₀, a₀⟩ := exists_action_on_level₂ l₀ kc kp fun e => iv.1.2 _ (kc e)
  obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kp ko
  have ai := fun e => ((a e).2 _).2 rfl
  have z := ((hasInfiniteOuterImageOnLevel_iff π fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a₀ e).2 d)).1 iv).2
  rw [← Subgroup.relIndex_comap] at z
  obtain ⟨T1, f, t⟩ := act l cr
  have iv' : IR.HasInfiniteOuterImageOnLevel j π l := (hasInfiniteOuterImageOnLevel_iff π fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a e).2 d)).2 ⟨cr, by
    rw [← Subgroup.relIndex_comap]
    exact Subgroup.relIndex_eq_zero_of_le_left (comap_conj_range_le_of_deeper_level l₀ l (fun x hx => (hn hx).2.2) ko (fun e => ((a₀ e).2 _).2 rfl) ai) z⟩
  refine ⟨l, fun x hx => (hn hx).1, iv', (nl_of_iv_of_towers l1 hc Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 _ κ l α hκ kp cr fun e => (a e).2).2 ι T1 f (fun e => ?_) iv'⟩
  obtain ⟨τ, o⟩ := te e
  obtain ⟨τ1, c1, u, v⟩ := t (π e).toRingEquiv τ _ o _ (ai e)
  exact ⟨τ1, DFunLike.coe_injective u ▸ v⟩
end ProPGrothendieck.SO
