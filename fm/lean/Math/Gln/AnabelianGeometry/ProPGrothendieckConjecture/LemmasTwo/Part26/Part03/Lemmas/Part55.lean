import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MotivicMarkedExtensions.T1.E
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
open ProPGrothendieck.CurveTowers.X.E (HasEnoughLayers)

def AuxiliaryCurveGroupStatement : Prop := ForallGaloisExtensionData fun p _ _ K κ _ P E _ _ _ _ _ _ _ _ _ _ M ι h j π => ∀ (Y : ClosedProPSurfaceGroup p) (q : P →* Y.Q) (R : Subgroup Y.Q → Prop), HyperbolicCurves.IsProPCurveGroup p ∅ (q.comp h) → HasEnoughLayers p R →
  (∀ S : OpenSubgroup Y.Q, R S → ∃ (O : OpenSubgroup P) (le : O.toSubgroup ≤ S.toSubgroup.comap q), CharacterConditionAlongHom p (Subgroup.inclusion le) (ActAlikeOnCohomology ι h j π O.toSubgroup)) →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] (φ : E →* E') (π' : E' →* (κ ≃ₐ[K] κ)), Continuous φ → Function.Surjective φ → φ.ker = (MaxProPUnramifiedKernel M ∅ p).map (j.comp h) → π'.comp φ = π → ActionsAgreeNearOne₂ j π ι h q.ker
theorem ez_of_l1_l2_gy_e2_sq_lu (l1 : L1) (l2 : X.E.L2) (gy : LayerAuxiliaryLemma) (e2 : E2) (sq : CenterlessWithSurfaceGroupLayers) (lu : LayerFromLayer) : AuxiliaryCurveGroupStatement := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji pc ps pk lo Y q t gh rt me E' _ _ _ _ φ π' fc fs fk fp
  subst fp
  have sq := (sq p g Ω P M h p2 gn mc).2
  obtain ⟨cv, hc, hs, hk, -⟩ := mc
  have al := cv.2.2.2.1
  have := compactSpace_Ge M
  have qc : Continuous q := (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 gh.2.1
  have qs : Function.Surjective q := .of_comp gh.2.2.1
  have fq := fc.isClosedMap.isQuotientMap fc fs
  have := fs.compactSpace fc
  obtain ⟨j', jc', ji', pk', je⟩ := exists_injective_quotient_hom_ker_eq_range hs qc qs jc ji fc fs (gh.2.2.2 ▸ fk) pk
  have lo' : Lo ι (q.comp h) j' π' := lo.imp fun S o γ a b => let ⟨e, c, d⟩ := o γ a b
    ⟨φ e, c, fun u => (d u).imp fun v w => ⟨w.1, by simp only [MonoidHom.comp_apply, je, w.2, map_mul, map_inv]⟩⟩
  have pc' : Continuous π' := fq.continuous_iff.2 pc
  refine Exists.imp (fun S o γ a e b => (o γ a (φ e) b).elim (qs.forall.2 fun y d => ⟨y, fun u => (d u).imp fun v w => ⟨w.1, fun z f => MonoidHom.mem_ker.2 (by
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv]; exact ji' (w.2.trans (by simp only [MonoidHom.comp_apply, je, f, map_mul, map_inv])))⟩⟩)) (e2 p Y.g K κ Ω Y.Q E' M ι _ j' π' Y.a Y.b p2 Y.sf gh jc' ji' pc' (.of_comp (g := φ) ps) pk' lo' fun O => ?_)
  classical
  clear gn lo'
  set π := π'.comp φ
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ jc ji pc pk
  have : j.range.Normal := pk ▸ inferInstance
  have : j'.range.Normal := pk' ▸ inferInstance
  obtain ⟨k', kc', ke'⟩ := e1_kap jc' ji'
  obtain ⟨B, rfl⟩ := gh.1.1
  obtain ⟨_, _, bs⟩ := e1_top Ω
  have lc : ∀ z, IsLocallyConstant fun γ : RingAut Ω => γ z := fun z => e1_loc z (bs.eventually_iff.2 ⟨{z}, trivial, fun γ o => o z (by simp)⟩)
  obtain ⟨k, kc, ke⟩ := e1_kap jc ji
  let A : Subgroup (RingAut Ω × E) :=
    { carrier := {x | (∀ z ∈ B, x.1 z = z) ∧ ExtendsImageOnConstants ι π x.1 x.2}
      one_mem' := ⟨fun _ _ => rfl, 1, fun _ => rfl, fun y => by simp⟩
      mul_mem' := fun {x y} ⟨a, g, c, d⟩ ⟨a', g', c', d'⟩ => ⟨fun z o => (congrArg x.1 (a' z o)).trans (a z o), g * g', fun z => (congrArg x.1 (c' z)).trans (c _),
        fun z => by rw [Prod.snd_mul, map_mul, AlgEquiv.mul_apply, d, d']; rfl⟩
      inv_mem' := fun {x} ⟨a, g, c, d⟩ => ⟨fun z o => x.1.symm_apply_eq.2 (a z o).symm, g⁻¹, fun z => x.1.symm_apply_eq.2 (by rw [c]; exact congrArg _ (g.apply_symm_apply z).symm),
        fun z => g.eq_symm_apply.2 (by rw [← d, ← AlgEquiv.mul_apply, ← map_mul]; simp)⟩ }
  have c1 : Continuous fun x : A => x.1.1 := continuous_subtype_val.fst
  have c2 : Continuous fun x : A => x.1.2 := continuous_subtype_val.snd
  have h1 : ∀ x : A, ∀ z ∈ adjoin (PadicAlgCl p) (B : Set Ω), x.1.1 z ∈ adjoin (PadicAlgCl p) (B : Set Ω) := by
    rintro ⟨x, a, g, c, _⟩ z o
    exact (adjoin_le_iff (T := ((adjoin (PadicAlgCl p) (B : Set Ω)).toSubfield.comap (x.1 : Ω →+* Ω)).toIntermediateField
      fun c' => show x.1 _ ∈ adjoin (PadicAlgCl p) (B : Set Ω) from (c c').symm ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun z o => show x.1 z ∈ adjoin (PadicAlgCl p) (B : Set Ω) from (a z o).symm ▸ subset_adjoin _ _ o) o
  obtain ⟨ρ, rc, re⟩ := e1_act gh ((MonoidHom.fst _ _).comp A.subtype) h1 (fun x z => (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 x.2.2).1 z).mpr) fun z => (lc z).comp_continuous c1
  obtain ⟨σ, sc, se⟩ := exists_continuous_mulAut_action_representing cv hc hs hk ((MonoidHom.fst _ _).comp A.subtype) h1 (fun x z => (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 x.2.2).1 z).mpr) fun z => (lc z).comp_continuous c1
  replace re : ∀ (a : A) c, ActsByRelation (q.comp h) a.1.1 c ↔ ∀ y, c y (ρ a y) := re
  replace se : ∀ (a : A) c, ActsByRelation h a.1.1 c ↔ ∀ y, c y (σ a y) := se
  let σ' : A →* MulAut P := k.comp ((MonoidHom.snd _ _).comp A.subtype)
  have sc' : Continuous fun z : A × P => σ' z.1 z.2 := kc.comp (c2.prodMap continuous_id)
  let ρ' : A →* MulAut Y.Q := k'.comp (φ.comp ((MonoidHom.snd _ _).comp A.subtype))
  have rc' : Continuous fun z : A × Y.Q => ρ' z.1 z.2 := kc'.comp ((fc.comp c2).prodMap continuous_id)
  have cp : ∀ a y, q (σ a y) = ρ a (q y) ∧ q (σ' a y) = ρ' a (q y) := fun a y => ⟨(se a fun y z => q z = ρ a (q y)).1 ((re a fun y z => z = ρ a y).2 fun _ => rfl) y,
    ji' ((je _).trans ((congrArg φ (ke a.1.2 y)).trans (by rw [map_mul, map_mul, map_inv, ← je]; exact (ke' _ _).symm)))⟩
  let D : Subgroup A := σ.eqLocus σ' ⊓ ⨅ c : ℚ_[p], (MulAction.stabilizer (RingAut Ω) (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c))).comap ((MonoidHom.fst _ _).comp A.subtype)
  have dm : ∀ x : A, x ∈ D ↔ (∀ y, σ x y = σ' x y) ∧ ∀ c : ℚ_[p], x.1.1 (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c) :=
    fun x => and_congr MulEquiv.ext_iff Subgroup.mem_iInf
  have cl : ∀ {X Z : Type} [TopologicalSpace X] {f f' : X → Z}, IsLocallyConstant f → IsLocallyConstant f' → IsClosed {x | f x = f' x} := fun a b =>
    ⟨(a.prodMk b) {z | z.1 = z.2}ᶜ⟩
  have : CompactSpace D := by
    obtain ⟨C, cc, cm⟩ := e1_cpt (p := p) bs (B : Set Ω)
    have ac : IsClosed (A : Set (RingAut Ω × E)) := by
      have : (A : Set (RingAut Ω × E)) = (⋂ z ∈ B, {x | x.1 z = z}) ∩ ((⋂ z, {x | IsAlgebraic (PadicAlgCl p) (x.1 z) = IsAlgebraic (PadicAlgCl p) z}) ∩
          ⋂ y, {x | algebraMap _ Ω (ι (π x.2 y)) = x.1 (algebraMap _ Ω (ι y))}) := Set.ext fun x => by
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, ← compatible_iff_isAlgebraic_eq_and_algebraMap_eq]; rfl
      have l := fun z => (lc z).comp_continuous (continuous_fst (Y := E))
      rw [this]
      exact (isClosed_biInter fun z _ => cl (l z) (.const _)).inter ((isClosed_iInter fun z => cl ((l z).comp (IsAlgebraic (PadicAlgCl p))) (.const (IsAlgebraic (PadicAlgCl p) z))).inter
        (isClosed_iInter fun y => cl (((e1_gal y).comp_continuous (pc.comp continuous_snd)).comp fun w => algebraMap _ Ω (ι w)) (l (algebraMap _ Ω (ι y)))))
    have dc : IsClosed (D : Set A) := by
      have : (D : Set A) = (⋂ y, {x | σ x y = σ' x y}) ∩ ⋂ c : ℚ_[p], {x | x.1.1 (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)} :=
        Set.ext fun x => by simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, ← dm]; rfl
      rw [this]
      exact (isClosed_iInter fun y => isClosed_eq (sc.comp (Continuous.prodMk_left y)) (sc'.comp (Continuous.prodMk_left y))).inter
        (isClosed_iInter fun c => cl ((lc _).comp_continuous c1) (.const _))
    exact isCompact_iff_compactSpace.1 ((ac.isClosedEmbedding_subtypeVal.isCompact_preimage (cc.prod isCompact_univ)).of_isClosed_subset dc
      fun x o => ⟨cm _ x.2.1 ((dm x).1 o).2, trivial⟩)
  have cj : MulAut.conj.range ≤ (σ.comp D.subtype).range := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ := hs q
    have f : ∀ c, u.1 (algebraMap (PadicAlgCl p) Ω c) = algebraMap _ Ω c := fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c)
    let x : A := ⟨(u.1.toRingEquiv, j (h u)), fun z o => u.1.commutes ⟨z, subset_adjoin _ _ o⟩, 1, f, fun y => by
      rw [show π (j (h u)) = 1 from (pk ▸ ⟨_, rfl⟩ : j (h u) ∈ π.ker)]; rfl⟩
    have e := (se x fun y z => z = h u * y * (h u)⁻¹).1 fun v => ⟨u * v * u⁻¹, fun z => congrArg (fun w => u.1 (v.1 w)) (u.1.symm_apply_apply z), by simp⟩
    exact ⟨⟨x, (dm x).2 ⟨fun y => ji (by rw [e]; exact (by simp : _ = _).trans (ke (j (h u)) y).symm), fun c => f _⟩⟩, MulEquiv.ext e⟩
  have se' : σ.comp D.subtype = σ'.comp D.subtype := MonoidHom.ext fun x => x.2.1
  have cj' : MulAut.conj.range ≤ (ρ.comp D.subtype).range := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := qs y
    obtain ⟨x, o⟩ := cj ⟨y, rfl⟩
    exact ⟨x, MulEquiv.ext (qs.forall.2 fun z => (cp x z).1.symm.trans ((congrArg (fun w : MulAut P => q (w z)) o).trans (by simp)))⟩
  obtain ⟨S₀, lo⟩ := lo
  have gy' : ∀ O : OpenSubgroup Y.Q, 5 ≤ O.toSubgroup.index → ActsIrreduciblyOnLayer p (cs (ρ.comp D.subtype).range) O.toSubgroup ∧ DetectsOrderPTranslations p (cs (ρ.comp D.subtype).range) O.toSubgroup := fun O o => by
    refine e1_mono ?_ (gy p Ω Y _ _ gh O o (S₀ ∪ B))
    rintro f ⟨γ, q, f1, f2, f3⟩
    obtain ⟨e, pa, xr⟩ := lo γ (fun z o => f1 z (Finset.mem_union_left _ o)) f2
    let x : A := ⟨(γ, e), fun z o => f1 z (Finset.mem_union_right _ o), pa⟩
    exact ⟨MulAut.conj q * ρ x, mul_mem (cj' ⟨q, rfl⟩) ⟨⟨x, (dm x).2 ⟨fun y => ji (((se x _).1 xr y).trans (ke e y).symm), f2⟩⟩, rfl⟩, funext fun y => ((re x _).1 f3 y).symm⟩
  have ak := irreducible_layers_group_statement l1 l2 p Y A D ρ ρ' D.subtype rc rc' continuous_subtype_val
    (MonoidHom.ext fun x => MulEquiv.ext (qs.forall.2 fun y => (cp x y).1.symm.trans ((congrArg q (((dm x).1 x.2).1 y)).trans (cp x y).2))) cj' t rt gy' (fun S o s => ?_) O
  · obtain ⟨W, w, s⟩ := (mem_nhds_induced _ _ _).1 ak
    obtain ⟨W₁, w₁, W₂, w₂, s'⟩ := mem_nhds_prod_iff.1 w
    obtain ⟨S, -, s₁⟩ := bs.mem_iff.1 w₁
    obtain ⟨W', s₂, o, i⟩ := mem_nhds_iff.1 w₂
    obtain ⟨U, s₃⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o i
    refine ⟨S ∪ B, ⟨U.toSubgroup.map φ, (MonoidHom.isOpenQuotientMap_of_isQuotientMap fq).isOpenMap _ U.isOpen⟩, ?_⟩
    rintro γ _ ⟨e, eu, rfl⟩ f pa
    let x : A := ⟨(γ, e), fun z o => f z (Finset.mem_union_right _ o), pa⟩
    refine (re x _).2 fun y c hc y' z z' e1 e2 e3 _ => ?_
    exact s (a := x) (s' ⟨s₁ fun z o => f z (Finset.mem_union_left _ o), s₂ (s₃ eu)⟩) c hc y' z z' (e1 ▸ e2.symm) (ji' (e3.trans (ke' (φ e) _).symm)) rfl
  · obtain ⟨O, le, l₀, n, c, bl⟩ := me S o
    obtain ⟨a, b, sf⟩ := sq O p Fact.out
    let r : S.toSubgroup.comap q →* S.toSubgroup := q.subgroupComap _
    have cr : Continuous r := (qc.comp continuous_subtype_val).subtype_mk _
    refine lu p Y P A D q σ σ' ρ ρ' D.subtype O S (r.comp (Subgroup.inclusion le)) _ a b qc qs sc sc' cp continuous_subtype_val se' cj sf (fun _ => rfl) (gy' S s).1 (gy' S s).2
      ⟨l₀, n, c, fun l hl => (bl (l.comp r) (hl.comp cr)).mono fun m ⟨θ, ψ, t1, t2, T, U, al⟩ => ⟨θ, ψ, t1, t2, ?_⟩⟩
    have ok := isOpen_ker_of_eq_primitiveRoot_pow_appr (l := l₀ * ((l.comp r).comp (Subgroup.inclusion le)) ^ p ^ n) (c.mul (((hl.comp cr).comp (continuous_subtype_val.subtype_mk _)).pow _)) t1 (ψ := ψ) fun y => by
      rw [t2]; simp
    filter_upwards [e1_ker sc O ok, (c1.tendsto 1).eventually (bs.mem_of_mem (i := T) trivial), (c2.tendsto 1).eventually U.mem_nhds_one] with x a1 a2 a3 c hc y z z' e1 e2 e3
    exact (se x _).1 (al _ _ a3 a2 x.2.2) y c hc y z z' rfl e1.symm (e2 ▸ ke _ _) (a1 y z e1 e3)
theorem lf_of (l1 : L1) (l2 : X.E.L2) (gy : LayerAuxiliaryLemma) (e2 : E2) (sq : CenterlessWithSurfaceGroupLayers) (lu : LayerFromLayer) (pc : ProPQuotientCocyclesPass) (fb : EnoughRamifiedLayers) (ci : TailsGiveRigidCharacters₂) (ob : O0) : LF := by
  rintro p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc πs πk lo hC ⟨v, gv⟩ mt
  have := normal_map_proPKernel (p := p) (j := j) (π := π) ⟨jc, ji, πc, πs, πk⟩
  have : IsClosed (((B.ProPQuotientKernel p ⊤).map j : Subgroup E) : Set E) := ((c1_cl (p := p)).isCompact.image jc).isClosed
  obtain ⟨a, b, sf⟩ := (sq p g Ω P M h p2 gn mc).2 ⊤ p Fact.out
  have : CompactSpace (⊤ : OpenSubgroup P).toSubgroup := isCompact_iff_compactSpace.1 (⊤ : OpenSubgroup P).isClosed.isCompact
  obtain ⟨Y, r, -, rc, rs, rk, -⟩ := pc p _ _ a b p2 sf
  let q : P →* Y.Q := r.comp ((MonoidHom.id P).codRestrict _ fun _ => trivial)
  have qc : Continuous q := rc.comp (continuous_id.subtype_mk _)
  have qk : q.ker = (MaxProPUnramifiedKernel M ∅ p).map h := by
    rw [← T1.M.proPKernel_top_eq_map_maxProPUnramifiedKernel mc, B.ProPQuotientKernel, B.st_lq]
    exact le_antisymm (fun d o => Subgroup.mem_map.2 ⟨⟨d, trivial⟩, rk.le o, rfl⟩) (Subgroup.map_le_iff_le_comap.2 fun e o => rk.ge o)
  have gh : HyperbolicCurves.IsProPCurveGroup p ∅ (q.comp h) := ⟨mc.1, qc.comp mc.2.1, (show Function.Surjective q from fun y => (rs y).elim fun d o => ⟨d, o⟩).comp mc.2.2.1, by
    rw [← MonoidHom.comap_ker, qk]
    exact Subgroup.comap_map_eq_self (mc.2.2.2.1.trans_le (sInf_le_sInf fun U o => ⟨o.1, o.2.1, fun _ _ _ => trivial, o.2.2.2⟩))⟩
  obtain ⟨T, hT, ci⟩ := ci p g Ω P M h p2 gn mc K κ E ι j π jc ji πc πs πk lo mt
  refine (qk.trans (T1.M.proPKernel_top_eq_map_maxProPUnramifiedKernel mc).symm) ▸ ez_of_l1_l2_gy_e2_sq_lu l1 l2 gy e2 sq lu p g Ω P M h p2 gn mc K κ E ι j π jc ji πc πs πk lo Y q _ gh (fb p g Ω P M h p2 gn mc v Y q gv gh) (fun S ra => ?_) (E ⧸ (B.ProPQuotientKernel p ⊤).map j) (QuotientGroup.mk' _) (QuotientGroup.lift _ π ((Subgroup.map_le_range ..).trans πk.ge)) continuous_quotient_mk' (QuotientGroup.mk'_surjective _)
    (by rw [QuotientGroup.ker_mk', ← Subgroup.map_map, T1.M.proPKernel_top_eq_map_maxProPUnramifiedKernel mc]) rfl
  obtain ⟨O, le, e, k, ec, o⟩ := ob p g Ω P M h p2 gn mc hC v gv T (S.comap q qc) hT (qk ▸ Subgroup.ker_le_comap q _) fun y => (ra (q y)).imp fun u i => ⟨i.1, show q _ ∈ S.toSubgroup by rw [map_mul, map_inv]; exact i.2⟩
  exact ⟨O, le, e, k, ec, fun l c => (o l c).mono fun m ⟨θ, ψ, a, b, t⟩ => ⟨θ, ψ, a, b, ci O ψ t⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
