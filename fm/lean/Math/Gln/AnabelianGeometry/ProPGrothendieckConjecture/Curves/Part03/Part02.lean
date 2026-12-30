import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)

theorem e1_mono {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G G' : Set (Q → Q)} (s : G ⊆ G') {O : Subgroup Q} (o : ActsIrreduciblyOnLayer p G O ∧ DetectsOrderPTranslations p G O) : ActsIrreduciblyOnLayer p G' O ∧ DetectsOrderPTranslations p G' O := by
  have t : HomologyTrivialStabilizer₂ p G O ⊆ HomologyTrivialStabilizer₂ p G' O := fun k ⟨⟨c, a, b⟩, d⟩ => ⟨⟨c, s a, b⟩, d⟩
  obtain ⟨⟨ψ, a, b, c⟩, d⟩ := o
  refine ⟨⟨ψ, a, b, fun W x y z => c W x y fun k o => z k (t o)⟩, fun ζ x y z => ?_⟩
  obtain ⟨ψ, N, A, B, a, b, c, e, f⟩ := d ζ x y z
  exact ⟨ψ, N, A, B, a, b, c, fun k o => t (e k o), f⟩

theorem e1_grp (l1 : L1) (l2 : L2) (rd : DeeperRetractionLayers) : ForAllActionsAgreeingOnCompact fun p _ Y _ _ _ ρ ρ' G => ∀ t, IsRetractionOfRank Y.g t → (∀ O : OpenSubgroup Y.Q, 5 ≤ O.toSubgroup.index → ActsIrreduciblyOnLayer p (cs G) O.toSubgroup ∧ DetectsOrderPTranslations p (cs G) O.toSubgroup) →
    (∀ S : OpenSubgroup Y.Q, S.toSubgroup.map t = t.range → ∃ O ≤ S, ContainsCharacterBall p (ActionPairRelation O.toSubgroup · ρ ρ')) → ∀ O : OpenSubgroup Y.Q, ActionPairRelation (p := p) O.toSubgroup 1 ρ ρ' := by
  intro p _ Y A D _ _ _ _ _ _ _ ρ ρ' i c c' ci e n t rt gy me O
  have l : ∀ O S S' : OpenSubgroup Y.Q, O ≤ S → O ≤ S' → 5 ≤ S'.toSubgroup.index → ContainsCharacterBall p (ActionPairRelation O.toSubgroup · ρ ρ') → ActionPairRelation (p := p) S.toSubgroup 1 ρ ρ' := fun O S S' a a' b d => by
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
    have g := gy O (b.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le a')))
    exact l1 p Y A D ρ ρ' i c c' ci e n O g.1 g.2 d S a
  obtain ⟨S, -, -, s⟩ := rd p Y t ⊤ rt t.range_eq_map.symm
  obtain ⟨O', a, b⟩ := l2 p Y A D ρ ρ' i c c' ci e n t rt (fun S o => by
    obtain ⟨S', a, b, s⟩ := rd p Y t S rt o
    obtain ⟨O, d, f⟩ := me S' b
    exact l O S S' (d.trans a) d s f) (O ⊓ S)
  exact l O' O S (a.trans inf_le_left) (a.trans inf_le_right) s b

theorem e1_ker {A Q R : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Monoid R]
    {ρ : A →* MulAut Q} (c : Continuous fun z : A × Q => ρ z.1 z.2) (O : OpenSubgroup Q) {ψ : O.toSubgroup →* R} (o : IsOpen (ψ.ker : Set O.toSubgroup)) :
    ∀ᶠ a in 𝓝 1, ∀ y z : O.toSubgroup, z = ρ a y → ψ z = 1 → ψ y = 1 := by
  let V := ψ.ker.map O.toSubgroup.subtype
  have v : IsOpen (V : Set Q) := O.isOpen.isOpenMap_subtype_val _ o
  have : ∀ᶠ a in 𝓝 (1 : A), ∀ z ∈ (V : Set Q), ρ a⁻¹ z ∈ V := (V.isClosed_of_isOpen v).isCompact.eventually_forall_of_forall_eventually fun z hz =>
    (v.preimage (c.comp (continuous_inv.prodMap continuous_id))).mem_nhds (by simpa using hz)
  refine this.mono fun a h y z e k => ?_
  obtain ⟨w, x, f⟩ := h z ⟨z, k, rfl⟩
  rwa [show y = w from Subtype.ext (by rw [e] at f; simpa using f.symm)]

theorem e1_of (l1 : L1) (l2 : L2) (gy : LayerAuxiliaryLemma) (rd : DeeperRetractionLayers) : E1 := by
  intro p _ g K κ Ω Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M ι h j π a b p2 sf gh jc ji pc _ pk lo t rt me O
  classical
  have : T2Space Q := .of_injective_continuous ji jc
  have al := gh.1.2.2.2.1
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ jc ji pc pk
  have : j.range.Normal := pk ▸ inferInstance
  let Y : ClosedProPSurfaceGroup p :=
    { Q := Q, g := g, a := a, b := b, odd := p2, sf := sf
      pro := fun U => by
        obtain ⟨N, -, -, ⟨e, he⟩, s⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M (C := ∅) (p := p) ⟨gh.2.1, gh.2.2.1, gh.2.2.2.ge, gh.2.2.2 ▸ normal_map_Nu M ∅ p⟩ U U.isOpen U.one_mem
        exact exists_eq_pow_of_dvd_prime_pow Fact.out (he ▸ Subgroup.index_dvd_of_le s) }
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
  obtain ⟨ρ, rc, re⟩ := e1_act gh ((MonoidHom.fst _ _).comp A.subtype) (fun ⟨x, a, g, c, _⟩ z o => (adjoin_le_iff (T := ((adjoin (PadicAlgCl p) (B : Set Ω)).toSubfield.comap (x.1 : Ω →+* Ω)).toIntermediateField
      fun c' => show x.1 _ ∈ adjoin (PadicAlgCl p) (B : Set Ω) from (c c').symm ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun z o => show x.1 z ∈ adjoin (PadicAlgCl p) (B : Set Ω) from (a z o).symm ▸ subset_adjoin _ _ o) o)
    (fun x z => (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 x.2.2).1 z).mpr) fun z => (lc z).comp_continuous c1
  replace re : ∀ (a : A) c, ActsByRelation h a.1.1 c ↔ ∀ y, c y (ρ a y) := re
  let ρ' : A →* MulAut Q := k.comp ((MonoidHom.snd _ _).comp A.subtype)
  have rc' : Continuous fun z : A × Q => ρ' z.1 z.2 := kc.comp (c2.prodMap continuous_id)
  let D : Subgroup A := ρ.eqLocus ρ' ⊓ ⨅ c : ℚ_[p], (MulAction.stabilizer (RingAut Ω) (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c))).comap ((MonoidHom.fst _ _).comp A.subtype)
  have dm : ∀ x : A, x ∈ D ↔ (∀ y, ρ x y = ρ' x y) ∧ ∀ c : ℚ_[p], x.1.1 (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c) :=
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
      have : (D : Set A) = (⋂ y, {x | ρ x y = ρ' x y}) ∩ ⋂ c : ℚ_[p], {x | x.1.1 (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)} :=
        Set.ext fun x => by simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, ← dm]; rfl
      rw [this]
      exact (isClosed_iInter fun y => isClosed_eq (rc.comp (Continuous.prodMk_left y)) (rc'.comp (Continuous.prodMk_left y))).inter
        (isClosed_iInter fun c => cl ((lc _).comp_continuous c1) (.const _))
    exact isCompact_iff_compactSpace.1 ((ac.isClosedEmbedding_subtypeVal.isCompact_preimage (cc.prod isCompact_univ)).of_isClosed_subset dc
      fun x o => ⟨cm _ x.2.1 ((dm x).1 o).2, trivial⟩)
  have cj : MulAut.conj.range ≤ (ρ.comp D.subtype).range := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ := gh.2.2.1 q
    have f : ∀ c, u.1 (algebraMap (PadicAlgCl p) Ω c) = algebraMap _ Ω c := fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c)
    let x : A := ⟨(u.1.toRingEquiv, j (h u)), fun z o => u.1.commutes ⟨z, subset_adjoin _ _ o⟩, 1, f, fun y => by
      rw [show π (j (h u)) = 1 from (pk ▸ ⟨_, rfl⟩ : j (h u) ∈ π.ker)]; rfl⟩
    have e := (re x fun y z => z = h u * y * (h u)⁻¹).1 fun v => ⟨u * v * u⁻¹, fun z => congrArg (fun w => u.1 (v.1 w)) (u.1.symm_apply_apply z), by simp⟩
    exact ⟨⟨x, (dm x).2 ⟨fun y => ji (by rw [e]; exact (by simp : _ = _).trans (ke (j (h u)) y).symm), fun c => f _⟩⟩, MulEquiv.ext e⟩
  obtain ⟨S₀, lo⟩ := lo
  have ak := e1_grp l1 l2 rd p Y A D ρ ρ' D.subtype rc rc' continuous_subtype_val (MonoidHom.ext fun x => x.2.1) cj t rt (fun O o => e1_mono ?_ (gy p Ω Y _ h gh O o (S₀ ∪ B))) (fun S o => ?_) O
  · obtain ⟨W, w, s⟩ := (mem_nhds_induced _ _ _).1 ak
    obtain ⟨W₁, w₁, W₂, w₂, s'⟩ := mem_nhds_prod_iff.1 w
    obtain ⟨S, -, s₁⟩ := bs.mem_iff.1 w₁
    obtain ⟨W', s₂, o, i⟩ := mem_nhds_iff.1 w₂
    obtain ⟨U, s₃⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o i
    refine ⟨S ∪ B, U.toOpenSubgroup, fun γ e eu f pa => ?_⟩
    let x : A := ⟨(γ, e), fun z o => f z (Finset.mem_union_right _ o), pa⟩
    refine (re x _).2 fun y c hc y' z z' e1 e2 e3 _ => ?_
    exact s (a := x) (s' ⟨s₁ fun z o => f z (Finset.mem_union_left _ o), s₂ (s₃ eu)⟩) c hc y' z z' (e1 ▸ e2.symm) (ji (e3.trans (ke e _).symm)) rfl
  · rintro f ⟨γ, q, f1, f2, f3⟩
    obtain ⟨e, pa, xr⟩ := lo γ (fun z o => f1 z (Finset.mem_union_left _ o)) f2
    let x : A := ⟨(γ, e), fun z o => f1 z (Finset.mem_union_right _ o), pa⟩
    exact ⟨MulAut.conj q * ρ x, mul_mem (cj ⟨q, rfl⟩) ⟨⟨x, (dm x).2 ⟨fun y => ji (((re x _).1 xr y).trans (ke e y).symm), f2⟩⟩, rfl⟩, funext fun y => ((re x _).1 f3 y).symm⟩
  · obtain ⟨O, le, l₀, n, c, bl⟩ := me S o
    refine ⟨O, le, l₀, n, c, fun l hl d => (bl l hl d).mono fun m ⟨θ, ψ, t1, t2, S, U, al⟩ => ⟨θ, ψ, t1, t2, ?_⟩⟩
    filter_upwards [e1_ker rc O (isOpen_ker_of_eq_primitiveRoot_pow_appr hl t1 t2), (c1.tendsto 1).eventually (bs.mem_of_mem (i := S) trivial), (c2.tendsto 1).eventually U.mem_nhds_one] with x a1 a2 a3 c hc y z z' e1 e2 e3
    exact (re x _).1 (al _ _ a3 a2 x.2.2) y c hc y z z' rfl e1.symm (e2 ▸ ke _ _) (a1 y z e1 e3)
end ProPGrothendieck.CurveTowers
