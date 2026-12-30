import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
theorem h1_grp (fo : GroupTupleLemma) (sm : BallToAllCharacters) (l0 : L0) {p : ℕ} [Fact p.Prime] {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {r} {x : Fin (r + 2) → Q}
    (fe : IsFreeProPOn₂ p x) {J : Set Q} (l : TowerLevels₃.ProPLevel p J) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (D : Subgroup A) [CompactSpace D] {ρ ρ' : A →* MulAut Q} (c : Continuous fun z : A × Q => ρ z.1 z.2)
    (c' : Continuous fun z : A × Q => ρ' z.1 z.2) (e : ∀ d ∈ D, ρ d = ρ' d) (k : ∀ a, (∀ y ∈ l.O, ρ a y ∈ l.O) ∧ ∀ y ∈ J, ρ a y ∈ J) (k' : ∀ a, (∀ y ∈ l.O, ρ' a y ∈ l.O) ∧ ∀ y ∈ J, ρ' a y ∈ J)
    (inn : ∀ y ∈ l.O, ∃ d ∈ D, ρ d = MulAut.conj y) {G} (g : ActsIrreduciblyOnLayer p G ⊤ ∧ DetectsOrderPTranslations p G ⊤) (lg : ∀ f ∈ G, ∃ d ∈ D, ∃ q, ∀ u v : l.O.toSubgroup, v.1 = ρ d u → f (l.q u) = q * l.q v * q⁻¹)
    {O : OpenSubgroup Q} (le : O ≤ l.O.toOpenSubgroup) (bl : ContainsCharacterBall p (ActionPairRelation O.toSubgroup · ρ ρ')) :
    ∀ᶠ a in 𝓝 1, ∀ m : HomSpace p l.O.toSubgroup, (∀ y, y.1 ∈ J → m y = 1) → ∀ y z z' : l.O.toSubgroup, z.1 = ρ a y → z'.1 = ρ' a y → m z = m z' := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  obtain ⟨_, w, fw⟩ := fo p Q r x l.Y.odd fe l.O.toOpenSubgroup
  have rs : ∀ ρ : A →* MulAut Q, (Continuous fun z : A × Q => ρ z.1 z.2) → (∀ a, (∀ y ∈ l.O, ρ a y ∈ l.O) ∧ ∀ y ∈ J, ρ a y ∈ J) → ∃ (σ : A →* MulAut l.O.toSubgroup) (κ : A →* MulAut l.Y.Q),
      (Continuous fun z : A × l.O.toSubgroup => σ z.1 z.2) ∧ (∀ a y, (σ a y).1 = ρ a y) ∧ ∀ a y, κ a (l.q y) = l.q (σ a y) := fun ρ c k => by
    obtain ⟨g, hg⟩ := l1_res ρ l.O.toSubgroup ⊤ fun a _ => (k a).1
    let σ := g.comp ((MonoidHom.id A).codRestrict ⊤ fun _ => trivial)
    have s : ∀ a y, (σ a y).1 = ρ a y := fun a => hg ⟨a, trivial⟩
    have t : Continuous fun z : A × l.O.toSubgroup => σ z.1 z.2 := continuous_induced_rng.2 ((c.comp (continuous_id.prodMap continuous_subtype_val)).congr fun z => (s _ _).symm)
    obtain ⟨κ, o⟩ := e1_desc l.q l.sur σ fun a u m => l.ker.ge (klA (J := Subtype.val ⁻¹' J) (J' := Subtype.val ⁻¹' J) (σ a).toMonoidHom (t.comp (Continuous.prodMk_right a)) (fun y i => show (σ a y).1 ∈ J from s a y ▸ (k a).2 _ i) (l.ker.le m))
    exact ⟨σ, κ, t, s, o⟩
  obtain ⟨σ, κ, s1, s2, s3⟩ := rs ρ c k
  obtain ⟨σ', κ', t1, t2, t3⟩ := rs ρ' c' k'
  have cj : MulAut.conj.range ≤ (κ.comp D.subtype).range := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ := l.sur q
    obtain ⟨d, m, o⟩ := inn y y.2
    exact ⟨⟨d, m⟩, MulEquiv.ext (l.sur.forall.2 fun z => (s3 d z).trans (by rw [show σ d z = y * z * y⁻¹ from Subtype.ext (by rw [s2, o]; rfl)]; simp))⟩
  replace g := e1_mono (G' := cs (κ.comp D.subtype).range) (fun f m => by
    obtain ⟨d, i, q, o⟩ := lg f m
    exact ⟨MulAut.conj q * κ d, mul_mem (cj ⟨q, rfl⟩) ⟨⟨d, i⟩, rfl⟩, funext (l.sur.forall.2 fun y => by rw [o y _ (s2 d y), ← s3]; rfl)⟩) g
  let ε := Subgroup.subgroupOfEquivOfLe (show O.toSubgroup ≤ l.O.toSubgroup from le)
  have h2 : Continuous ε.symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
  refine (h1_core (P := l.O.toSubgroup) fo sm l0 fw l.Y D s1 t1 (fun d m => MulEquiv.ext fun y => Subtype.ext (by rw [s2, t2, e d m])) l.con l.sur s3 t3 cj g.1 g.2 (O.comap l.O.toSubgroup.subtype continuous_subtype_val)
    (containsCharacterBall_of_comp ε ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) h2 (fun ψ (m : ActionPairRelation _ ψ ρ ρ') => Eventually.mono m fun a x f n y z z' u v w =>
      x _ (cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 (fun _ => rfl) n) (ε y) (ε z) (ε z') ((congrArg Subtype.val u).trans (s2 _ _)) ((congrArg Subtype.val v).trans (t2 _ _)) w) bl)).mono fun a o m i y z z' u v => ?_
  obtain ⟨n, n1, n2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q m.toMonoidHom l.con l.sur m.continuous fun y j => PadicInt.ext_of_toZModPow.1 fun n => by
    let t := (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp m.toMonoidHom
    have : y ∈ t.ker := Subgroup.mem_sInf.1 (l.ker.le j) t.ker ⟨inferInstance, ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp_continuous m.continuous).isOpen_fiber 0, fun q a b => (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (n := n)
      (b.trans (by rw [Subgroup.index_ker]; simpa using t.range.card_subgroup_dvd_card))), fun y j => (congrArg (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative (i y j)).trans (map_one _)⟩
    exact (show PadicInt.toZModPow n (m y).toAdd = 0 from this).trans (map_zero (PadicInt.toZModPow n)).symm
  have := o ⟨n, n1⟩ (l.q y)
  rw [s3, t3, ← Subtype.ext (u.trans (s2 _ _).symm), ← Subtype.ext (v.trans (t2 _ _).symm)] at this
  exact (n2 _).symm.trans (this.trans (n2 _))
theorem h1_act {p : ℕ} [Fact p.Prime] {Ω A Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {M : IntermediateField (PadicAlgCl p) Ω} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group Q] [TopologicalSpace Q] [T2Space Q] {h : Ge M →* Q} {C} (gh : HyperbolicCurves.IsProPCurveGroup p C h) (φ : A →* RingAut Ω)
    (h1 : ∀ a, ∀ z ∈ M, φ a z ∈ M) (h2 : ∀ a z, IsAlgebraic (PadicAlgCl p) z → IsAlgebraic (PadicAlgCl p) (φ a z)) (h3 : ∀ z, IsLocallyConstant (φ · z)) (h4 : ∀ a, ∃ α : MulAut Q, ActsByRelation h (φ a) (α · = ·)) :
    ∃ ρ : A →* MulAut Q, (Continuous fun z : A × Q => ρ z.1 z.2) ∧ ∀ a c, ActsByRelation h (φ a) c ↔ ∀ y, c y (ρ a y) := by
  obtain ⟨cv, hc, hs, -⟩ := gh
  have := cv.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨r, e⟩ := exists_conj_action M φ h1 h2
  have c : ∀ a z, φ a⁻¹ (φ a z) = z := fun a z => by rw [map_inv]; exact (φ a).symm_apply_apply z
  have rc : Continuous fun z : A × Ge M => r z.1 z.2 := by
    refine continuous_induced_rng.2 (e1_cont _ fun t z => ?_)
    filter_upwards [((h3 z).comp_continuous continuous_fst.inv).eventually_eq t,
      ((e1_gal (φ t.1⁻¹ z)).comp_continuous (continuous_subtype_val.comp continuous_snd)).eventually_eq t,
      ((h3 (t.2.1 (φ t.1⁻¹ z))).comp_continuous continuous_fst).eventually_eq t] with s a b c
    simp only [Function.comp, e, Pi.inv_apply] at a b c ⊢
    rw [a, b, c]
  have w : ∀ a k, ActsByRelation h (φ a) k → ∀ u, k (h u) (h (r a u)) := fun a k x u => by
    obtain ⟨v, o, x⟩ := x u
    rwa [show r a u = v from Subtype.ext (AlgEquiv.ext ((φ a).surjective.forall.2 fun z => by rw [e, c, o]))]
  obtain ⟨ρ, hρ⟩ := e1_desc h hs r fun a u hu => (h4 a).elim fun α x => (w a _ x u).symm.trans ((congrArg α hu).trans (map_one α))
  exact ⟨ρ, h1_ind hc hs rc hρ, fun a k => ⟨fun x => hs.forall.2 fun u => (hρ a u).symm ▸ w a k x u, fun x u => ⟨r a u, fun z => by rw [e, c], hρ a u ▸ x _⟩⟩⟩
theorem h1_of (fo : GroupTupleLemma) (sm : BallToAllCharacters) (l0 : L0) (fl : CuspFillingLemma) : H1 := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji pc _ pk cu lo ge S O nc le bl
  classical
  have ui := UI_of_UG2 HyperbolicCurves.isomorphismGeometricOverBase_and_examples.2.2
  have nt := group_statement_of_layer_independence HyperbolicCurves.nonhyperellipticGenusSixCondition_holds HyperbolicCurves.t9_holds HyperbolicCurves.twistedCanonical_holds IR.normalSubgroupsSpanEqually_holds ui
  obtain ⟨gh, -⟩ := q2_gh mc
  obtain ⟨T, mT, ka⟩ := fieldMapsAct_holds p Ω Q M C r x h 𝓘 hp fe mc
  obtain ⟨l, L, kL, rfl, f1, gL, f2, f3⟩ := fl p Ω Q M C r x h 𝓘 hp fe mc ge S
  have al := gh.1.2.2.2.1
  obtain ⟨T₁, nb⟩ : ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ κ : Q → Q, ActsByRelation h γ (κ · = ·) → ∀ y, y⁻¹ * κ y ∈ l.O.toOpenSubgroup := by
    let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
    have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
    obtain ⟨ζ, hζ⟩ := SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
    exact eventually_inv_mul_mem_openSubgroup (X := { Ω := Ω, dim := klT.symm.trans gh.1.2.1, ζ := ζ, ep := hζ }) gh _
  have : T2Space Q := .of_injective_continuous ji jc
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ jc ji pc pk
  have : j.range.Normal := pk ▸ inferInstance
  obtain ⟨B, sB, rfl⟩ : ∃ B : Finset Ω, T ⊆ B ∧ adjoin (PadicAlgCl p) (B : Set Ω) = M := gh.1.1.elim fun B e => ⟨T ∪ B, Finset.subset_union_left, by
    rw [Finset.coe_union, adjoin_union, e, sup_eq_right, adjoin_le_iff]; exact mT⟩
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
  replace ka := fun x : A => x.2.2.elim fun g o => ka x.1.1 g (fun z m => x.2.1 z (sB m)) o.1
  obtain ⟨ρ, rc, re⟩ := h1_act gh ((MonoidHom.fst _ _).comp A.subtype) (fun ⟨x, a, g, c, _⟩ z o => (adjoin_le_iff (T := ((adjoin (PadicAlgCl p) (B : Set Ω)).toSubfield.comap (x.1 : Ω →+* Ω)).toIntermediateField
      fun c' => show x.1 _ ∈ adjoin (PadicAlgCl p) (B : Set Ω) from (c c').symm ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun z o => show x.1 z ∈ adjoin (PadicAlgCl p) (B : Set Ω) from (a z o).symm ▸ subset_adjoin _ _ o) o)
    (fun x z => (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 x.2.2).1 z).mpr) (fun z => (lc z).comp_continuous c1) fun x => (ka x).imp fun _ o => o.2.1
  replace re : ∀ (a : A) c, ActsByRelation h a.1.1 c ↔ ∀ y, c y (ρ a y) := re
  let ρ' : A →* MulAut Q := k.comp ((MonoidHom.snd _ _).comp A.subtype)
  have rc' : Continuous fun z : A × Q => ρ' z.1 z.2 := kc.comp (c2.prodMap continuous_id)
  let D : Subgroup A := ρ.eqLocus ρ' ⊓ ⨅ c : ℚ_[p], (MulAction.stabilizer (RingAut Ω) (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c))).comap ((MonoidHom.fst _ _).comp A.subtype)
  have dm : ∀ x : A, x ∈ D ↔ (∀ y, ρ x y = ρ' x y) ∧ ∀ c : ℚ_[p], x.1.1 (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c) :=
    fun x => and_congr MulEquiv.ext_iff Subgroup.mem_iInf
  have cl : ∀ {X Z : Type} [TopologicalSpace X] {f f' : X → Z}, IsLocallyConstant f → IsLocallyConstant f' → IsClosed {x | f x = f' x} := fun a b =>
    ⟨(a.prodMk b) {z | z.1 = z.2}ᶜ⟩
  have cD : IsCompact (D : Set A) := by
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
    exact ((ac.isClosedEmbedding_subtypeVal.isCompact_preimage (cc.prod isCompact_univ)).of_isClosed_subset dc
      fun x o => ⟨cm _ x.2.1 ((dm x).1 o).2, trivial⟩)
  have := l.O.toSubgroup.quotient_finite_of_isOpen l.O.isOpen
  have := l.O.toSubgroup.finiteIndex_of_finite_quotient
  let A' : Subgroup A := finiteIndexSubgroupStabilizer ρ l.O.toSubgroup ⊓ finiteIndexSubgroupStabilizer ρ' l.O.toSubgroup
  have ob : IsOpen (A' : Set A) := A'.isOpen_of_mem_nhds (inter_mem (finiteIndexStabilizer_mem_nhds_one ρ _ rc l.O.isOpen l.O.isClosed.isCompact) (finiteIndexStabilizer_mem_nhds_one ρ' _ rc' l.O.isOpen l.O.isClosed.isCompact))
  have : CompactSpace (D.subgroupOf A') := isCompact_iff_compactSpace.1 ((A'.isClosed_of_isOpen ob).isClosedEmbedding_subtypeVal.isCompact_preimage cD)
  have up : ∀ x ∈ D, (∀ y ∈ l.O, ρ x y ∈ l.O) → x ∈ A' := fun x m o => ⟨o, fun y i => ((dm x).1 m).1 y ▸ o y i⟩
  obtain ⟨S₀, lo⟩ := lo
  have ak := h1_grp fo sm l0 fe l (D.subgroupOf A') (ρ := ρ.comp A'.subtype) (ρ' := ρ'.comp A'.subtype) (rc.comp (continuous_subtype_val.prodMap continuous_id)) (rc'.comp (continuous_subtype_val.prodMap continuous_id))
    (fun d m => m.1) (fun a => ⟨a.2.1, fun y m => (ka a.1).elim fun α o => show ρ a.1 y ∈ _ from (re _ _).1 o.2.1 y ▸ (o.2.2 y).2 m⟩)
    (fun a => ⟨a.2.2, fun y m => (cu a.1.1.2 y m).elim fun z o => show k a.1.1.2 y ∈ _ from ji (o.2.trans (ke _ _).symm) ▸ o.1⟩) (fun q m => ?_)
    ⟨ui p Ω l.Y L kL gL (f3 nc).1 (f3 nc).2 (S₀ ∪ T₁ ∪ B), nt p Ω l.Y L kL gL (f3 nc).1 (f3 nc).2 _⟩ ?_ le ?_
  · obtain ⟨W, w, s⟩ := (mem_nhds_induced _ _ _).1 (ob.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds ak)
    obtain ⟨W₁, w₁, W₂, w₂, s'⟩ := mem_nhds_prod_iff.1 w
    obtain ⟨S, -, s₁⟩ := bs.mem_iff.1 w₁
    obtain ⟨W', s₂, o, i⟩ := mem_nhds_iff.1 w₂
    obtain ⟨U, s₃⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o i
    refine ⟨S ∪ B, U.toOpenSubgroup, fun γ e eu f pa => ?_⟩
    let x : A := ⟨(γ, e), fun z o => f z (Finset.mem_union_right _ o), pa⟩
    refine (re x _).2 fun y c hc y' z z' e1 e2 e3 => ?_
    obtain ⟨a, b, d⟩ := s (a := x) (s' ⟨s₁ fun z o => f z (Finset.mem_union_left _ o), s₂ (s₃ eu)⟩)
    exact b c hc y' z z' (show _ = ρ a.1 _ from d ▸ e1 ▸ e2.symm) (show _ = ρ' a.1 _ from d ▸ ji (e3.trans (ke e _).symm))
  · obtain ⟨u, rfl⟩ := gh.2.2.1 q
    have f : ∀ c, u.1 (algebraMap (PadicAlgCl p) Ω c) = algebraMap _ Ω c := fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c)
    let x : A := ⟨(u.1.toRingEquiv, j (h u)), fun z o => u.1.commutes ⟨z, subset_adjoin _ _ o⟩, 1, f, fun y => by
      rw [show π (j (h u)) = 1 from (pk ▸ ⟨_, rfl⟩ : j (h u) ∈ π.ker)]; rfl⟩
    have e := (re x fun y z => z = h u * y * (h u)⁻¹).1 fun v => ⟨u * v * u⁻¹, fun z => congrArg (fun w => u.1 (v.1 w)) (u.1.symm_apply_apply z), by simp⟩
    have d := (dm x).2 ⟨fun y => ji (by rw [e]; exact (by simp : _ = _).trans (ke (j (h u)) y).symm), fun c => f _⟩
    exact ⟨⟨x, up x d fun y i => e y ▸ mul_mem (mul_mem m i) (inv_mem m)⟩, d, MulEquiv.ext e⟩
  · rintro f ⟨γ, q, g1, g2, g3⟩
    obtain ⟨e, pa, xr⟩ := lo γ (fun z o => g1 z (by simp [o])) g2
    let x : A := ⟨(γ, e), fun z o => g1 z (Finset.mem_union_right _ o), pa⟩
    have d := (dm x).2 ⟨fun y => ji (((re x _).1 xr y).trans (ke e y).symm), g2⟩
    have xr := (re x (ρ x · = ·)).2 fun _ => rfl
    refine ⟨⟨x, up x d fun y i => (mul_mem_cancel_left (inv_mem i)).1 (nb γ (fun z o => g1 z (by simp [o])) _ xr y)⟩, d, q, fun ⟨y, m⟩ ⟨z, n⟩ o => ?_⟩
    obtain ⟨u, rfl⟩ := gh.2.2.1 y
    obtain ⟨u', a, b⟩ := xr u
    obtain rfl : z = h u' := o.trans b
    obtain ⟨v, c, i⟩ := g3 ⟨.ofRingEquiv (f := u.1.toRingEquiv) fun z => (f1 z).1 z.2 u m, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed L _⟩
    rw [f2 u' v n (γ.surjective.forall.2 fun z => (a z).trans (c z).symm), ← i]
    exact congrArg f (f2 u _ m fun _ => rfl)
  · obtain ⟨l₀, n, c, bl⟩ := bl
    refine ⟨l₀, n, c, fun l hl d => (bl l hl d).mono fun m ⟨θ, ψ, t1, t2, S, U, al⟩ => ⟨θ, ψ, t1, t2, (continuous_subtype_val.tendsto' (1 : A') 1 rfl).eventually (show ActionPairRelation _ ψ ρ ρ' from ?_)⟩⟩
    filter_upwards [e1_ker rc O (isOpen_ker_of_eq_primitiveRoot_pow_appr hl t1 t2), (c1.tendsto 1).eventually (bs.mem_of_mem (i := S) trivial), (c2.tendsto 1).eventually U.mem_nhds_one] with x a1 a2 a3 c hc y z z' e1 e2 e3
    exact (re x _).1 (al _ _ a3 a2 x.2.2) y c hc y z z' rfl e1.symm (e2 ▸ ke _ _) (a1 y z e1 e3)
end ProPGrothendieck.CurveTowers.A
