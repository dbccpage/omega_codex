import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.E
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
open ProPGrothendieck.CurveTowers.X.E (HasEnoughLayers)

theorem exists_continuous_mulAut_action_representing {p : ℕ} [Fact p.Prime] {Ω A Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {M : IntermediateField (PadicAlgCl p) Ω} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {h : Ge M →* Q} {N : Set ℕ} (cv : Cv M ∅) (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = NuS M ∅ N) (φ : A →* RingAut Ω)
    (h1 : ∀ a, ∀ z ∈ M, φ a z ∈ M) (h2 : ∀ a z, IsAlgebraic (PadicAlgCl p) z → IsAlgebraic (PadicAlgCl p) (φ a z)) (h3 : ∀ z, IsLocallyConstant (φ · z)) :
    ∃ ρ : A →* MulAut Q, (Continuous fun z : A × Q => ρ z.1 z.2) ∧ ∀ a c, ActsByRelation h (φ a) c ↔ ∀ y, c y (ρ a y) := by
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
  obtain ⟨ρ, hρ⟩ := e1_desc h hs r fun a u hu => by
    rw [hk, NuS, Subgroup.mem_sInf] at hu ⊢
    rintro U ⟨k1, k2, k3, k4⟩
    refine hu (U.comap (r a).toMonoidHom) ⟨k1.comap _, k2.preimage (rc.comp (Continuous.prodMk_right a)), ?_, fun V hV _ s hs => ?_⟩
    · rwa [U.index_comap_of_surjective (f := (r a).toMonoidHom) (r a).surjective]
    have hm : ∀ x, x ∈ V.comap (φ a⁻¹ : Ω →+* Ω) ↔ φ a⁻¹ x ∈ V := fun _ => Iff.rfl
    refine k4 (V.comap (φ a⁻¹ : Ω →+* Ω)) ⟨fun o => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 _ (h2 _ _ hx)⟩ (by simp) (r a s) fun x hx => ?_
    · have : φ a x ∈ V.comap (φ a⁻¹ : Ω →+* Ω) := o ▸ trivial
      rwa [hm, c] at this
    · have := hs _ ((hm x).1 hx)
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      rwa [hm, map_inv₀, ← map_eq_zero_iff _ (φ a⁻¹).injective, map_sub, e, c]
  refine ⟨ρ, ?_, fun a k => ⟨fun x => hs.forall.2 fun u => ?_, fun x u => ⟨r a u, fun z => by rw [e, c], hρ a u ▸ x _⟩⟩⟩
  · have q := MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)
    rw [← ((IsOpenQuotientMap.id (X := A)).prodMap q).continuous_comp_iff]
    convert hc.comp rc using 1
    exact funext fun z => hρ _ _
  · obtain ⟨v, o, x⟩ := x u
    rwa [hρ, show r a u = v from Subtype.ext (AlgEquiv.ext ((φ a).surjective.forall.2 fun z => by rw [e, c, o]))]

theorem irreducible_layers_group_statement (l1 : L1) (l2 : X.E.L2) : CurveTowers.ForAllActionsAgreeingOnCompact fun p _ Y _ _ _ ρ ρ' G => ∀ R : Subgroup Y.Q → Prop, HasEnoughLayers p R → (∀ O : OpenSubgroup Y.Q, 5 ≤ O.toSubgroup.index → ActsIrreduciblyOnLayer p (cs G) O.toSubgroup ∧ DetectsOrderPTranslations p (cs G) O.toSubgroup) →
    (∀ S : OpenSubgroup Y.Q, R S → 5 ≤ S.toSubgroup.index → ActionPairRelation (p := p) S.toSubgroup 1 ρ ρ') → ∀ O : OpenSubgroup Y.Q, ActionPairRelation (p := p) O.toSubgroup 1 ρ ρ' := by
  intro p _ Y A D _ _ _ _ _ _ _ ρ ρ' i c c' ci e n t rt gy me O
  obtain ⟨_, _, l₀, -, c0, -, r⟩ := rt ⊤
  obtain ⟨S, -, -, s, -⟩ := r l₀ 0 c0 (by simp)
  obtain ⟨O', a, b⟩ := l2 p Y A D ρ ρ' i c c' ci e n t rt me (O ⊓ S)
  have := O'.toSubgroup.quotient_finite_of_isOpen O'.isOpen
  have g := gy O' (s.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le (a.trans inf_le_right : O' ≤ S))))
  exact l1 p Y A D ρ ρ' i c c' ci e n O' g.1 g.2 b O (a.trans inf_le_left)

theorem exists_injective_quotient_hom_ker_eq_range {G P Q E E' H : Type} [Group G] [Group P] [TopologicalSpace P] [CompactSpace P] [Group Q] [TopologicalSpace Q] [T2Space Q] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [Group H]
    {h : G →* P} {q : P →* Q} {j : P →* E} {φ : E →* E'} {π' : E' →* H} (hs : Function.Surjective h) (qc : Continuous q) (qs : Function.Surjective q) (jc : Continuous j) (ji : Function.Injective j) (fc : Continuous φ)
    (fs : Function.Surjective φ) (fk : φ.ker = (q.comp h).ker.map (j.comp h)) (pk : (π'.comp φ).ker = j.range) :
    ∃ j' : Q →* E', Continuous j' ∧ Function.Injective j' ∧ π'.ker = j'.range ∧ ∀ y, j' (q y) = φ (j y) := by
  let j' : Q →* E' := q.liftOfSurjective qs ⟨φ.comp j, hs.forall.2 fun u o => show j (h u) ∈ φ.ker from fk ▸ ⟨u, o, rfl⟩⟩
  have e : ∀ y, j' (q y) = φ (j y) := fun y => q.liftOfRightInverse_comp_apply _ _ _ y
  refine ⟨j', (qc.isClosedMap.isQuotientMap qc qs).continuous_iff.2 ?_, (injective_iff_map_eq_one _).2 (qs.forall.2 fun y o => ?_), Subgroup.ext (fs.forall.2 fun x => ⟨fun o => ?_, fun ⟨y, o⟩ => ?_⟩), e⟩
  · simpa only [Function.comp_def, e] using fc.comp jc
  · obtain ⟨u, a, b⟩ : j y ∈ (q.comp h).ker.map (j.comp h) := fk ▸ (e y).symm.trans o
    exact ji b ▸ a
  · obtain ⟨y, rfl⟩ : x ∈ j.range := pk ▸ o
    exact ⟨q y, e y⟩
  · obtain ⟨y, rfl⟩ := qs y
    rw [← o, e]
    exact show j y ∈ (π'.comp φ).ker from pk ▸ ⟨y, rfl⟩

theorem ey_of_l1_l2_gy_e2_e3_sq_lu (l1 : L1) (l2 : X.E.L2) (gy : LayerAuxiliaryLemma) (e2 : E2) (e3 : E3) (sq : CenterlessWithSurfaceGroupLayers) (lu : LayerFromLayer) : RamifiedLayerConclusion := by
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
  refine e3 p Y.g K κ Ω Y.Q E' M ι _ j' π' Y.a Y.b p2 Y.sf gh jc' ji' pc' (.of_comp (g := φ) ps) pk' lo' (e2 p Y.g K κ Ω Y.Q E' M ι _ j' π' Y.a Y.b p2 Y.sf gh jc' ji' pc' (.of_comp (g := φ) ps) pk' lo' fun O => ?_)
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
end ProPGrothendieck.MotivicMarkedExtensions.T1.E
