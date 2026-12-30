import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.GoodReductionCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DiscTree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Isomorphism

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Cardinal
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open scoped Classical
theorem nonempty_ringHom_padicAlgCl_of_transcendenceBasis {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra (Qb p) Ω] {d : ℕ} {t : Fin d → Ω} (hs : IsTranscendenceBasis (Qb p) t) : Nonempty (Ω →+* Qb p) := by
  have h1 : #ℚ_[p] ≤ #(Qb p) := Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (Qb p)).injective
  have h0 : ℵ₀ < #(Qb p) := Cardinal.aleph0_lt_continuum.trans_le ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans h1)
  obtain ⟨φ, -⟩ := emb_card ℚ Ω (Qb p) Cardinal.mk_le_aleph0 h0
    ((IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs).trans (max_le (max_le le_rfl (Cardinal.mk_le_aleph0.trans h0.le)) h0.le))
  exact ⟨φ⟩
theorem exists_finset_fixing_mem_of_mem_nhds_one₂ {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {U : Set (Ω ≃ₐ[F] Ω)} (h : U ∈ nhds 1) : ∃ C : Finset Ω, ∀ s : Ω ≃ₐ[F] Ω, (∀ z ∈ C, s z = z) → s ∈ U := by
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff F Ω U).1 h
  let b := Module.finBasis F E
  refine ⟨Finset.univ.image fun i => (b i : Ω), fun s hs => h ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_)⟩
  have : (s.toLinearMap.comp E.val.toLinearMap) = E.val.toLinearMap := b.ext fun i => hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact LinearMap.congr_fun this ⟨z, hz⟩
theorem exists_openSubgroup_mem_iff_fixes_finite {E L : Type} [Group E] [TopologicalSpace E] [Field L] (Φ : E →* RingAut L) (h : ∀ z, IsOpen {e | Φ e z = z}) {S : Set L} (hS : S.Finite) :
    ∃ U : OpenSubgroup E, ∀ e, e ∈ U ↔ ∀ z ∈ S, Φ e z = z := by
  refine ⟨⟨(fixingSubgroup (RingAut L) S).comap Φ, ?_⟩, fun e => _root_.mem_fixingSubgroup_iff _⟩
  convert hS.isOpen_biInter fun z _ => h z
  ext e
  simp only [Set.mem_iInter]
  exact _root_.mem_fixingSubgroup_iff _
theorem RD_of_LX_decompositionGroupConj_G2_SPC : InvariantValuationAtPoint → DecompositionGroupConj → G2 → CurveFamilyReduction.NoFiniteOrbitClass → CurveFamilyReduction.ReducesToFullTower → PadicEmbeddingReduction := by
  intro lx lod g2 frn spc p _ Y Z V _ y U hU hG
  have em := nonempty_ringHom_padicAlgCl_of_transcendenceBasis V.tb
  refine ⟨em, ?_⟩
  obtain ⟨O, π, rs, hy, hx⟩ := lx (Qb p) V.Ω V.d V.t (CoordinateIntegralClosure (Qb p) V.t).toSubring y.toRingHom V.tb.1 V.tb.isAlgebraic_field (fun _ => Iff.rfl)
    fun z a e => (congrArg y (Subtype.ext e : z = algebraMap _ (CoordinateIntegralClosure (Qb p) V.t) a)).trans (y.commutes a)
  have hc : ∀ a, algebraMap _ V.Ω a ∈ O ∧ π (algebraMap _ _ a) = a := fun a => ⟨(hy (algebraMap _ (CoordinateIntegralClosure (Qb p) V.t) a)).1, (hy (algebraMap _ (CoordinateIntegralClosure (Qb p) V.t) a)).2.trans (y.commutes a)⟩
  obtain ⟨T, f1, f2⟩ := g2 p Y V.Ω V.F Z.E Z.j V.π Z.κ (sg_tp_generators Y) Y.sf em Z.con.1 Z.con.2.1 V.con.1 V.con.2.1 V.con.2.2 (fun e q => (Z.inn e q).1) hG
  obtain ⟨Φ, h2, h3, h4⟩ := SurfaceActionLimitTower.C.allTowerAction_holds p V.Ω Y.Q _ _ V.F Z.E Z.j V.π Z.κ (sg_tp_generators Y) Y.sf em Z.con.1 Z.con.2.1 V.con.1 V.con.2.1 V.con.2.2 (fun e q => (Z.inn e q).1) T f1 f2
  let A : Subgroup Z.E :=
    { carrier := {e | PreservesValuationSubring₃ (V.π e) O}
      one_mem' := fun z => by simp
      mul_mem' := fun a b z => by rw [map_mul, AlgEquiv.mul_apply, a, b]
      inv_mem' := fun {e} a z => by rw [← a, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] }
  have ev : ∀ e ∈ A, ∀ a ∈ O, π (V.π e a) = Z.pr e (π a) := fun e m a ha => by
    rw [← (hc (Z.pr e (π a))).2, rs.eq_iff ((m a).2 ha) (hc _).1, ← V.pr, ← map_sub]
    exact (NodalCurveReduction.valuation_ringEquiv_lt_one_iff₂ (V.π e).toRingEquiv m _).2 ((rs.eq_iff ha (hc _).1).1 (hc _).2.symm)
  have le : A ≤ V.De y := fun e m => (V.de y e).2 fun a b h => by
    rw [← show π b = y b from (hy b).2, ← show π a = y a from (hy a).2, h, ev e m _ (hy a).1]
  have qt : ∀ W : OpenSubgroup Z.E, ∃ C : Finset V.Ω, ∀ e, (∀ z ∈ C, V.π e z = z) → ∃ e' ∈ W, V.π e' = V.π e := fun W => by
    obtain ⟨C, h⟩ := exists_finset_fixing_mem_of_mem_nhds_one₂ (((MonoidHom.isOpenQuotientMap_of_isQuotientMap (V.con.1.isClosedMap.isQuotientMap V.con.1 V.con.2.1)).isOpenMap _ W.isOpen).mem_nhds ⟨1, W.one_mem, map_one _⟩)
    exact ⟨C, fun e m => h _ m⟩
  have sm : ∀ W : OpenSubgroup Z.E, ∃ c : Finset (Qb p), ∀ σ : padicAbsGaloisGroup p, (∀ a ∈ c, σ a = a) → ∃ e ∈ A, e ∈ W ∧ Z.pr e = σ := fun W => by
    obtain ⟨C, hC⟩ := qt W
    obtain ⟨c, h⟩ := hx (C ∪ V.S)
    refine ⟨c, fun σ m => ?_⟩
    obtain ⟨s, s1, s2, s3, s4⟩ := h σ.toRingEquiv m
    have : ∀ a : V.F, s (algebraMap _ _ a) = algebraMap _ _ a := fun a => by
      have : (algebraMap V.F V.Ω).fieldRange ≤ RingHom.eqLocusField s.toRingHom (RingHom.id _) := by
        rw [V.gen, Subfield.closure_le]
        rintro z ((⟨i, rfl⟩ | hz) | ⟨c, rfl⟩)
        exacts [s2 i, s3 z (Finset.mem_union_right _ hz), (s1 _).trans (congrArg _ (σ.commutes c))]
      exact this ⟨a, rfl⟩
    obtain ⟨e, he⟩ := V.con.2.1 (AlgEquiv.ofRingEquiv this)
    obtain ⟨e', m', he'⟩ := hC e fun z hz => by rw [he]; exact s3 z (Finset.mem_union_left _ hz)
    rw [he] at he'
    refine ⟨e', fun z => by rw [he']; exact s4 z, m', AlgEquiv.ext fun a => (algebraMap _ V.Ω).injective ?_⟩
    rw [← V.pr, he']; exact s1 a
  have lo : Z.Lo A := by
    refine ⟨?_, fun e m z => ?_, ?_, fun e m => (lod p Y Z V y).1.2.2.2 e (le m)⟩
    · have : (A : Set Z.E) = ⋂ z, (fun e => Φ e (algebraMap _ _ z)) ⁻¹' {w | (∃ a ∈ O, algebraMap _ _ a = w) ↔ z ∈ O} := by
        ext e
        simp only [Set.mem_iInter, Set.mem_preimage, (h2 e).1, Set.mem_ofPred_eq, (algebraMap V.Ω T.KK).injective.eq_iff, exists_eq_right]
        rfl
      rw [this]
      exact isClosed_iInter fun z => ⟨isLocallyConstant_orbit_map₂ h4 _ _ᶜ⟩
    · rw [← V.con.2.2] at m
      rw [MonoidHom.mem_ker.1 m]; rfl
    · obtain ⟨c, h⟩ := sm ⊤
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ((Filter.eventually_all_finset c).2 fun a _ =>
        (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) a).mem_nhds (Subgroup.one_mem _)) fun σ m => ?_)
      obtain ⟨e, a, -, b⟩ := h σ m
      exact ⟨e, a, b⟩
  have on : Z.ActsOnTowerNearOne A U := ⟨hU.1, fun B => (hU.2 B).imp fun W h e m => h e (le m)⟩
  have ns := (weightCriterion_cw_holds p Y Z A lo ⟨U, on⟩).2.1
  obtain ⟨x, B, x1, -, -, -, x2⟩ := weightCriterion_dg_holds V.Ω _ Y.g ∅ f1.1 Set.finite_empty
  have E := openImage_eo_holds p Y V.Ω T f1 x (insert 0 B) ⟨x1, fun P u n l z m => (x2 P u (fun i => n (Finset.mem_insert_of_mem i)) l).2.2 z m⟩
  obtain ⟨𝒯, tk⟩ := NodalCurveReduction.tre_holds V.Ω (Qb p) O _ rs (insert 0 B) (Finset.insert_nonempty _ _)
  have fr := frn p Y V.Ω T f1 (Qb p) O _ x rs x.2 𝒯 _ tk E A (MonoidHom.mk' (fun e => (V.π e.1).toRingEquiv) fun a b => RingEquiv.ext fun z => by simp) (Φ.comp A.subtype) (fun e => Z.κ e)
    (fun e => ⟨e.2, h2 e⟩) (fun z => (h4 z).preimage continuous_subtype_val) fun q q1 W => by
      obtain ⟨o, o1, o2⟩ := isOpen_induced_iff.1 W.isOpen
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o1 (show (1 : A) ∈ Subtype.val ⁻¹' o from o2 ▸ W.one_mem)
      by_contra c
      push Not at c
      exact ns q q1 ⟨N.toOpenSubgroup, fun e a m => c ⟨e, a⟩ (show (⟨e, a⟩ : A) ∈ (W : Set A) from o2 ▸ hN m)⟩
  obtain ⟨j, R, g, u, T₀, r, s, cs, f, eq, q⟩ := spc p Y V.Ω T f1 (Qb p) O _ x rs x.2 𝒯 _ tk E fr
  have kd := (u R g).2 rfl
  set w : T.KK := (x - algebraMap _ _ (𝒯.c j)) / algebraMap _ _ (𝒯.ρ j) with hw
  obtain ⟨θ, hθ, -⟩ := iso_holds_surface p Y.Q _ _ (sg_tp_generators Y) T₀ U f hU.1 fun C C' => by
    choose l l1 l2 using s.sur
    obtain ⟨W, hW⟩ := exists_openSubgroup_mem_iff_fixes_finite Φ h4 ((C.finite_toSet.image l).insert w)
    obtain ⟨W', hW'⟩ := on.2 C'
    obtain ⟨c, h⟩ := sm (W ⊓ W')
    refine ⟨c, fun σ m => ?_⟩
    obtain ⟨e, a, ⟨m1, m2⟩, rfl⟩ := h σ m
    replace m1 := (hW e).1 m1
    obtain ⟨τ', t'⟩ := hW' e a m2
    have c := (u _ (CurveFamilyReduction.gs_comap_of_fixed (Φ e) (V.π e) (h2 e).1 a (m1 w (.inl rfl)) g)).1 fun d z => by
      change Φ e (T.af d z) ∈ R ↔ Φ e z ∈ R
      rw [(h2 e).2.1, kd]
    obtain ⟨τ, ⟨t1, t2, -⟩, t⟩ := q _ _ _ (Z.pr e) (h2 e) (fun z => SetLike.ext_iff.1 c z) (ev e a)
    exact ⟨τ, τ', Z.κ e, ⟨t1, t2, fun z n => by rw [← l2 z, t _ (l1 z), m1 _ (.inr ⟨z, n, rfl⟩)]⟩, t', trivial⟩
  have su := ful_holds _ Y.Q U Y.g _ Y.sf.1 hU.1 ⟨T₀, θ, f, hθ, rfl⟩
  refine ⟨O, π, T, w, R, θ ∘ r, rs, hy, fun C => (hx C).imp fun c h σ m => (h σ m).imp fun s a => ⟨a.1, a.2.2⟩, f1, fun B hB => ?_,
    div_mem (sub_mem x.2 (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _), g, u,
    ⟨fun a ha b hb => by simp [s.add a ha b hb], fun a ha b hb => by simp [s.mul a ha b hb], fun a ha => by simp [s.ker a ha], fun z => ?_⟩, fun a ha => by simp [cs a ha], fun d z hz => ?_⟩
  · obtain ⟨W, hW⟩ := exists_openSubgroup_mem_iff_fixes_finite Φ h4 B.finite_toSet
    obtain ⟨C, hC⟩ := qt W
    refine ⟨C, fun e m => ⟨Φ e, (h2 e).1, (h2 e).2.1, fun z hz => ?_⟩⟩
    obtain ⟨e', a, b⟩ := hC e m
    obtain ⟨d, hd⟩ := V.con.2.2.le (show e'⁻¹ * e ∈ V.π.ker by simp [MonoidHom.mem_ker, b])
    rw [show e = e' * Z.j d by rw [hd]; simp, map_mul, RingAut.mul_apply, h3, (mem_fixedField_iff_of_linear_action _ _ _ _ T.lin ⊤ z).1 (hB z hz) d trivial, (hW e').1 a z hz]
  · obtain ⟨v, rfl⟩ : z ∈ θ.fieldRange := su ▸ mem_top
    obtain ⟨a, ha, rfl⟩ := s.sur v
    exact ⟨a, ha, rfl⟩
  · rw [Function.comp_apply, eq d z hz, hθ]; rfl
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
