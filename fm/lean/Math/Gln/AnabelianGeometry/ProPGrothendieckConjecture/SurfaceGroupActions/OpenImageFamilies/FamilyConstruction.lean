import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem valuation_comap_isEquiv {L L' : Type} [Field L] [Field L'] (f : L →+* L') (R : ValuationSubring L') : (R.comap f).valuation.IsEquiv (R.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {x} => by simp [ValuationSubring.valuation_le_one_iff]
theorem eo_map_algEquiv {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] (μ : L ≃ₐ[k] L') {x : L} {B : Finset k} (h : IsUnramifiedOutside₄ x B) : IsUnramifiedOutside₄ (μ x) B := by
  refine ⟨fun a => h.1 ((isAlgebraic_algHom_iff μ.toAlgHom μ.injective).1 a), fun P a ha h1 z h2 => ?_⟩
  obtain ⟨z, rfl⟩ := μ.surjective z
  have e := valuation_comap_isEquiv (μ : L →+* L') P.1
  have := h.2 ⟨P.1.comap (μ : L →+* L'), fun c => by simpa using P.2.1 c, fun t => P.2.2 (eq_top_iff.2 fun w _ => by
    simpa using (t ▸ trivial : μ.symm w ∈ P.1.comap (μ : L →+* L')))⟩ a ha (e.lt_one_iff_lt_one.2 (by simpa using h1)) z (e.lt_one_iff_lt_one.2 h2)
  simpa using e.le_iff_le.1 this
variable {p : ℕ} [Fact p.Prime]
theorem exists_hyperelliptic_tower (eo : TowerUnramifiedOutside₂) (ke : CurveMapsLift) (tx : ProPGrothendieck.SurfaceActionWeightCriterion.FullTowerExistence) (hq : HyperellipticCurveExists) (X : ClosedCurveField p) (hp : p ≠ 2) {g : ℕ} (hg : 2 ≤ g) (B : Finset X.Ω) (hB : B.card = 2 * g + 1) (h0 : 0 ∉ B) :
    ∃ (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover X.Ω Y.Q) (x y : T.KK), Y.g = g ∧ T.IsFreeOnPlacesWithGenus Y.g ∧ y ≠ 0 ∧ y ^ 2 = ∏ b ∈ B, (x - algebraMap _ _ b) ∧ X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤ ∧
      relfinrank X.Ω⟮x⟯ (fx X.Ω T.af ⊤) = 2 ∧ IsUnramifiedOutside₄ x B ∧ IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))) ∧
      ∀ (σ : X.Ω ≃+* X.Ω) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ x = x ∧ τ y = (u : ℤ) • y := by
  obtain ⟨M, _, _, x, y, gn, y0, e, tp, rk, e1, e2, th⟩ := hq X.Ω g B hB h0
  obtain ⟨Y, T, rfl, auxiliaryFullCondition, ⟨μ⟩⟩ := (tx p X).2 M g hp hg gn
  let i : M →ₐ[X.Ω] T.KK := (fx X.Ω T.af ⊤).val.comp μ.toAlgHom
  have hi : (⊤ : IntermediateField X.Ω M).map i = fx X.Ω T.af ⊤ := by
    ext z
    exact ⟨fun ⟨w, _, h⟩ => h ▸ (μ w).2, fun h => ⟨μ.symm ⟨z, h⟩, trivial, congrArg Subtype.val (μ.apply_symm_apply _)⟩⟩
  refine ⟨Y, T, i x, i y, rfl, auxiliaryFullCondition, by simpa using y0, by simpa using congrArg i e, ?_, ?_, eo p Y _ T auxiliaryFullCondition _ _ (eo_map_algEquiv μ e1), ?_, fun σ u h => ?_⟩
  · rw [← hi, ← tp, adjoin_map, Set.image_pair]
  · rw [← hi, ← Set.image_singleton, ← adjoin_map, relfinrank_map_map, relfinrank_top_right, rk]
  · rw [← map_inv₀]; exact eo p Y _ T auxiliaryFullCondition _ _ (eo_map_algEquiv μ e2)
  · obtain ⟨θ, t1, t2, t3⟩ := th σ u h
    obtain ⟨τ, κ, ov, hτ⟩ := ke p Y _ T auxiliaryFullCondition (tx p X).1 σ ((μ.symm.toRingEquiv.trans θ).trans μ.toRingEquiv) fun a => by simp [t1]
    exact ⟨τ, κ, ov, by simpa [t2, i] using hτ (μ x), by simpa [t3, i, -zsmul_eq_mul] using hτ (μ y)⟩
variable {Y : ClosedProPSurfaceGroup p} {X : ClosedCurveField p} {t : X.Ω}
theorem isAlgebraic_tower_of_mem_subfield (ht : Transcendental (Qb p) t) (T : BranchedGaloisCover X.Ω Y.Q) {x y : T.KK} {f : X.Ω[X]} (e : y ^ 2 = aeval x f) (h : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤) (F : Subfield T.KK) (hx : x ∈ F)
    (hF : ∀ a : ℚ_[p]⟮t⟯, algebraMap X.Ω T.KK a ∈ F) : Algebra.IsAlgebraic F T.KK := by
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  have := tower_isGalois_fixedField_top T
  let A := algebraicClosure F T.KK
  have a1 : ∀ a, algebraMap X.Ω T.KK a ∈ A := fun a => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) a).ringHom_of_comp_eq
    (((algebraMap X.Ω T.KK).comp (algebraMap ℚ_[p]⟮t⟯ X.Ω)).codRestrict F hF) _ (RingHom.injective _) rfl)
  have a2 : x ∈ A := A.algebraMap_mem ⟨x, hx⟩
  have a3 : y ∈ A := mem_algebraicClosure_iff.2 (.of_pow two_pos (mem_algebraicClosure_iff.1 (by
    rw [e, aeval_eq_sum_range]; exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (a1 _) (pow_mem a2 _))))
  have a4 : ∀ z : fx X.Ω T.af ⊤, algebraMap _ T.KK z ∈ A := fun z =>
    (show fx X.Ω T.af ⊤ ≤ A.toSubfield.toIntermediateField a1 from h.ge.trans (adjoin_le_iff.2 (Set.pair_subset a2 a3))) z.2
  exact ⟨fun z => ((Algebra.IsAlgebraic.isAlgebraic (R := fx X.Ω T.af ⊤) z).ringHom_of_comp_eq ((algebraMap _ T.KK).codRestrict A a4) (RingHom.id _) (RingHom.injective _) rfl).restrictScalars F⟩
theorem rs_ev_of_pl {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : NodalCurveReduction.IsResidueMap₂ V (X.ev V) :=
  ⟨fun _ a _ b => place_ev_add v a b, fun _ a _ b => place_ev_mul v a b, fun _ a => ev_eq_zero_iff_valuation_lt_one v a, fun y => ⟨_, c_mem_valuationSubring v y, placeValue_const v y⟩⟩
theorem inertia_acts_inner_on_gaussPoint_group (ce : InertiaCentralisesGaussGroup) (hr : DoubleCoverResidueField) (ht : Transcendental (Qb p) t) (T : BranchedGaloisCover X.Ω Y.Q) (auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {x y : T.KK} (f : V[X])
    (e : y ^ 2 = aeval x (f.map V.subtype)) (hf : ¬ IsSquare (f.map (placeValueRingHom v))) (h : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤) {R} (gs : LiesOverGaussPoint V x R) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (sV : s • V = V)
    {τ κ} (ov : T.LiesOverWithActionFixing s τ κ ∅) (tx : τ x = x) (ty : τ y = y) : ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → κ d = q * d * q⁻¹ := by
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  have hx : x ∈ fx X.Ω T.af ⊤ := h ▸ subset_adjoin _ _ (by simp)
  refine ce p Y _ T auxiliaryFullCondition (Qb p) V _ x (rs_ev_of_pl v) hx R s τ κ ((fx X.Ω T.af ⊤).toSubfield ⊓ (τ : T.KK →+* T.KK).eqLocusField (.id _)) gs ov
    (isAlgebraic_tower_of_mem_subfield ht T e h _ ⟨hx, tx⟩ fun a => ⟨IntermediateField.algebraMap_mem _ _, (ov.1 _).trans (congrArg _ ?_)⟩) (fun z hz => hz) ?_
  · exact adjoin_le_iff.2 (show {t} ⊆ (fixedField (MulAction.stabilizer X.Au t) : Set X.Ω) from Set.singleton_subset_iff.2 fun m => m.2) a.2 ⟨s, s1⟩
  · rw [← h]
    refine hr X.Ω (Qb p) V _ (rs_ev_of_pl v) _ x y R _ _ s τ gs e (fun i => ?_) hf ov.1 (fun a ha => ?_) tx ty
    · simp only [coeff_map]; exact ⟨(f.coeff i).2, rfl⟩
    · have m := (smul_valuationSubring_eq_iff₂.1 sV a).2 ha
      have := ev_smul_apply_of_fixes_c v s2 ha
      rw [← ev_eq_zero_iff_valuation_lt_one v (sub_mem m ha), place_ev_sub v m ha, ← this, sV, sub_self]
theorem kappa_j_apply_conj (Z : Ac Y) (q d : Y.Q) : Z.κ (Z.j q) d = q * d * q⁻¹ := Z.con.2.1 (by simp [(Z.inn _ _).1])
theorem exists_normal_dist_character_lt (Z : Ac Y) {π : Z.E →* X.Au} {T Φ} (ta : Z.ActsOnTowerOverBase π T Φ) (l : Y.ContinuousPadicHom) {ε : ℝ} (hε : 0 < ε) : ∃ W : Subgroup Z.E, W.Normal ∧ (∃ S : Finset X.Ω, ∀ e, π e ∈ X.PointwiseFixingSubgroup S → e ∈ W) ∧
    Z.κ.ker ≤ W ∧ ∀ e ∈ W, ∀ q, dist (l.1 (Z.κ e q)).toAdd (l.1 q).toAdd < ε := by
  let U : Subgroup Z.E :=
    { carrier := {e | ∀ q, dist (l.1 (Z.κ e q)).toAdd (l.1 q).toAdd < ε}
      one_mem' := fun q => by simpa using hε
      mul_mem' := fun {a b} ha hb q => by
        rw [map_mul]; exact (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt (ha _) (hb q))
      inv_mem' := fun {a} ha q => by simpa [dist_comm] using ha (Z.κ a⁻¹ q) }
  have c : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff.2 (by
    have := Z.con.1
    simp only [Function.comp_def, fun a b => (Z.inn a b).1]; fun_prop)
  have o : IsOpen (U : Set Z.E) := by
    have := l.2
    have := isClosedMap_fst_of_compactSpace _ (isClosed_le (continuous_const (y := ε)) (show Continuous fun x : Z.E × Y.Q => dist (l.1 (Z.κ x.1 x.2)).toAdd (l.1 x.2).toAdd by fun_prop))
    convert this.isOpen_compl
    ext e; simp [U]
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have o' := U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen o))
  have k : π.ker ≤ U.normalCore := Subgroup.normal_le_normalCore.2 (ta.2.2.2.2.1 ▸ fun _ ⟨q, h⟩ d => by simpa [← h, kappa_j_apply_conj] using hε)
  refine ⟨U.normalCore, inferInstance, ?_, Subgroup.normal_le_normalCore.2 fun e (h : _ = _) q => by simpa [h] using hε, fun e h => U.normalCore_le h⟩
  obtain ⟨S, hS⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o'.isClosed_compl.isCompact) (fun z => ((MulAction.stabilizer X.Au z).comap π : Set Z.E)) (fun z => Subgroup.isClosed_of_isOpen _ (by
    convert ta.2.2.2.1 (algebraMap _ _ z)
    ext e; simp [(ta.2.1 e).1])) (Set.eq_empty_of_forall_notMem fun e h => h.1 (k (AlgEquiv.ext (Set.mem_iInter.1 h.2))))
  exact ⟨S, fun e h => by_contra fun n => hS.le ⟨n, Set.mem_iInter₂.2 (mem_Fx_iff_forall_apply_eq.1 h)⟩⟩
theorem openImageFamilyOverLine_of_hyperellipticCurveExists : ProPGrothendieck.SenTheoryCharts.PlaceValuesAndConjugacy → ProPGrothendieck.SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → ProPGrothendieck.SurfaceActionWeightCriterion.TowerUnramifiedOutside₂ → ProPGrothendieck.SurfaceActionWeightCriterion.GaussPointExtension → ProPGrothendieck.SurfaceActionWeightCriterion.TowerReduction₃ → ProPGrothendieck.SurfaceActionWeightCriterion.InertiaCentralisesGaussGroup → ProPGrothendieck.SurfaceActionWeightCriterion.InvolutionInvertsHom → ProPGrothendieck.SurfaceActionWeightCriterion.R1 → ProPGrothendieck.SurfaceActionWeightCriterion.DoubleCoverResidueField → ProPGrothendieck.SurfaceActionWeightCriterion.CurveMapsLift → ProPGrothendieck.SurfaceActionWeightCriterion.FullTowerExistence → ProPGrothendieck.SurfaceActionWeightCriterion.ModelGroup → ProPGrothendieck.SurfaceActionWeightCriterion.CurveCyclotomicOnHomology → ProPGrothendieck.SurfaceActionWeightCriterion.OO →
    ProPGrothendieck.SurfaceActionWeightCriterion.LoopsWithProductOne → ProPGrothendieck.SurfaceActionWeightCriterion.HyperellipticCurveExists → ProPGrothendieck.SurfaceActionWeightCriterion.OpenImageFamilyOverLine := by
  intro _ _ eo gx gt ce iv r1 hr ke tx te hk oo pr hq p _ X hp t g ht hg
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * g) → Qb p, a = fun i : Fin (2 * g) => ((i : ℕ) + 1 : Qb p) := ⟨_, rfl⟩
  rw [← ha]
  have ai : a.Injective := fun i j h => Fin.ext (by simpa [ha] using h)
  have tn : ∀ c, X.c c ≠ t := fun c h => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨c, h⟩)
  have t0 : t ≠ 0 := fun h => tn 0 (by simp [h])
  have ci := X.c.injective.comp ai
  have nm : t ∉ Finset.univ.image (X.c ∘ a) := by simp [tn]
  obtain ⟨Y, T, x, y, rfl, auxiliaryFullCondition, y0, ey, xy, rk, e1, e2, lf⟩ := exists_hyperelliptic_tower eo ke tx hq X hp hg (insert t (Finset.univ.image (X.c ∘ a)))
    (by simp [Finset.card_insert_of_notMem nm, Finset.card_image_of_injective _ ci]) (by simp [t0.symm, ha, Nat.cast_add_one_ne_zero])
  rw [Finset.prod_insert nm, Finset.prod_image ci.injOn] at ey
  obtain ⟨Z, π, Φ, ta, rg, fz⟩ := te p Y X T t {x, y} auxiliaryFullCondition ht (by simpa using xy) fun s hs => by
    obtain ⟨τ, κ, ov, h1, h2⟩ := lf s.toRingEquiv 1 (by simpa [ha] using mem_Fx_iff_forall_apply_eq.1 hs t rfl)
    exact ⟨τ, κ, ov.1, ov.2.1, by simpa [h1] using h2⟩
  obtain ⟨ι, κ, ov, i1, i2⟩ := lf (.refl _) (-1) fun _ _ => rfl
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap X.Ω T.KK).injective
  have hx : x ∈ fx X.Ω T.af ⊤ := xy ▸ subset_adjoin _ _ (by simp)
  have hy : ∃ y ∈ fx X.Ω T.af ⊤, ι y ≠ y := ⟨y, xy ▸ subset_adjoin _ _ (by simp), by simpa [i2, CharZero.neg_eq_self_iff] using y0⟩
  have hy1 : LiesOverDoubleCoverInvolution T x ι κ := ⟨hx, rk, ⟨ov.1, ov.2.1, by simp [i1]⟩, hy⟩
  have hy2 : LiesOverDoubleCoverInvolution T x⁻¹ ι κ := ⟨inv_mem hx, by
    rw [← rk, le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ x))) (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ x⁻¹)))], ⟨ov.1, ov.2.1, by simp [i1]⟩, hy⟩
  have sj : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∃ e, π e = s := fun s hs => rg.ge (Fx_le_Fx_of_subset (by simp) hs)
  have ic : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → Set.InjOn (X.ev V) X.ConstantField₃ := by
    rintro V v _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    rw [placeValue_const v, placeValue_const v] at h; rw [h]
  have fin : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → ∀ R, LiesOverGaussPoint V x R → ∀ e, π e ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) → π e • V = V → ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → Z.κ e d = q * d * q⁻¹ := fun V v m R gs e h1 h2 => by
    refine inertia_acts_inner_on_gaussPoint_group ce hr ht T auxiliaryFullCondition v ((Polynomial.X - C ⟨t, m⟩) * ∏ i, (Polynomial.X - C ⟨_, c_mem_valuationSubring v (a i)⟩)) (by simp [ey, Polynomial.map_prod]) ?_ xy gs h1 h2 (ta.2.1 e)
      (fz e _ (by simp)) (fz e _ (by simp))
    rintro ⟨h, hh⟩
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at hh
    have := congrArg natDegree hh
    rw [← sq, natDegree_pow, (monic_X_sub_C _).natDegree_mul (monic_prod_X_sub_C _ _), natDegree_X_sub_C, natDegree_finsetProd_X_sub_C_eq_card] at this
    simp at this; omega
  have mB : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → ∀ b ∈ insert t (Finset.univ.image (X.c ∘ a)), b ∈ V := fun V v m => by simp [m, c_mem_valuationSubring v]
  have good : ∀ V ∈ X.PP t (Set.range a)ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ Z.κ e = 1 := fun V ⟨v, m, n⟩ s hs sV => by
    obtain ⟨e, rfl⟩ := sj s hs
    obtain ⟨R, -, -, u, -⟩ := gt p Y _ T auxiliaryFullCondition (Qb p) V _ x (rs_ev_of_pl v) hx _ e1 (mB V v m) (by
      rw [Finset.coe_insert, Set.injOn_insert (by simpa using nm)]
      exact ⟨(ic V v).mono (by simp [ClosedCurveField.ConstantField₃, Set.range_subset_iff]), by simpa [placeValue_const v] using n⟩)
    have gs := (u R).2 rfl
    obtain ⟨q, hq⟩ := fin V v m R gs e hs sV
    refine ⟨Z.j q⁻¹ * e, by rw [map_mul, ta.2.2.2.2.1.ge ⟨q⁻¹, rfl⟩, one_mul], MulEquiv.ext fun d => ?_⟩
    rw [map_mul, MulAut.mul_apply, kappa_j_apply_conj, hq d (SetLike.ext_iff.1 ((u (R.comap (T.af d : T.KK →+* T.KK))).1 ⟨fun c => by simp [T.lin.1, gs.1], fun c hc =>
      (valuation_comap_isEquiv _ _).eq_one_iff_eq_one.2 (by simpa [T.lin.1, (tower_mem_fixedField_top_iff T x).1 hx] using gs.2 c hc)⟩))]
    simp [mul_assoc]
  refine ⟨Y, Z, π, T, Φ, rfl, ta, rg, ?_, good⟩
  obtain ⟨V, γ, p1, p2, p3, p4, p5, p6⟩ := pr p X hp t _ a ht ai
  choose e he using fun i => sj _ (γ i).2
  refine oo p Y Z e (fun i => if i = Fin.last _ then -1 else 1) (hk p Y Z X π T Φ ta) (by simp) (fun l q => ?_) fun i => ⟨?_, ?_⟩
  · refine Multiplicative.toAdd.injective (eq_of_forall_dist_le fun ε hε => ?_)
    obtain ⟨W, w1, ⟨S, w2⟩, w3, w4⟩ := exists_normal_dist_character_lt Z ta l hε
    obtain ⟨w, hw, h⟩ := p6 ((W.map π).subgroupOf _) ⟨fun n ⟨w, hw, h⟩ s => (sj _ s.2).elim fun f hf => ⟨f * w * f⁻¹, w1.1 _ hw _, by simp [hf, h]⟩⟩
      ⟨S, S.finite_toSet, fun s hs => (sj _ s.2).elim fun f hf => ⟨f, w2 f (hf ▸ hs), hf⟩⟩ fun U hU s hs => (good U hU _ s.2 hs).elim fun f hf => ⟨f, w3 hf.2, hf.1⟩
    have : π ((List.ofFn e).prod * w⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_eq_one, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      exact congrArg _ (congrArg _ (funext he))
    exact (w4 _ ((W.mul_mem_cancel_right (inv_mem hw)).1 (w2 _ (this ▸ one_mem _))) q).le
  · rw [ta.2.2.2.2.2, MonoidHom.comp_apply, he, res_eq_one_iff_fixes_Cs]
    exact Fx_le_Fx_of_subset (Set.subset_insert _ _) (γ i).2
  induction i using Fin.lastCases with
  | cast i =>
    obtain ⟨v, m, n⟩ := p2 i
    obtain ⟨R, gs⟩ := (gx p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl v) hx).1 e1.1
    obtain ⟨q, hq⟩ := fin _ v m R gs (e _) (he _ ▸ (γ _).2) (he _ ▸ p1 _)
    refine ⟨_, r1 p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl v) hx ι κ _ R hy1 e1 ⟨mB _ v m, X.c (a i), by simp, t, by simp, tn _, (placeValue_const v _).trans n.symm, (ic _ v).mono ?_⟩ gs, fun l d hd => ?_⟩
    · simp [Finset.erase_insert nm, ClosedCurveField.ConstantField₃, Set.range_subset_iff]
    · simp [hq d hd]
  | last =>
    obtain ⟨R, gs⟩ := (gx p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl p3) hx).1 e1.1
    obtain ⟨m, n⟩ := inv_mem_and_ev_inv_eq_zero_of_notMem p3 p4
    obtain ⟨r, hr'⟩ := IsAlgClosed.exists_pow_nat_eq t two_pos
    have r0 : algebraMap X.Ω T.KK r ≠ 0 := by simpa using fun h : r = 0 => t0 (by simp [← hr', h])
    have o := ta.2.1 (e (.last _))
    obtain ⟨q, hq⟩ := inertia_acts_inner_on_gaussPoint_group ce hr ht T auxiliaryFullCondition p3 (x := x) (y := y / algebraMap _ _ r) ((C ⟨_, m⟩ * Polynomial.X - 1) * ∏ i, (Polynomial.X - C ⟨_, c_mem_valuationSubring p3 (a i)⟩))
      (by
        have : algebraMap X.Ω T.KK t ≠ 0 := by simpa using t0
        rw [div_pow, ← map_pow, hr', ey]; simp [Polynomial.map_prod]; field_simp)
      (by
        rintro ⟨h, hh⟩
        simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, placeValueRingHom_apply, n, placeValue_const p3, Polynomial.map_one, map_zero, zero_mul, zero_sub, neg_one_mul] at hh
        have u := (separable_prod_X_sub_C_iff.2 ai).squarefree h (by rw [← hh]; simp)
        have := natDegree_eq_zero_of_isUnit (u.mul u)
        rw [← hh, natDegree_neg, natDegree_finsetProd_X_sub_C_eq_card] at this
        simp at this; omega)
      (by
        rw [← xy]
        refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (subset_adjoin _ _ (by simp)) (div_mem (subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _))))
          (adjoin_le_iff.2 (Set.pair_subset (subset_adjoin _ _ (by simp)) ?_))
        simpa only [div_mul_cancel₀ _ r0, SetLike.mem_coe] using mul_mem (subset_adjoin X.Ω {x, y / algebraMap _ _ r} (.inr rfl)) (IntermediateField.algebraMap_mem _ r))
      gs (γ _).2 (p1 _) (τ := ι * Φ (e (.last _))) (κ := κ * Z.κ (e (.last _)))
      ⟨fun c => (congrArg ι (o.1 c)).trans (he _ ▸ ov.1 _), fun d z => (congrArg ι (o.2.1 d z)).trans (ov.2.1 _ _), by simp⟩
      ((congrArg ι (fz _ _ (by simp))).trans i1)
      (by
        show ι (Φ _ _) = _
        rw [map_div₀, fz _ _ (by simp), o.1, he, p5 r hr', map_div₀, ov.1, i2]; simp)
    refine ⟨_, r1 p Y _ T auxiliaryFullCondition (Qb p) _ _ x⁻¹ (rs_ev_of_pl p3) (inv_mem hx) ι κ _ R hy2 e2 ⟨?_, 0, by simp, t⁻¹, by simp, by simpa using t0.symm, (place_ev_zero p3).trans n.symm, (ic _ p3).mono ?_⟩
      ((gx p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl p3) hx).2 R gs).2.1, fun l d hd => ?_⟩
    · simpa [m] using fun i => (map_inv₀ X.c (a i) ▸ c_mem_valuationSubring p3 _ : (X.c (a i))⁻¹ ∈ V _)
    · intro b hb
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_image, Set.image_insert_eq] at hb
      obtain ⟨rfl | rfl | ⟨_, ⟨i, -, rfl⟩, rfl⟩, h⟩ := hb
      exacts [⟨0, map_zero _⟩, (h rfl).elim, ⟨_, map_inv₀ X.c (a i)⟩]
    · have := iv p Y _ T auxiliaryFullCondition x ι κ hy1 l (Z.κ (e (.last _)) d)
      rw [← MulAut.mul_apply, hq d hd] at this
      rw [← inv_eq_iff_eq_inv.2 this]; simp
end ProPGrothendieck.SurfaceActionWeightCriterion
