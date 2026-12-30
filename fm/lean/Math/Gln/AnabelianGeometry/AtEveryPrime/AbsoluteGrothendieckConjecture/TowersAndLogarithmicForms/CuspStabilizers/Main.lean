import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspStabilizers.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspStabilizers.NormalSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding


namespace AbsoluteGrothendieck.CrossedProductTowers.CuspStabilizers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.LA AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {T : PreAtEveryPrime A} {V : Subgroup X.F}

theorem e1_form_atEveryPrime (hO : DifferentialOfCharacterAtEveryPrime p) (hV : IsOpen (V : Set X.F)) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : ∃ g : T.M V, (g : T.KK) ∈ T.Frm V ∧ ∀ O ν, T.Gen V O ν →
      (w ν = 0 → 0 ≤ formOrder₂ (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O) g) ∧ (w ν ≠ 0 → g ≠ 0 ∧ formOrder₂ (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O) g < 0) := by
  obtain ⟨⟨g, hg, -⟩, h⟩ := (hO X A T V hV).1 w hw
  obtain ⟨g0, rfl, h1⟩ := (h g hg).2.1
  refine ⟨g0, ⟨w, hw, hg⟩, fun O ν hν => ?_⟩
  obtain ⟨h2, h3⟩ := h1 (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O) O ν rfl hν
  have h4 : w ν ≠ 0 → formOrder₂ (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O) g0 < 0 := fun h0 => not_le.1 fun h5 => h0 (by
    rw [← h3, dlog_resF_eq_zero_of_isRegularAt _ ((regular_iff _ _).2 h5), map_zero])
  refine ⟨fun h0 => ?_, fun h0 => ⟨fun h5 => ?_, h4 h0⟩⟩
  · rcases h2 with rfl | h2
    · exact (ordw_zero_eq_zero _).ge
    · exact h2.2 h0
  · have := h4 h0
    rw [h5, ordw_zero_eq_zero] at this
    exact lt_irrefl _ this

theorem e1_keep_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (hC : Cus_Cut_atEveryPrime p) (hF : T.Full) (hV : IsOpen (V : Set X.F))
    (h3 : ∀ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F),
      (∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s) → 3 ≤ N)
    {g : X.F} (hg : ∀ z ∈ T.CoverFunctionField V, T.a g z = z) (c0 : Fin X.n) (t0 : X.F) :
    ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), g * t0 = v * t0 * s := by
  classical
  haveI := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T.toPre0AtEveryPrime hV
  obtain ⟨N, c, t, h1, h2⟩ := (hC X A V hV).2
  obtain ⟨y, hy⟩ : ∃ y : Fin N → X.F, ∀ i, y i =
      (t i * X.x (c i) * (t i)⁻¹) ^ V.relIndex (Cyc (t i * X.x (c i) * (t i)⁻¹)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h4, -, h5⟩ := h2 y hy
  have key : ∀ (O : Place (Qb p) T.KK) (i : Fin N) (v s : X.F), v ∈ V → s ∈ Cyc (X.x (c i)) →
      (∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (v * t i * s * X.x (c i) * (v * t i * s)⁻¹)) →
      ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, w (gnAtEveryPrime T V O) = 0 ↔ w (y i) = 0 := by
    intro O i v s hv hs hst w hw
    have e1 : v * t i * s * X.x (c i) * (v * t i * s)⁻¹ = v * (t i * X.x (c i) * (t i)⁻¹) * v⁻¹ := by
      rw [← conjCuspParam_one_atEveryPrime (A := A), conjCuspParam_mul_atEveryPrime _ _ _ hs, conjCuspParam_one_atEveryPrime]
    have hyV : y i ∈ V := (h4 i ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _) :
      y i ∈ Cyc (t i * X.x (c i) * (t i)⁻¹) ⊓ V).2
    have e2 : ∀ d, d ∈ Cyc (gnAtEveryPrime T V O) ↔ d ∈ Cyc (v * y i * v⁻¹) := fun d => by
      rw [(inertiaGenerator_spec_atEveryPrime hG hV O).1, hst, e1, mem_cyc_conj_iff_conj_mem, mem_cyc_conj_iff_conj_mem v (y i), h4, Subgroup.mem_inf,
        V.mul_mem_cancel_right hv, V.mul_mem_cancel_left (inv_mem hv), and_comm]
    rw [← (e1_conj_atEveryPrime hw.2.1).2 v hv _ hyV]
    exact ⟨fun h => e1_van_atEveryPrime hV hw (inertiaGenerator_mem_atEveryPrime hG hV O).1 h
        ((e2 _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))),
      fun h => e1_van_atEveryPrime hV hw (mul_mem (mul_mem hv hyV) (inv_mem hv)) h
        ((e2 _).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))⟩
  obtain ⟨i, ⟨rfl, v, hv, s, hs, e⟩, -⟩ := h1 c0 t0
  obtain ⟨i', ⟨hi', v', hv', s', hs', e'⟩, -⟩ := h1 (c i) (g * t0)
  by_cases hii : i' = i
  · subst hii
    exact ⟨v' * v⁻¹, mul_mem hv' (inv_mem hv), s⁻¹ * s', mul_mem (inv_mem hs) hs', by rw [e', e]; group⟩
  exfalso
  obtain ⟨O, hO1, -⟩ := hF.2.2.1 (c i) t0
  obtain ⟨O', hm⟩ := lb_ex_atEveryPrime (T := T.toPre0AtEveryPrime) (mem_geometricSubgroup_of_eq_top_atEveryPrime _ hF.1 g) O
  have hO2 : ∀ d, T.MapsPlaceTo₃ d O' O' ↔ d ∈ Cyc (g * t0 * X.x (c i) * (g * t0)⁻¹) := fun d => by
    rw [show g * t0 * X.x (c i) * (g * t0)⁻¹ = g * (t0 * X.x (c i) * t0⁻¹) * g⁻¹ by group, mem_cyc_conj_iff_conj_mem, ← hO1]
    exact ⟨fun h => by simpa [mul_assoc] using lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime hm h) (lb_mv_inv_atEveryPrime hm),
      fun h => by simpa [mul_assoc] using lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime (lb_mv_inv_atEveryPrime hm) h) hm⟩
  have k1 := key O i v s hv hs (e ▸ hO1)
  have k2 := key O' i' v' s' hv' (hi' ▸ hs') (by rw [hi', ← e']; exact hO2)
  obtain ⟨j, hj, hj'⟩ := e1_third (h3 N c t h1) i i'
  obtain ⟨-, w1, a1, a2⟩ := h5 (Pi.single i 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨-, w2, b1, b2⟩ := h5 (Pi.single i' 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨g1, c1, c2⟩ := e1_form_atEveryPrime (T := T) hO hV a1
  obtain ⟨g2, d1, d2⟩ := e1_form_atEveryPrime (T := T) hO hV b1
  obtain ⟨f1, f2⟩ := (c2 O _ (inertiaGenerator_spec_atEveryPrime hG hV O)).2 (by rw [Ne, k1 _ a1, a2]; simp [hj.symm])
  have f3 := (c2 O' _ (inertiaGenerator_spec_atEveryPrime hG hV O')).1 (by rw [k2 _ a1, a2]; simp [hj'.symm, hii])
  have f4 := (d2 O _ (inertiaGenerator_spec_atEveryPrime hG hV O)).1 (by rw [k1 _ b1, b2]; simp [hj.symm, Ne.symm hii])
  obtain ⟨f5, f6⟩ := (d2 O' _ (inertiaGenerator_spec_atEveryPrime hG hV O')).2 (by rw [Ne, k2 _ b1, b2]; simp [hj'.symm])
  have hz : ((g1 / g2 : T.M V) : T.KK) ∈ T.CoverFunctionField V := IntermediateField.subset_adjoin _ _ ⟨_, c1, _, d1, rfl⟩
  have h6 := hm.2 ((g1 / g2 : T.M V) : T.KK)
  rw [hg _ hz] at h6
  have h7 : g1 / g2 ∈ (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O).1 ↔ g1 / g2 ∈ (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime V O').1 := h6
  rw [mem_iff_ord, mem_iff_ord, ord_div _ f1 f5, ord_div _ f1 f5] at h7
  rw [ordw_eq_ord_add_ordw_one _ f1] at f2 f3
  rw [ordw_eq_ord_add_ordw_one _ f5] at f4 f6
  omega

theorem e1_mono_atEveryPrime (hO : DifferentialOfCharacterAtEveryPrime p) (hV : IsOpen (V : Set X.F)) {V' : Subgroup X.F} (hV' : IsOpen (V' : Set X.F))
    (h : V' ≤ V) : T.CoverFunctionField V ≤ T.CoverFunctionField V' := by
  haveI := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T.toPre0AtEveryPrime hV
  have h1 : T.Frm V ⊆ T.Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨w, (((hO X A T V hV).1 w hw).2 g hg).2.2.1 V' hV' h⟩
  exact IntermediateField.adjoin.mono _ _ _ fun z ⟨g, hg, g', hg', e⟩ => ⟨g, h1 hg, g', h1 hg', e⟩
variable (p)

theorem cofinalFunctionField_of_galoisTheory_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (hC : Cus_Cut_atEveryPrime p) : CofinalFunctionFieldAtEveryPrime p := by
  classical
  intro X A T hF N hN
  obtain ⟨N0, hN0, h3⟩ := e1_three_atEveryPrime X
  obtain ⟨B, hB⟩ := T.fin
  choose U hU hU2 using hF.2.1
  have ho : IsOpen ((N ∩ N0 : Set X.F) ∩ ⋂ z ∈ insert T.x B, U z) :=
    (hN.inter hN0).inter (isOpen_biInter_finset fun z _ => hU z)
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
    ⟨⟨N.one_mem, N0.one_mem⟩, Set.mem_iInter₂.2 fun z _ => (U z).one_mem⟩
  obtain ⟨V, hV, hn, hVW, hg⟩ := e1_grp_atEveryPrime hC A (W := W.toSubgroup) W.isOpen (h3 _ fun a ha => (hW ha).1.2)
  have hz : ∀ z ∈ insert T.x B, z ∈ T.CoverFunctionField V := fun z h =>
    e1_mono_atEveryPrime hO (hU z) hV (fun a ha => Set.mem_iInter₂.1 (hW (hVW ha)).2 z h) (hU2 z)
  have hR : ∀ r : RatFunc (Qb p), algebraMap _ T.KK r ∈ T.CoverFunctionField V := fun r => by
    have h1 : ∀ q : Polynomial (Qb p), algebraMap (RatFunc (Qb p)) T.KK (algebraMap _ _ q) ∈ T.CoverFunctionField V := fun q => by
      induction q using Polynomial.induction_on with
      | C c =>
        rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
        exact IntermediateField.algebraMap_mem _ c
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | monomial n c ih =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]
        exact mul_mem ih (hz _ (Finset.mem_insert_self _ _))
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact div_mem (h1 _) (h1 _)
  have hM : ∀ z : T.M ⊤, (z : T.KK) ∈ T.CoverFunctionField V := fun z => by
    have h1 := hB z fun e he => by
      have h2 : (e : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left := by ext <;> simp [he]
      have h4 := (mem_fixedField_iff_lineAction_atEveryPrime _ hF.1 ⊤ _).1 z.2 (e : ArithSemidirectProduct₂AtEveryPrime A).left (Subgroup.mem_top _)
      rwa [show e = ⟨_, mem_geometricSubgroup_of_eq_top_atEveryPrime _ hF.1 (e : ArithSemidirectProduct₂AtEveryPrime A).left⟩ from Subtype.ext h2]
    generalize (z : T.KK) = y at h1
    induction h1 using Submodule.span_induction with
    | mem x hx => exact hz _ (Finset.mem_insert_of_mem hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => rw [Algebra.smul_def]; exact mul_mem (hR r) hx
  refine ⟨V, hV, hn, fun a ha => (hW (hVW ha)).1.1, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨-, hgal, h4, -⟩ := hG X A T.toPre0AtEveryPrime ⊤ isOpen_univ
    let L : IntermediateField (T.M ⊤) T.KK := Subfield.toIntermediateField (T.CoverFunctionField V).toSubfield hM
    have : z ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      intro γ hγ
      obtain ⟨d, ⟨h5, h6⟩, -⟩ := h4 γ
      rw [h6]
      exact h d ⟨h5.1, hg d (e1_keep_atEveryPrime hG hO hC hF hV (h3 V fun a ha => (hW (hVW ha)).1.2) fun y hy =>
        (h6 y).symm.trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ y hy))⟩
    exact this
  · haveI := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T.toPre0AtEveryPrime hV
    have h1 : ∀ g ∈ T.Frm V, g ∈ T.M V := fun g ⟨w, hw, hg⟩ => by
      obtain ⟨g0, rfl, -⟩ := (((hO X A T V hV).1 w hw).2 g hg).2.1
      exact g0.2
    exact (IntermediateField.adjoin_le_iff (T := (T.M V).restrictScalars (Qb p))).2
      (by rintro y ⟨g, hg, g', hg', rfl⟩; exact div_mem (h1 g hg) (h1 g' hg')) h

end

end AbsoluteGrothendieck.CrossedProductTowers.CuspStabilizers
