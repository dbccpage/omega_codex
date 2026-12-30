import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.ConjugateTowerZeros
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.CuspClassesAtPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.ZerosOverConstantClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TwoScaleZeros.TwoScales


namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem exists_parent_of_pairwise_not_eqv_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' M'' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z'' : PtAtEveryPrime M''} (s : StepAtEveryPrime z z')
    (s' : StepAtEveryPrime z' z'') (hk : s.k = 0) (hk' : s'.k = 0) {μ C μ' C' : ℝ} (hf : s.Fine μ C) (hf' : s'.Fine μ' C')
    (S : z.G.CC → Prop) (hS : ∀ x x', Eqv z.β x x' → S x → S x') {Q : Type} [Finite Q]
    (hc : ∀ XX, z.Reps XX → ∑ x ∈ XX.filter S, z.m x ≤ Nat.card Q) (x : Q → z''.G.CC)
    (hx : ∀ r, isClassOverSetAtEveryPrime s' (isClassOverSetAtEveryPrime s S) (x r)) (hn : ∀ r r', Eqv z''.β (x r) (x r') → r = r') {y : z'.G.CC}
    (hy : isClassOverSetAtEveryPrime s S y) : ∃ r, s'.Par (x r) y := by
  obtain ⟨x', e1, e2⟩ := Cm.cm_child_atEveryPrime h.h.cl s' hf' hy.1
  obtain ⟨r, e3⟩ := exists_eqv_of_pairwise_not_eqv_atEveryPrime h.h.cl z'' _ (isClassOverSet_of_eqv_atEveryPrime h.h.cl s' hk' hf' _) (fun _ a => a.1)
    (sum_multiplicity_isClassOverSet_le_atEveryPrime h.h.cl s' hk' hf' _ (isClassOverSet_of_eqv_atEveryPrime h.h.cl s hk hf S) (sum_multiplicity_isClassOverSet_le_atEveryPrime h.h.cl s hk hf S hS hc)) x hx hn x' ⟨e1, y, hy, e2⟩
  exact ⟨r, Cm.cm_par_atEveryPrime _ (Cm.clu_of_eqv_of_fine_depth_zero_atEveryPrime h.h.cl s' hk' hf' e1 (eqv_beta_symm₂_atEveryPrime _ e3) e2)⟩

theorem exhaustionAtOneLevel_of_statements_atEveryPrime (h : InAtEveryPrime p) (hef : PointFormValueAtZeroAtEveryPrime p) (hr : ThirdPartStatementAtEveryPrime p) (h3 : PointClassEigensectionValuesAtEveryPrime p)
    (hls : LimitClassHasPlaceCocycleAtEveryPrime p) (hne : AuxiliaryStatementAtEveryPrime p) (hwa : WeightOneFormsAlgebraicAtCuspsAtEveryPrime p) (hch : ChainOpenNormalCofinalAtEveryPrime p) (hmu : TotalMultiplicityOverClassAtEveryPrime p)
    (hei : VanishingCuspClassAtEveryPrime p) (hfl : CuspKillingLatticeExistsAtEveryPrime p) : ExhaustionAtOneLevelAtEveryPrime p := by
  classical
  intro X A c0 c t y U M z α H b T O hn hat hc hY hz hα hm hT hM hS hO hD
  have hI : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) := fun e => hc ((h.h.cuspCondition₂ X A ⊤ isOpen_univ).1 c c0 t 1 _
    (conj_ne_one_of_ne_one_atEveryPrime (cuspElement_ne_one_atEveryPrime X c)) (self_cyc _) (by simpa [← e] using self_cyc _)).1
  obtain ⟨N1, hN1, a1⟩ := hne X A T M.V O M.ex.1 hT hM hD
  obtain ⟨N2, hN2, a2⟩ := hfl X A c0 c t hat hI
  refine ⟨N1 ⊓ N2, hN1.inter hN2, fun W hW hle => ?_⟩
  obtain ⟨M1, z1, j, ι, φ, rfl, hz1, hs, hcnt⟩ := hmu X A M z W hz hW
  obtain ⟨-, -, hnm⟩ := (hch X A M.V).1 _ M.ex.1 hW
  have h0 := ab_eq_zero_of_mem_cusp_group_atEveryPrime h hs hz hY
  obtain ⟨y1, Mf, zf, s, hk, hzf, hYf, hkill⟩ := a2 M1 z1 (hle.trans inf_le_right) hz1 h0
  obtain ⟨M2, z2, s', hk', hf2, hz2, -⟩ := h.h.stepEx X A Mf zf hzf 0
  have hV := Cm.step_V_eq_of_depth_zero_atEveryPrime s hk
  have hV2 : M2.V = M1.V := (Cm.step_V_eq_of_depth_zero_atEveryPrime s' hk').trans hV
  have hy1 : y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ M1.V := hYf.2.2.1 ▸ self_cyc y1
  have hY1 : IsCuspGeneratorAtLevelAtEveryPrime M1 c t y1 M1.V := ⟨M1.ex.1, le_rfl, hYf.2.2.1, hy1.2, h0 y1 hy1⟩
  obtain ⟨H1, hα1⟩ := exists_cuspF_comp_symm₂_atEveryPrime h A hs hY hY1 hα
  obtain ⟨xf, hxf, hxl⟩ := exists_cusp_classes_tendsto₂_atEveryPrime h hei hn s hk hz1 hzf hY1 hYf hα1
  obtain ⟨μ0, C0, hμ, hF⟩ := Cm.cm_fine_atEveryPrime h.h.step s
  obtain ⟨μ, C, -, hF'⟩ := exists_fine_scaledSecondStep_atEveryPrime h s s'
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let S : z1.G.CC → Prop := fun x => ∃ a, x = φ (linAtEveryPrime z α + z.β a)
  have hS1 : ∀ x x', Eqv z1.β x x' → S x → S x' := by
    rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩
    exact ⟨a' + j a, by rw [sub_beta_eq_map_atEveryPrime hs, ← map_add, beta_add₂_atEveryPrime, add_assoc]⟩
  let κ : Fin (M.d + 1) ↪ Fin (M2.d + 1) := ι.toEmbedding.trans (s.ι.trans s'.ι)
  have hfm : ∀ i, ∀ v ∈ M2.V, fmAtEveryPrime z2 (κ i) v = fmAtEveryPrime z i v := fun i v hv => by
    rw [← sub_form_apply_eq_atEveryPrime hs i v (hV2 ▸ hv)]
    change form (z2.c (s'.ι (s.ι (ι i)))) _ = form _ _
    rw [s'.hc, ← s'.hπ v hv, s.hc, ← s.hπ v (Cm.cm_le_atEveryPrime s' hv)]
  have hsh : Shr iteratedHyperfilter (Finset.univ.map κ : Finset _) fun n => twoStepExponentAtEveryPrime s s' (unpairFst n) (unpairSnd n) := by
    rw [← Finset.map_map, Finset.map_univ_equiv]
    exact iteratedUltrafilter_shrinks_along_steps_atEveryPrime s s'
  have hnt : ZerosTendToPlaceWithExponents₂AtEveryPrime p (Finset.univ.map κ : Finset _) (fun n => twoStepExponentAtEveryPrime s s' (unpairFst n) (unpairSnd n)) iteratedHyperfilter := by
    rw [← Finset.map_map, Finset.map_univ_equiv]
    refine AbsoluteGrothendieck.W82.N2.n2_main_atEveryPrime h _ (Set.range s'.ι) (fun l hl => ?_) (twoStepExponentAtEveryPrime s s') fun N N' l => ⟨fun hl => ?_, ?_, fun hl => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hl
      exact ⟨_, rfl⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hl
      simp only [twoStepExponentAtEveryPrime, Cm.cm_ex]
      rw [if_pos ⟨_, rfl⟩, if_pos (show (s.ι.trans s'.ι) i ∈ unscaledFormIndicesAtEveryPrime s s' from fun j' e => ⟨i, s'.ι.injective e.symm⟩)]
    · rintro hl ⟨i, rfl⟩
      simp only [twoStepExponentAtEveryPrime, Cm.cm_ex]
      rw [if_pos ⟨_, rfl⟩, if_neg (show s'.ι i ∉ unscaledFormIndicesAtEveryPrime s s' from fun e => by
        obtain ⟨i', rfl⟩ := e i rfl
        exact hl (Finset.mem_map_of_mem (s.ι.trans s'.ι) (Finset.mem_univ i'))), zero_add]
    · simp only [twoStepExponentAtEveryPrime, Cm.cm_ex]
      rw [if_neg hl, if_pos (show l ∈ unscaledFormIndicesAtEveryPrime s s' from fun j' e => absurd ⟨j', e⟩ hl), add_zero]
  let Q := M.V ⧸ M1.V.subgroupOf M.V
  have : Finite Q := Subgroup.quotient_finite_of_isOpen' _ _ M.ex.1 (M1.ex.1.preimage continuous_subtype_val)
  let f : Q → X.F := fun r => (r.out : M.V)⁻¹
  have hf : ∀ r, f r ∈ M.V := fun r => M.V.inv_mem r.out.2
  let zn : ℕ → PtAtEveryPrime M2 := fun n => (scaledSecondStepAtEveryPrime s s' (unpairFst n)).pt (unpairSnd n)
  have hsc : SclAtEveryPrime z2 zn fun n => twoStepExponentAtEveryPrime s s' (unpairFst n) (unpairSnd n) := fun n l => scaledSecondStep_pt_c_eq_pow_smul_atEveryPrime s s' _ _ l
  choose T1 φ1 g B U1 io x q O1 b1 b2 b3 b4 b5 b6 b7 b8 using fun r : Q => exists_conjugate_tower_zeros_near_place_atEveryPrime h h3 hls T O hD hz hS hO hz2 hf2
    (hV2 ▸ hs.1) κ hfm zn _ iteratedHyperfilter hsc hsh hnt (hf r)
  have c1 : ∀ r, ∀ᶠ n in (iteratedHyperfilter : Filter ℕ),
      isClassOverSetAtEveryPrime ((scaledSecondStepAtEveryPrime s s' (unpairFst n)).scale (unpairSnd n)) (isClassOverSetAtEveryPrime (s.scale (unpairFst n)) S) (x r n) := fun r => by
    obtain ⟨κ1, k1, k2⟩ := exists_limit_class_two_steps_atEveryPrime h s s' (x r) ((b7 r).mono fun n a => a.2.1)
    have k3 : S κ1 := ⟨b + M.ab (f r), s.φ.injective (s'.φ.injective (by
      rw [b8 r _ k1, linAtEveryPrime, PtAtEveryPrime.β, ← Finset.sum_add_distrib, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← map_add, map_mul, map_mul, map_mul, hs.2.2.2.2.1, hs.2.2.2.2.2, s.mapCompEmbedding, s.φ_θ, s'.mapCompEmbedding,
        s'.φ_θ, form_apply_add, add_assoc]
      rfl))⟩
    refine k2.mono fun n a => ?_
    obtain ⟨d1, y2, ⟨d2, _, rfl, d3⟩, d4⟩ := a
    exact ⟨d1, y2, ⟨d2, _, k3, d3⟩, d4⟩
  have c2 : ∀ r r', ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), Eqv (onAtEveryPrime z2 (zn n)).β (x r n) (x r' n) → r = r' := fun r r' => by
    by_cases e : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), Eqv (onAtEveryPrime z2 (zn n)).β (x r n) (x r' n)
    · have e1 := a1 M2 z2 zn _ iteratedHyperfilter (hV2 ▸ hW) (hV2 ▸ hle.trans inf_le_left) hf2 hsc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hf r) (hf r') (b1 r) (b1 r') (b2 r) (b2 r') (b6 r) (b6 r') ((b7 r).and ((b7 r').and e))
      have e2 : r' = r := by
        rw [← r.out_eq', ← r'.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]
        rw [hV2] at e1
        simpa [f] using e1
      exact Eventually.of_forall fun _ _ => e2.symm
    · exact (Ultrafilter.eventually_not.mpr e).mono fun n a b => absurd b a
  obtain ⟨κ0, -, k2, k3⟩ := Cm.exists_limit_class_eventually_clu_atEveryPrime h.h.cl s hμ (hyperfilter ℕ) id (fun m a b => (hF m a b).filter_mono hU) xf
    (Eventually.of_forall fun N => (hxf N).1)
  have k4 : S κ0 := ⟨0, by
    rw [s.φ.injective (tendsto_nhds_unique k2 (hxl.mono_left hU)), ← sub_map_lin_atEveryPrime hs]
    simp [PtAtEveryPrime.β, form]⟩
  let P : Q → ℕ → ℕ → ℕ → Prop := fun r N N' n => IsPtAtEveryPrime (T1 r).toPre0AtEveryPrime M2.V z2.G (io r n) (q r n) ∧
    ((scaledSecondStepAtEveryPrime s s' N).pt N').eta (x r n) = - z2.G.hy (fun δ => M2.ab (q r n δ)) ∧ ((scaledSecondStepAtEveryPrime s s' N).pt N').Cl (x r n) ∧
    ∃ κ, ((scaledSecondStepAtEveryPrime s s' N).scale N').Par (x r n) κ ∧ (s.pt N).eta κ = 0
  have c3 : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), ∃ r ∈ (Set.univ : Set Q), P r (unpairFst n) (unpairSnd n) n := by
    filter_upwards [eventually_all.mpr c1, eventually_all.mpr fun r => eventually_all.mpr (c2 r), eventually_all.mpr b7,
      tendsto_unpairFst_hyperfilter.eventually k3, tendsto_unpairFst_hyperfilter.eventually ((hF μ0 hμ le_rfl).filter_mono hU),
      (eventually_iteratedHyperfilter_unpair_iff fun N N' _ => ((scaledSecondStepAtEveryPrime s s' N).scale N').Fine (μ N) (C N)).mpr
        (Eventually.of_forall fun N => (hF' N).2 _ (hF' N).1 le_rfl)] with n d1 d2 d3 d4 d5 d6
    obtain ⟨r, e⟩ := exists_parent_of_pairwise_not_eqv_atEveryPrime h (s.scale (unpairFst n)) ((scaledSecondStepAtEveryPrime s s' (unpairFst n)).scale (unpairSnd n)) hk hk' d5 d6 S hS1
      (fun XX hX => by
        have := hcnt (linAtEveryPrime z α) XX hX
        rw [hm, mul_one] at this
        exact le_of_eq (by convert this; rfl)) (fun r => x r n) d1 d2 ⟨(hxf (unpairFst n)).1, κ0, k4, d4⟩
    exact ⟨r, trivial, (d3 r).2.2.1, (d3 r).2.2.2.1, (d3 r).2.1, xf (unpairFst n), e, (hxf (unpairFst n)).2⟩
  obtain ⟨r, -, hr0⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp c3
  obtain ⟨l, hl⟩ := exists_valuation_lt_of_over_constant_classes_atEveryPrime h hef hr s s' hzf hz2 (T1 r) (b2 r).2.1 ((b3 r).elim fun i e => ⟨_, e⟩) (io r) (x r) (q r)
    (O1 r) (b5 r) (P r) hr0 fun _ _ _ a => a
  have c4 := lead_of_valuation_lt₂_atEveryPrime h hwa (T1 r) (O1 r) s' hk' hzf hz2 (b2 r).2.1 (hV2 ▸ hy1.2) ⟨c, t, hy1.1⟩ hkill l hl
  rw [hV2] at c4
  exact ⟨f r, hf r, fun y2 e => lead_conj_of_conjugate_tower_atEveryPrime h (b1 r) (b4 r) M1.ex.1 (fun v => ⟨fun a => by
    simpa [mul_assoc] using hnm _ (M.V.inv_mem (hf r)) _ a, hnm _ (hf r) v⟩) hy1.2 e.2 (hYf.2.2.1 ▸ e) c4⟩

end

end AbsoluteGrothendieck.W82.G3
