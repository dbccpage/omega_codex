import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.MellinTransforms
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MaximalParabolic
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.D
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass dm_class_eq_card Cu)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl cl_rx')
open LocalHarmonicAnalysis.WhittakerTypeLFactors (HasWhittakerTypeFunctional HasIrreducibleGenericBlocks IsReindexedLPolynomial LL SatisfiesTemperedBound)
open AutomorphicRepresentationsGL.Red (rv rπ du th)
variable {x : Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {β : SymplecticTransfer.Blocks n} {Δ : ∀ i, Rp (GLv (β.B i) x.v)}
  {β' : SymplecticTransfer.Blocks m} {Δ' : ∀ i, Rp (GLv (β'.B i) x.v)}
theorem lt_good (h : IsLanglandsType β Δ) (i) : (Δ i).Good := by
  obtain ⟨t, -, h⟩ := h
  obtain ⟨m, σ, k, s, -⟩ := h i
  exact LocalHarmonicAnalysis.WhittakerTypeLFactors.reindex_reindex_symm₂ (Fintype.equivFin _) (Δ i) ▸ AutomorphicRepresentationsGL.Lc.good_reidx _ s.2.1
theorem exists_segment_of_langlandsType (h : IsLanglandsType β Δ) (i) : ∃ p : Cl x × ℕ, Cu p.1 ∧ qs p = cl (Δ i) := by
  obtain ⟨t, -, h⟩ := h
  obtain ⟨m, σ, k, s, -⟩ := h i
  have sg : LocalHarmonicAnalysis.GeometricLemma.IsSegmentClassOf (cl (Δ i)) (cl σ) k := ⟨_, _, _, _, s, cl_rx' _ _, rfl⟩
  exact ⟨(cl σ, k), sg.cu, segmentClass_eq_of_isSegment sg⟩
theorem dm_pos_and_gp_of_langlandsType (G : GoodPsi x ψ) (h : IsLanglandsType β Δ) (i) : 0 < dm (cl (Δ i)) ∧ IsGenericClass ψ (cl (Δ i)) := by
  obtain ⟨p, c, e⟩ := exists_segment_of_langlandsType h i
  exact e ▸ ⟨dm_qs_pos c, gp_qs_of_goodPsi G c⟩
theorem dm_pos_and_GP_of_GB (h : HasIrreducibleGenericBlocks Δ ψ) (i) : 0 < dm (cl (Δ i)) ∧ IsGenericClass ψ (cl (Δ i)) := by
  have g := AutomorphicRepresentationsGL.Lc.good_reidx (Fintype.equivFin _).symm (h i).1
  refine ⟨by rw [dm_class_eq_card (h i).1]; exact LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i, ?_⟩
  have := (generic_class_iff_generic (ψ := ψ) g).2 (h i).2
  rwa [cl_rx'] at this
theorem gb_of_langlandsType (G : GoodPsi x ψ) (h : IsLanglandsType β Δ) : HasIrreducibleGenericBlocks Δ ψ := fun i => ⟨lt_good h i,
  (generic_class_iff_generic (AutomorphicRepresentationsGL.Lc.good_reidx (Fintype.equivFin _).symm (lt_good h i))).1 (by rw [cl_rx']; exact (dm_pos_and_gp_of_langlandsType G h i).2)⟩
theorem lt_wt (G : GoodPsi x ψ) (h : IsLanglandsType β Δ) : HasWhittakerTypeFunctional (parabolicProduct β Δ) ψ := (gb_of_langlandsType G h).wt G
theorem exists_antitone_tempered_exponents (G : GoodPsi x ψ) (h : IsLanglandsType β Δ) : ∃ t : Fin β.r → ℝ, Antitone t ∧ ∀ i, SatisfiesTemperedBound (Δ i) (t i) := by
  obtain ⟨t, a, h⟩ := h
  refine ⟨t, a, fun i => ?_⟩
  obtain ⟨m, σ, k, s, e⟩ := h i
  exact (LocalHarmonicAnalysis.Ja.segment_exponent_condition (LocalHarmonicAnalysis.WhittakerTypeLFactors.r1 LocalHarmonicAnalysis.j31) G s e).satisfiesTemperedBound_of_reindex _
theorem lb_lp (G : GoodPsi x ψ) (h : HasIrreducibleGenericBlocks Δ ψ) (h' : HasIrreducibleGenericBlocks Δ' ψ) (i j) : IsReindexedLPolynomial (Δ i) (Δ' j) ψ (InverseLocalLPolynomial ψ (cl (Δ i)) (cl (Δ' j))) := by
  have := isLFactor_lPolynomial G (ρ := reindexToFin (Δ i)) (ρ' := reindexToFin (Δ' j))
  simp only [reindexToFin, cl_rx'] at this
  exact (LocalHarmonicAnalysis.WhittakerTypeLFactors.LF_iff_LL G.1 G.2 (AutomorphicRepresentationsGL.Lc.good_reidx _ (h i).1).1 (AutomorphicRepresentationsGL.Lc.good_reidx _ (h' j).1).1).1
    (this (dm_pos_and_GP_of_GB h i).1 (dm_pos_and_GP_of_GB h' j).1 (dm_pos_and_GP_of_GB h i).2 (dm_pos_and_GP_of_GB h' j).2)
theorem st_lp (G : GoodPsi x ψ) (hn : 0 < n) (hm : 0 < m) (h : HasIrreducibleGenericBlocks Δ ψ) (h' : HasIrreducibleGenericBlocks Δ' ψ) {t t'} (a : Antitone t) (a' : Antitone t')
    (T : ∀ i, SatisfiesTemperedBound (Δ i) (t i)) (T' : ∀ i, SatisfiesTemperedBound (Δ' i) (t' i)) {P} (L : LL (parabolicProduct β Δ) (parabolicProduct β' Δ') ψ P) :
    P = ∏ i, ∏ j, InverseLocalLPolynomial ψ (cl (Δ i)) (cl (Δ' j)) :=
  LocalHarmonicAnalysis.WhittakerTypeLFactors.inducedLFactorMultiplicative_of_gamma LocalHarmonicAnalysis.j31 G _ _ _ β β' Δ Δ' t t' _ P rfl hn hm h h' a a' T T' (lb_lp G h h') L
theorem lFactor_dual_indR_eq_prod (G : GoodPsi x ψ) (hn : 0 < n) (hm : 0 < m) (h : HasIrreducibleGenericBlocks Δ ψ) (h' : HasIrreducibleGenericBlocks Δ' ψ) {t t'} (a : Antitone t) (a' : Antitone t')
    (T : ∀ i, SatisfiesTemperedBound (Δ i) (t i)) (T' : ∀ i, SatisfiesTemperedBound (Δ' i) (t' i)) {P} (L : LL (th (parabolicProduct β Δ)) (th (parabolicProduct β' Δ')) ψ P) :
    P = ∏ i, ∏ j, InverseLocalLPolynomial ψ (mirrorClass (cl (Δ i))) (mirrorClass (cl (Δ' j))) := by
  have e := st_lp G hn hm h.rv h'.rv (t := fun i => -t i.rev) (t' := fun i => -t' i.rev)
    (fun i j e => neg_le_neg (a (Fin.rev_le_rev.2 e))) (fun i j e => neg_le_neg (a' (Fin.rev_le_rev.2 e)))
    (fun i => (T _).du.rx _) (fun i => (T' _).du.rx _) ((LocalHarmonicAnalysis.WhittakerTypeLFactors.LL_congr_of_Wh_eq LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_induced_reverse LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_induced_reverse).1 L)
  rw [e]
  simp only [rπ, cl_rx', ← mirrorClass_cl]
  exact (Finset.prod_congr rfl fun i _ => Equiv.prod_comp Fin.revPerm.symm
    fun j => InverseLocalLPolynomial ψ (mirrorClass (cl (Δ (Fin.revPerm.symm i)))) (mirrorClass (cl (Δ' j)))).trans
    (Equiv.prod_comp Fin.revPerm.symm fun i => ∏ j, InverseLocalLPolynomial ψ (mirrorClass (cl (Δ i))) (mirrorClass (cl (Δ' j))))
theorem lp_seg (G : GoodPsi x ψ) {a c : Cl x} {p : Cl x × ℕ} (hp : Cu p.1) (e : qs p = a) (c0 : 0 < dm c) {M} (s : IsUnlinkedSegmentProduct c M) :
    InverseLocalLPolynomial ψ a c = ((M.map qs).map fun b => InverseLocalLPolynomial ψ a b).prod ∧ InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass c) = ((M.map qs).map fun b => InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass b)).prod := by
  subst e
  have p0 := dm_qs_pos hp
  constructor
  · rw [lPolynomial_eq_prod_segments G p0 c0 (isUnlinkedSegmentProduct_qs_singleton hp) s]; simp [LpM]
  · rw [lPolynomial_eq_prod_segments G ((rank_classDual _).symm ▸ p0) ((rank_classDual _).symm ▸ c0) ((isUnlinkedSegmentProduct_qs_singleton hp).isUnlinkedSegmentProduct_dual_class p0) (s.isUnlinkedSegmentProduct_dual_class c0)]
    simp only [LpM, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_map, Function.comp, qs_thc_eq_thc_qs hp]
    exact congrArg _ (Multiset.map_congr rfl fun q m => by rw [qs_thc_eq_thc_qs (s.cu q m)])
theorem le_std (G : GoodPsi x ψ) (hn : 0 < n) (hm : 0 < m) (h : IsLanglandsType β Δ) {τ : Rp (GLv (Fin m) x.v)} (g : τ.Good) (w : Generic τ ψ)
    {P Pd : Cl x → ℂ[X]} {ε : Cl x → ℂ → ℂ} (d : ∀ i, IsClassRankinSelbergData ψ (cl τ) (cl (Δ i)) (P (cl (Δ i))) (Pd (cl (Δ i))) (ε (cl (Δ i)))) :
    HasPairLAndEpsilonFactors (parabolicProduct β Δ) τ ψ (∏ i, P (cl (Δ i))) (∏ i, Pd (cl (Δ i))) fun s => ∏ i, ε (cl (Δ i)) s := by
  have gb := gb_of_langlandsType G h
  have wt := gb.wt G
  have wτ := LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good G.1 G.2 g w
  obtain ⟨Q, Qd, η, L⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE hn hm wt wτ
  have c0 : 0 < dm (cl τ) := by rw [dm_class_eq_card g]; simpa using hm
  obtain ⟨M, s⟩ := exists_isUnlinkedSegmentProduct G c0 ((generic_class_iff_generic g).2 w)
  obtain ⟨m', β', Δ', g', e, h', eM⟩ := exists_langlands_type_induction s
  obtain rfl : m' = m := by simpa [dm_class_eq_card g, dm_class_eq_card g'] using congrArg dm e
  have iso := LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ g' g e
  have w1 : ∀ χ, Wh τ χ = Wh (parabolicProduct β' Δ') χ := fun χ => (Ld.whittakerModel_subset_of_iso₂ iso).antisymm (Ld.whittakerModel_subset_of_iso₂ (Lc.RIso.symm iso))
  have w2 : ∀ χ, Wh (th τ) χ = Wh (th (parabolicProduct β' Δ')) χ := fun χ => by
    rw [← inv_inv χ, Ld.whittakerModel_transposeInverse, Ld.whittakerModel_transposeInverse, w1]
  obtain ⟨l1, l2⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.lPolynomial_of_lEpsilonFactors G.1 G.2 Red.smooth_induced_rep g.1 L
  obtain ⟨t, a, T⟩ := exists_antitone_tempered_exponents G h
  obtain ⟨t', a', T'⟩ := exists_antitone_tempered_exponents G h'
  have gb' := gb_of_langlandsType G h'
  have e1 := st_lp G hn hm gb gb' a a' T T' ((LocalHarmonicAnalysis.WhittakerTypeLFactors.LL_congr_of_Wh_eq (fun _ => rfl) w1).1 l1)
  have e2 := lFactor_dual_indR_eq_prod G hn hm gb gb' a a' T T' ((LocalHarmonicAnalysis.WhittakerTypeLFactors.LL_congr_of_Wh_eq (fun _ => rfl) w2).1 l2)
  have k : ∀ i, P (cl (Δ i)) = ∏ j, InverseLocalLPolynomial ψ (cl (Δ i)) (cl (Δ' j)) ∧
      Pd (cl (Δ i)) = ∏ j, InverseLocalLPolynomial ψ (mirrorClass (cl (Δ i))) (mirrorClass (cl (Δ' j))) := fun i => by
    obtain ⟨p, c, ep⟩ := exists_segment_of_langlandsType h i
    obtain ⟨k1, k2⟩ := lp_seg G c ep c0 s
    rw [eM, Multiset.map_map] at k1 k2
    exact ⟨(lp_eq G ((d i).symm G)).symm.trans k1, (lp_dual G ((d i).symm G)).symm.trans k2⟩
  obtain rfl : Q = ∏ i, P (cl (Δ i)) := e1.trans (Finset.prod_congr rfl fun i _ => (k i).1.symm)
  obtain rfl : Qd = ∏ i, Pd (cl (Δ i)) := e2.trans (Finset.prod_congr rfl fun i _ => (k i).2.symm)
  have li : ∀ i, HasPairLAndEpsilonFactors (reindexToFin (Δ i)) τ ψ (P (cl (Δ i))) (Pd (cl (Δ i))) (ε (cl (Δ i))) := fun i =>
    IsClassRankinSelbergData.any (AutomorphicRepresentationsGL.Lc.good_reidx _ (gb i).1) g (by rw [reindexToFin, cl_rx']; exact (d i).symm G)
  have gm := (LocalHarmonicAnalysis.j31 x n m' β Δ τ ψ _ _ η _ _ _ hn hm G gb g w).1 L li
  have mo := LocalHarmonicAnalysis.WhittakerTypeLFactors.mono_prod (v := x.v) Finset.univ fun i => (d i).mono G
  have o := LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L
  obtain rfl : η = fun s => ∏ i, ε (cl (Δ i)) s := funext fun s => by
    refine LocalHarmonicAnalysis.WhittakerTypeLFactors.laurent_mul_left_cancel_of_eventually_ne (LocalHarmonicAnalysis.WhittakerTypeLFactors.epsilon_laurent_of_lEpsilonFactors wt wτ L) (LocalHarmonicAnalysis.WhittakerTypeLFactors.laurent_and_inv_of_monomial mo).1
      (c := fun s => (∏ i, P (cl (Δ i))).eval (LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs x.v s) * (∏ i, Pd (cl (Δ i))).eval (LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs x.v (1 - s)))
      (((LocalHarmonicAnalysis.MirabolicRankinSelberg.poly_ev (fun z => by simpa [z] using o.1)).and (LocalHarmonicAnalysis.WhittakerTypeLFactors.ev_refl o.2)).mono fun s e => mul_ne_zero e.1 e.2) (fun s => ?_) s
    have := gm s
    simp only [evq, eval_prod, Finset.prod_mul_distrib, LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs] at this ⊢
    linear_combination this
  exact L
end FontaineMazurTheory.D
