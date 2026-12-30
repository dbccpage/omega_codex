import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.GaloisActionOnCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.AdditiveMaps.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Module AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M M' : IntermediateField (Qb p) X.Ω} {A D : CurveWithCusps X}
theorem mem_of_fixed_by_fx [Algebra.IsAlgebraic M X.Ω] {z : X.Ω} (h : ∀ s ∈ X.PointwiseFixingSubgroup M, s z = z) : z ∈ M := by
  have := isGalois_of_isAlgebraic_ambient (L := M)
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := M) z).2 fun f => h _ (algEquivMulEquivFixing X M f).2)
  exact y.2
theorem isAlgebraic_of_fixingSubgroup_le (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (h : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup {t}) : Algebra.IsAlgebraic M X.Ω := by
  by_contra n
  have k : ∀ z ∈ M, z ∈ X.ConstantField₃ := fun z m => (isAlgebraic_iff_mem_Cs (K := Qb p)).1 (by_contra fun q => n (isAlgebraic_of_mem_of_transcendental m q))
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 1).1
  obtain ⟨W, w⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 (-1)).1
  have v2 : X.ev V t = 1 := v.2.2
  have w2 : X.ev W t = -1 := w.2.2
  obtain ⟨s, m, rfl⟩ := (((ev_holds₂ p X hp).2 (t ^ 2) (ht.pow two_pos)).2.1 1).2 V ⟨v.1, pow_mem v.2.1 _, by simp [place_ev_pow v.1 v.2.1, v2]⟩ W ⟨w.1, pow_mem w.2.1 _, by simp [place_ev_pow w.1 w.2.1, w2]⟩
  have e : s t = t := mem_Fx_iff_forall_apply_eq.1 (h (mem_Fx_iff_forall_apply_eq.2 fun z c => mem_Fx_iff_forall_apply_eq.1 m z (.inr (k z c)))) t rfl
  have := ev_smul_apply_of_fixes_c v.1 (mem_Fx_insert_Cs_iff.1 m).2 v.2.1
  rw [e, w2, v2] at this
  norm_num at this
theorem cv_empty_of_j_eq_fx [Algebra.IsAlgebraic M X.Ω] (j : D.J = X.PointwiseFixingSubgroup M) : Cv M ∅ := by
  obtain ⟨S, f, e, u, u1, u2⟩ := D.lv
  lift S to Finset X.Ω using f
  obtain ⟨a, b, c, d, -⟩ := HyperbolicCurves.isCurve_adjoin_of_transcendental X.dim S (Set.empty_subset _) u1 u2
  obtain rfl : IntermediateField.adjoin (Qb p) (S : Set X.Ω) = M := le_antisymm (IntermediateField.adjoin_le_iff.2 fun z m => mem_of_fixed_by_fx fun s u => mem_Fx_iff_forall_apply_eq.1 (e.le (j.ge u)) z (.inl m)) fun z m => mem_of_fixed_by_fx fun s u =>
    mem_Fx_iff_forall_apply_eq.1 (j.le (e.ge (Fx_le_Fx_of_subset (Set.union_subset (IntermediateField.subset_adjoin _ _) (t := X.ConstantField₃) fun _ ⟨z, a⟩ => a ▸ IntermediateField.algebraMap_mem _ z) u))) z m
  exact ⟨a, b, c, d, Set.finite_empty⟩
open Classical in
theorem curve_rank_formula [Algebra.IsAlgebraic M X.Ω] {g r c} (gn : IsFunctionFieldOfGenus (Qb p) M g) {S} (hS : IsCuspSet M D S) (j : D.J = X.PointwiseFixingSubgroup M) (ev : A.RankCuspCondition r c) (l : A.IsCoveringWithSameCusps D) :
    r * D.J.relIndex A.J + c + (if A.C = ∅ then 0 else 1) = 2 * g + S.card := by
  have q := ev 2 Nat.prime_two 1 D l
  rw [one_mul] at q
  split_ifs with e
  · have s : S = ∅ := Finset.eq_empty_of_forall_notMem fun b m => by
      obtain ⟨W, w⟩ := ev_up gn b
      simpa [l.2, e] using (hS b W w).1 m
    simpa [s] using q.symm.trans ((level_genus_bound_and_ncard_zmod_classes j hS gn).2 (by simp [s]) _ (by simp))
  · obtain ⟨V, m⟩ := Set.nonempty_iff_ne_empty.2 e
    obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 (A.st V m).1
    have ne : S.Nonempty := ⟨b, (hS b V e).2 (l.2 ▸ m)⟩
    have := ne.card_pos
    obtain ⟨c, c2, c3⟩ := exists_ncard_zmod_hom_level_eq_pow j hS (fun _ => Op_iff_of_Le) gn (r := 2 * g + S.card - 1) ne (by omega) (curveWithCusps_le_refl _)
    rw [Subgroup.relIndex_self] at c2
    have := Nat.pow_right_injective le_rfl (q.symm.trans ((c3 _ (by simp)).trans (congrArg (· ^ c) (pow_one 2))))
    omega
theorem gaussValuation_lev (hp : p ≠ 2) {N : ℕ} {χ : X.Au → ZMod N} (hχ : A.IsHomExtendedByZero (pure 0) χ) {o} (om : o ∈ A.J) (o1 : χ o = 1) (d : ℕ) (hd : d ∣ N) :
    ∃ B, A.IsCoveringWithSameCusps B ∧ B.J.relIndex A.J = d ∧ ∀ s, s ∈ B.J ↔ s ∈ A.J ∧ ZMod.castHom hd (ZMod d) (χ s) = 0 := by
  have hc := s5_cm (ZMod.castHom hd (ZMod d)).toAddMonoidHom hχ
  obtain ⟨-, -, c1, c2⟩ := additiveMap_pure_zero_iff.1 hc
  obtain ⟨B, lB, eB⟩ := exists_level_group_eq_of_op (A := A) (H := (monoidHomOfAdditiveMap hc.1).ker.map A.J.subtype) hp ⟨Subgroup.map_subtype_le _, s5_gm (s5_gi (curveGroup_mem_near_one A) c1) fun s k => ⟨⟨s, k.1⟩, k.2, rfl⟩, fun V v n s m e => ⟨⟨s, m⟩, c2 V v n s m e, rfl⟩⟩
  refine ⟨B, lB, ?_, fun s => ?_⟩
  · have su : Function.Surjective (monoidHomOfAdditiveMap hc.1) := fun z => by
      obtain ⟨c, e⟩ := ZMod.intCast_surjective z.toAdd
      exact ⟨⟨o, om⟩ ^ c, (additiveMap_zpow hc om c).trans (.trans (by simp [o1, ZMod.cast_one hd]) e)⟩
    rw [eB, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective A.J.subtype_injective, Subgroup.index_ker, MonoidHom.range_eq_top.2 su, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rw [eB]
    refine ⟨?_, fun a => ⟨⟨s, a.1⟩, a.2, rfl⟩⟩
    rintro ⟨t, a, rfl⟩
    exact ⟨t.2, a⟩
theorem finrank_padic_cohomology_eq_two_mul_genus (c : Cv M ∅) : FiniteDimensional ℚ_[p] (GermSpanOfClasses p M) ∧ ∃ g, IsFunctionFieldOfGenus (Qb p) M g ∧ finrank ℚ_[p] (GermSpanOfClasses p M) = 2 * g := by
  obtain ⟨g, x, gn, b, -⟩ := completeCurveMapsFreeValues_holds p (Qb p) X.Ω M ⟨.id _⟩ c
  obtain ⟨-, ⟨e, -⟩, -⟩ := ge_holds p X.Ω M c
  let f := (LinearEquiv.ofBijective ((LinearMap.funLeft ℚ_[p] ℚ_[p] x).comp (PadicH1OfSubfield p M).subtype) b).symm.trans e
  exact ⟨f.finiteDimensional, g, gn, by rw [← f.finrank_eq]; simp [two_mul]⟩
theorem finrank_map_sub_one_add_finrank_le (c : Cv M ∅) (c' : Cv M' ∅) (le : M' ≤ M) (a : ConstantPreservingAutomorphisms (Qb p) X.Ω) (f : ∀ z ∈ M', a.1.1 z = z) :
    finrank ℚ_[p] ((GermSpanOfClasses p M).map (ac p a - 1)) + finrank ℚ_[p] (GermSpanOfClasses p M') ≤ finrank ℚ_[p] (GermSpanOfClasses p M) := by
  obtain ⟨⟨o, -⟩, -, G⟩ := ge_holds p X.Ω M' c'
  have := (finrank_padic_cohomology_eq_two_mul_genus c).1
  have l : GermSpanOfClasses p M' ≤ GermSpanOfClasses p M := Submodule.span_mono fun x ⟨l, h⟩ => by
    obtain ⟨⟨l', u⟩, w, -⟩ := G M 1 c le l x h
    exact ⟨l', by simpa [o] using (w l').1 u⟩
  have k : GermSpanOfClasses p M' ≤ LinearMap.ker (ac p a - 1) := Submodule.span_le.2 fun x ⟨l, h⟩ => by
    simpa [sub_eq_zero] using (G M' a c' (fun z m => (f z m).symm ▸ m) l x h).2.2 f
  rw [← ((ac p a - 1).domRestrict (GermSpanOfClasses p M)).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, ← (Submodule.comapSubtypeEquivOfLe l).finrank_eq]
  refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
  exact fun x m => k m
theorem euS_card_le_of_le [Algebra.IsAlgebraic M X.Ω] [Algebra.IsAlgebraic M' X.Ω] {g} (gn : IsFunctionFieldOfGenus (Qb p) M' g) (le : M' ≤ M) (c : D.C = A.C) {S S'} (h : IsCuspSet M D S) (h' : IsCuspSet M' A S') : S'.card ≤ S.card := by
  choose W hW using fun b : Place (Qb p) M' => ev_up gn b
  choose φ hφ using fun b => (pl_iff_exists_place_comap_eq₂ (L := M) (W b)).1 ((pl_iff_exists_place_comap_eq₂ (L := M') _).2 ⟨b, hW b⟩)
  refine Finset.card_le_card_of_injOn φ (fun b m => (h _ _ (hφ b)).2 (c ▸ (h' b _ (hW b)).1 m)) fun b _ b' _ e => Subtype.ext ?_
  have q := (hφ b).trans ((congrArg (·.1) e).trans (hφ b').symm)
  rw [← hW, ← hW]
  exact ValuationSubring.ext _ _ fun z => SetLike.ext_iff.1 q ⟨z, le z.2⟩
theorem finrank_new_part_le (hp : p ≠ 2) {m r c : ℕ} {χ : X.Au → ZMod (p ^ m * p)} (ev : A.RankCuspCondition r c) (hχ : A.IsHomExtendedByZero (pure 0) χ) {o} (om : o ∈ A.J) (o1 : χ o = 1) [Algebra.IsAlgebraic M X.Ω]
    (k : ∀ u, u ∈ X.PointwiseFixingSubgroup M ↔ u ∈ A.J ∧ χ u = 0) (a : ConstantPreservingAutomorphisms (Qb p) X.Ω) (f : ∀ z, a.1.1 z = (o ^ p ^ m) z) :
    (∃ U, A.IsCoveringWithSameCusps U ∧ U.J = X.PointwiseFixingSubgroup M) ∧ finrank ℚ_[p] ((GermSpanOfClasses p M).map (ac p a - 1)) ≤ r * (p ^ m * (p - 1)) := by
  obtain ⟨U, l, i, e⟩ := gaussValuation_lev hp hχ om o1 _ dvd_rfl
  obtain ⟨U', l', i', e'⟩ := gaussValuation_lev hp hχ om o1 _ (dvd_mul_right (p ^ m) p)
  have j : U.J = X.PointwiseFixingSubgroup M := Subgroup.ext fun s => by simp [e, k]
  obtain ⟨M', _, gn, j'⟩ := exists_intermediateField_genus_group_eq_fixing U'
  have := isAlgebraic_of_gn gn
  have le : M' ≤ M := fun z n => mem_of_fixed_by_fx fun s u => mem_Fx_iff_forall_apply_eq.1 (j'.le ((e' s).2 ⟨((k s).1 u).1, by simp [((k s).1 u).2]⟩)) z n
  obtain ⟨-, g, gn, d⟩ := finrank_padic_cohomology_eq_two_mul_genus (cv_empty_of_j_eq_fx j)
  obtain ⟨-, g', gn', d'⟩ := finrank_padic_cohomology_eq_two_mul_genus (cv_empty_of_j_eq_fx j')
  obtain ⟨S, hS⟩ := exists_isCuspSet j
  obtain ⟨S', hS'⟩ := exists_isCuspSet j'
  have n := curve_rank_formula gn hS j ev l
  have n' := curve_rank_formula gn' hS' j' ev l'
  have q := finrank_map_sub_one_add_finrank_le (cv_empty_of_j_eq_fx j) (cv_empty_of_j_eq_fx j') le a fun z u => (f z).trans (mem_Fx_iff_forall_apply_eq.1 (j'.le ((e' _).2 ⟨pow_mem om _, by
    rw [additiveMap_pow hχ om, o1, nsmul_one, map_natCast, ZMod.natCast_self]⟩)) z u)
  have w := euS_card_le_of_le gn' le (l.2.trans l'.2.symm) hS hS'
  refine ⟨⟨U, l, j⟩, ?_⟩
  rw [i] at n
  rw [i'] at n'
  rw [Nat.mul_sub_one, Nat.mul_sub]
  omega
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
