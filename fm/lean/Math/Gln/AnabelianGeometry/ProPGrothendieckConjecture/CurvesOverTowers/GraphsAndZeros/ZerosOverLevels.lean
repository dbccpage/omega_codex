import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.InverseGraph

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A D E : CurveWithCusps X} {A' D' E' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} (p2 : p ≠ 2)
theorem liesOverPoint_refl (A : CurveWithCusps X) (d : SheetWithZero 2 X) : LiesOverPoint₃ A d d := ⟨1, one_mem _, 0, by simp, by simp, by simp⟩
theorem matchAlongGraph_indicator (l : IsPulledBackLevel A A' R D D') {x : X.Au → ℤ_[p]} {x'} (le : E.IsCoveringWithSameCusps D) (q : MatchAlongGraph E R x x') : MatchAlongGraph D R (Set.indicator D.J x) (Set.indicator D'.J x') := fun g u j => by
  rw [Set.indicator_of_mem j, Set.indicator_of_mem ((l.2.2 g u (l.1.1.1 j)).1 j), q g u (le.1.1 j)]
include p2
theorem st_tr (l : IsPulledBackLevel A A' R D D') (k : IsPulledBackLevel D D' R E E') : IsPulledBackLevel A A' R E E' := ⟨hz_le p2 l.1 k.1, hz_le p2 l.2.1 k.2.1, fun g u j => ⟨fun a => (k.2.2 g u (k.1.1.1 a)).1 a, fun a => (k.2.2 g u ((l.2.2 g u j).2 (k.2.1.1.1 a))).2 a⟩⟩
theorem formVanishesToOrder_sum_succ_iff {d : SheetWithZero 2 X} (h : IsPointOnSheet A d) {k : ℕ} {b : Fin k → X.Au → ℤ_[p]} {φ : Fin k → ℕ → ℂ_[p]} (l : ∀ i, IsFormSeriesOnSheet A (b i) d (φ i)) (a : Fin k → ℤ_[p]) {ν} (v : ∀ i, FormVanishesToOrder A (b i) d ν) : FormVanishesToOrder A (∑ i, a i • b i) d (ν + 1) ↔ ∑ i, zC p (a i) * dv (φ i) d.z ν = 0 := by
  have L := Lz_add_sum_smul p2 (d := d) (localExpansion_zero_of_sheet h.2.2.2.2.2.1.1) l a
  rw [zero_add, zero_add] at L
  have e j : dv (∑ i, zC p (a i) • φ i) d.z j = ∑ i, zC p (a i) * dv (φ i) d.z j := by simpa [coe_padicInt_smul_eq_mul] using congrArg (PowerSeries.coeff j) (coeffBound_sum_and_derivCoeff_sum (fun i => (l i).1) h.2.2.2.2.2.2.1 ((norm_pos_iff.2 h.2.2.2.2.2.2.2).trans_le h.2.2.2.2.2.2.1) a).2
  rw [Vo_iff_forall_dv_eq_zero p2 L, ← e]
  exact ⟨fun q => q ν ν.lt_succ_self, fun q j m => (Nat.lt_succ_iff_lt_or_eq.1 m).elim (fun m => by simp [e, fun i => v i _ (l i) j m]) fun m => m ▸ q⟩
variable (sh : GraphClassPullbackUnique) (w : A.Hh A' n R)
include sh w
theorem existsUnique_class_matchAlongGraph_level (l : IsPulledBackLevel A A' R D D') {b'} (h : D'.IsPadicClass p b') : ∃! b, D.IsPadicClass p b ∧ MatchAlongGraph D R b b' := by
  obtain ⟨S, u, le, r, -⟩ := exists_subgraph_at_level p2 sh w l
  exact (existsUnique_congr fun b => and_congr_right' ⟨fun q g m j => q g (r g m j) j, fun q g m => q g (le m)⟩).1 ((sh p X p2 D X' D' _ S u).1 _ _ b' h (t3_k h))
theorem exists_matched_zeros_liesOverPoint (lm : SimpleZerosLiftsValues) (L : IsPulledBackLevel A A' R D D') (l : IsPulledBackLevel D D' R E E') {e e' k k' μ} {d : Fin k → _} {d' : Fin k' → _} (he : D.IsPadicClass p e) (mt : MatchAlongGraph D R e e') (gd : k' ≠ 0 ∧ HasZerosOfExactOrders D e d μ ∧ IsZeroFamilyOffCusps D' e' d' ∧ (∃ c, D.RankCuspCondition (∑ i, μ i) c) ∧ ∀ i, μ i + 1 < p ∧
      (μ i ≠ 1 → ∀ A₁ A₁' b b' d₁, IsPulledBackLevel D D' R A₁ A₁' → A₁'.IsPadicClass p b' → MatchAlongGraph A₁ R b b' → IsPointOnSheet A₁ d₁ → LiesOverPoint₃ D (d i) d₁ → FormVanishesToOrder A₁ b d₁ (μ i))) : ∃ (j : ℕ) (e₁ : _) (e₁' : _) (k₁ k₁' : ℕ) (d₁ : Fin k₁ → _) (f : Fin k₁ → _) (d₁' : Fin k₁' → _),
    Set.indicator E.J e = p ^ j • e₁ ∧ Set.indicator E'.J e' = p ^ j • e₁' ∧ Gd' E E' e₁ R e₁' d₁ (μ ∘ f) d₁' ∧ (∀ i, LiesOverPoint₃ D (d (f i)) (d₁ i)) ∧ ∀ i, ∃ i', LiesOverPoint₃ D' (d' i') (d₁' i) := by
  obtain ⟨k0, z, z', ⟨c, ev⟩, fx⟩ := gd
  have M := st_tr p2 L l
  obtain ⟨u, v⟩ := localExpansionLemma_holds p X' p2 D' e' k' d' E' z' l.2.1
  obtain ⟨j, f', h', o', q'⟩ := u k0
  obtain ⟨y', y1, y2⟩ := v j f' h' q'
  obtain ⟨f, h, m⟩ := (existsUnique_class_matchAlongGraph_level p2 sh w M h').exists
  have q : Set.indicator E.J e = p ^ j • f := (existsUnique_class_matchAlongGraph_level p2 sh w M (hom_indicator_of_le (Lz_and_norm_le_and_Sz_of_Zo p2 (z' ⟨0, k0.bot_lt⟩).1).1.2.2.1 l.2.1)).unique ⟨hom_indicator_of_le he l.1, matchAlongGraph_indicator M l.1 mt⟩
    ⟨by simpa only [Fin.sum_univ_one, Nat.cast_smul_eq_nsmul] using integralClass_sum_smul (k := 1) (fun _ => h) fun _ => (p ^ j : ℕ), fun g u a => by rw [q']; exact congrArg (p ^ j • ·) (m g u a)⟩
  obtain ⟨k₁, y, a, z₁, ly, s⟩ := ((lm p X p2 D).2 E l.1).1 e k d μ j f z h q
  refine ⟨j, f, f', k₁, _, y, a, y', q, q', ⟨h, m, fun x => ?_, mul_ne_zero k0 ((levelsRanksParameters_holds p X' p2 D').2.1 E' l.2.1).2.2.2.1, z₁, y1, ⟨c, (congrArg (E.RankCuspCondition · c) s).mpr ((ev_holds p X p2 D).2 _ c E ev l.1)⟩,
    fun i => ⟨(fx _).1, fun o A₁ A₁' b b' d₁ v hb mb pn y => (fx _).2 o A₁ A₁' b b' d₁ (st_tr p2 l v) hb mb pn (liesOverPoint_trans l.1 (ly i) y)⟩⟩, ly, y2⟩
  obtain ⟨s', rfl⟩ := o' x
  by_cases a : s' ∈ E'.J
  · obtain ⟨s, b, r⟩ := w.su.2 s' (M.2.1.1.1 a)
    exact ⟨s, m _ r ((M.2.2 _ r b).2 a)⟩
  · exact ⟨1, (map_one_eq_zero_of_hom h).trans (h'.2.1 _ a).symm⟩
omit p2 sh w
theorem matchedZerosOnLevels_holds_of (sh : GraphClassPullbackUnique) (lm : SimpleZerosLiftsValues) : MatchedZerosOnLevels := fun _ _ _ p2 A _ A' _ _ w _ _ _ _ _ _ _ gd _ _ l => exists_matched_zeros_liesOverPoint p2 sh w lm ⟨curveWithCusps_le_self A, curveWithCusps_le_self A', fun _ u j => iff_of_true j (snd_mem_geometric_of_fst_mem w u j)⟩ l gd.1 gd.2.1 gd.2.2.2
theorem zeroCountOfForm_of_lower_upper (zl : ZeroCountLowerBound) (zu : ZeroCountUpperBound) : ZeroCountOfForm := fun p _ X p2 A e r c a b f g h => ⟨(zl p X p2 A e r c a b f g h).imp fun k => Exists.imp fun d => Exists.imp fun μ o => ⟨o.1, (zu p X p2 A e r c a b f g h k d μ o.1).antisymm o.2⟩, zu p X p2 A e r c a b f g h⟩
theorem st_of (sh : GraphClassPullbackUnique) (lm : SimpleZerosLiftsValues) (nz : MatchedClassWithFormExists) (zc : ZeroCountOfForm) (zb : VanishingOrderOnFibre) (sp : ZeroSplits) : ST := by
  classical
  intro p hp X p2 A X' A' n R w r c ev lt
  obtain ⟨B, B', e, e', lv, he, he', mt, ne⟩ := nz p X p2 A X' A' n R w
  have eB := (ev_holds p X p2 A).2 r c B ev lv.1
  obtain ⟨k, d, μ, z, s⟩ := (zc p X p2 B e _ c (((levelsRanksParameters_holds p X p2 A).2.1 B lv.1).2.1 w.hy.1) (lv.1.2.trans w.hy.2.2) eB he ne).1
  have ex i : ∃ ν, ∃ x : CurveWithCusps X × CurveWithCusps X' × (X.Au → ℤ_[p]) × (X'.Au → ℤ_[p]) × SheetWithZero 2 X, (IsPulledBackLevel A A' R x.1 x.2.1 ∧ B'.IsCoveringWithSameCusps x.2.1 ∧ x.1.IsPadicClass p x.2.2.1 ∧ x.2.1.IsPadicClass p x.2.2.2.1 ∧ MatchAlongGraph x.1 R x.2.2.1 x.2.2.2.1 ∧ IsPointOnSheet x.1 x.2.2.2.2 ∧ LiesOverPoint₃ B (d i) x.2.2.2.2) ∧
      ¬ FormVanishesToOrder x.1 x.2.2.1 x.2.2.2.2 (ν + 1) := ⟨_, (B, B', e, e', d i), ⟨lv, curveWithCusps_le_self _, he, he', mt, (z i).1.1, liesOverPoint_refl _ _⟩, (z i).1.2.2.2.2⟩
  have mn {i C C' b b' y} (l : IsPulledBackLevel A A' R C C') (l' : B'.IsCoveringWithSameCusps C') (h : C'.IsPadicClass p b') (m : MatchAlongGraph C R b b') (q : IsPointOnSheet C y) (u : LiesOverPoint₃ B (d i) y) : FormVanishesToOrder C b y (Nat.find (ex i)) := fun φ L j a =>
    not_not.1 (fun v => Nat.find_min (ex i) a ⟨(C, C', b, b', y), ⟨l, l', L.2.2.1, h, m, q, u⟩, v⟩) φ L j j.lt_succ_self
  have le i : Nat.find (ex i) ≤ μ i := Nat.find_min' _ ⟨(B, B', e, e', d i), ⟨lv, curveWithCusps_le_self _, he, he', mt, (z i).1.1, liesOverPoint_refl _ _⟩, (z i).1.2.2.2.2⟩
  choose x x1 x2 using fun i => Nat.find_spec (ex i)
  generalize hν : (fun i => Nat.find (ex i)) = ν
  simp only [show ∀ i, Nat.find (ex i) = ν i from congrFun hν] at mn le x2
  obtain ⟨F, f1, f2⟩ : ∃ E, B'.IsCoveringWithSameCusps E ∧ ∀ D, E.IsCoveringWithSameCusps D → D.C = ∅ ∨ D.C4 := B'.C.eq_empty_or_nonempty.elim (fun o => ⟨B', curveWithCusps_le_self _, fun D l => .inl (l.2.trans o)⟩)
    fun o => ((levelsRanksParameters_holds p X' p2 B').2.2.2.2 (((levelsRanksParameters_holds p X' p2 A').2.1 B' lv.2.1).2.1 w.hy.2.1) o).imp fun E a => ⟨a.1, fun D l => .inr (((levelsRanksParameters_holds p X' p2 E).2.1 D l).2.2.1 a.2)⟩
  obtain ⟨G, g1, g2⟩ := exists_curveWithCusps_upperBound_of_finite p2 (fun q => Option.elim q F fun i => (x i).2.1) (Option.rec f1 fun i => (x1 i).2.1)
  obtain ⟨t, ht, jt⟩ := exists_transcendental_group_le_fixing_insert A'
  obtain ⟨D, D', S, ⟨L, wD, -, -, -, -, nD, nD'⟩, l'⟩ := exists_inverseGraphLevel_Le p2 sh w ht (fun s j => (mem_Fx_insert_Cs_iff.1 (jt j)).1) (hz_le p2 lv.2.1 g1)
  have b' := hz_le p2 g1 l'
  have b := level_le_of_target_le p2 w lv L b'
  obtain ⟨m, y, a, zy, ly, sy⟩ := ((lm p X p2 B).2 D b).1 e k d μ 0 _ z (hom_indicator_of_le he b) (by simp)
  have cv {β β'} (h : D'.IsPadicClass p β') (q : MatchAlongGraph D R β β') {δ} (j : δ ∈ A.J) : ∃ γ, D'.IsPadicClass p γ ∧ MatchAlongGraph D R (cj ℤ_[p] δ β) γ := (w.su.1 δ j).elim fun δ' u => ⟨_, hom_conjAction_normalizer h (nD' _ (snd_mem_geometric_of_fst_mem w u j)), Mt_cj₂ u (nD δ j) q⟩
  have pt i : ∃ β β', D.IsPadicClass p β ∧ D'.IsPadicClass p β' ∧ MatchAlongGraph D R β β' ∧ ¬ FormVanishesToOrder D β (y i) (ν (a i) + 1) := by
    obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := x1 (a i)
    have v := x2 (a i)
    have l2 := hz_le p2 (g2 (some (a i))) l'
    have l1 := level_le_of_target_le p2 w u1 L l2
    have l0 := level_le_of_target_le p2 w lv u1 u2
    obtain ⟨φ, Lφ⟩ := exists_isFormSeriesOnSheet_of_isPointOnSheet u6 (hom_indicator_of_le he l0)
    have I := ((((lm p X p2 B).2 _ l0).2 _ _ (z (a i)).1.1 u6 u7).1 e · he)
    obtain ⟨m', y', a', z', ly', s'⟩ := ((lm p X p2 _).2 D l1).1 _ 1 (fun _ => sheetWithSeriesAndZero (x (a i)).2.2.2.2 φ (x (a i)).2.2.2.2.z) (fun _ => μ (a i)) 0 _
      (fun _ => ⟨⟨u6, Lφ, (z _).1.2.2.1, (I _).1 (z _).1.2.2.2.1, fun q => (z _).1.2.2.2.2 ((I _).2 q)⟩, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩) (hom_indicator_of_le (hom_indicator_of_le he l0) l1) (by simp)
    obtain ⟨j, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s'.trans_ne (mul_ne_zero (by simpa using (z _).1.2.2.1) ((levelsRanksParameters_holds p X p2 _).2.1 D l1).2.2.2.1))
    obtain ⟨δ, dj, q⟩ := (((lm p X p2 B).2 D b).2 _ _ (z (a i)).1.1 (zy i).1.1 (ly i)).2 (y' j) (fun s u => nD s (lv.1.1.1 u)) (z' j).1.1 (liesOverPoint_trans l0 u7 (ly' j))
    obtain ⟨γ, c1, c2⟩ := cv (hom_indicator_of_le u4 l2) (matchAlongGraph_indicator L l1 u5) (inv_mem (lv.1.1.1 dj))
    refine ⟨_, γ, hom_conjAction_normalizer (hom_indicator_of_le u3 l1) (nD _ (inv_mem (lv.1.1.1 dj))), c1, c2, fun o => v (((((lm p X p2 _).2 D l1).2 _ _ u6 (z' j).1.1 (ly' j)).1 _ _ u3).2 ?_)⟩
    simpa only [← cj_mul₂, mul_inv_cancel, cj_one₂] using q _ _ o
  obtain ⟨κ, E', -, sq⟩ := (smallTowerSecondLemma_holds p X' p2 D').1
  have hE' i := (sq _).2 (Submodule.subset_span ⟨i, rfl⟩)
  choose E hE mE using fun i => (existsUnique_class_matchAlongGraph_level p2 sh w L (hE' i)).exists
  have ms (a : Fin κ → ℤ_[p]) : MatchAlongGraph D R (∑ i, a i • E i) (∑ i, a i • E' i) := fun g u j => by simp [mE _ g u j]
  have co {β β'} (h : D.IsPadicClass p β) (h' : D'.IsPadicClass p β') (q : MatchAlongGraph D R β β') : ∃ a : Fin κ → ℤ_[p], ∑ i, a i • E i = β := ((Submodule.mem_span_range_iff_exists_fun _).1 ((sq _).1 h')).imp fun a (o : ∑ i, a i • E' i = β') => (existsUnique_class_matchAlongGraph_level p2 sh w L h').unique ⟨integralClass_sum_smul hE a, o ▸ ms a⟩ ⟨h, q⟩
  choose Φ hΦ using fun i s => exists_isFormSeriesOnSheet_of_isPointOnSheet (zy i).1.1 (hE s)
  have ls i a := formVanishesToOrder_sum_succ_iff p2 (zy i).1.1 (hΦ i) a fun s => mn L b' (hE' s) (mE s) (zy i).1.1 (ly i)
  obtain ⟨r', c', r0, ev'⟩ := (ev_holds p X' p2 D').1 wD.hy.2.1
  obtain ⟨P, P0, hP⟩ := goodClassesGenericAtPoint_holds p X' p2 D' r' c' κ E' wD.hy.2.1 (f2 D' (hz_le p2 (g2 none) l')) ev' sq
  obtain ⟨a₀, e0⟩ := co (hom_indicator_of_le he b) (hom_indicator_of_le he' b') (matchAlongGraph_indicator L b mt)
  have inj : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  let Q i : MvPolynomial (Fin κ) ℂ_[p] := ∑ s, (.X s - .C (zC p (a₀ s))) * .C (dv (Φ i s) (y i).z (ν (a i)))
  have eQ i (v : Fin κ → ℤ_[p]) : MvPolynomial.eval (zC p ∘ (a₀ + v)) (Q i) = ∑ s, zC p (v s) * dv (Φ i s) (y i).z (ν (a i)) := by simp [Q]
  obtain ⟨v, o⟩ : ∃ v : Fin κ → ℤ_[p], MvPolynomial.eval (zC p ∘ (a₀ + v)) (P * ∏ i, Q i) ≠ 0 := by_contra fun o => mul_ne_zero P0 (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) (q : Q i = 0) => by
      obtain ⟨β, β', h, h', u, ne⟩ := pt i
      obtain ⟨v, rfl⟩ := co h h' u
      exact ne ((ls i v).2 (by rw [← eQ, q, map_zero]))) (MvPolynomial.funext_set (fun _ => Set.range (zC p)) (fun _ => Set.infinite_range_of_injective inj) fun u q => by
      choose v e using fun l => q l trivial
      exact (funext e : zC p ∘ v = u) ▸ (add_sub_cancel a₀ v ▸ not_not.1 (not_exists.1 o (v - a₀)) :).trans (map_zero _).symm)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at o
  let T : Polynomial ℂ_[p] := MvPolynomial.aeval (fun s => .C (zC p (a₀ s)) + .C (zC p (v s)) * .X) P
  have eT (l : ℤ_[p]) : T.eval (zC p l) = MvPolynomial.eval (zC p ∘ (a₀ + l • v)) P := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]; congr 2; ext s; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]; ring
  obtain ⟨l, l1, l2⟩ := ((eventually_all.2 fun i => sp p X p2 D _ _ (y i) _ (ν (a i)) (zero_family_single zy i) (integralClass_sum_smul hE v) (le _) (mn L b' (integralClass_sum_smul hE' v) (ms v) (zy i).1.1 (ly i)) fun q => o.2 i (Finset.mem_univ _) ((eQ i v).trans ((ls i v).1 q))).and
    (Eventually.filter_mono (nhdsNE_le_cofinite 0) ((Polynomial.finite_setOfPred_isRoot (p := T) fun q => o.1 (by rw [← one_smul ℤ_[p] v, ← eT, q, Polynomial.eval_zero])).preimage inj.injOn).eventually_cofinite_notMem)).exists
  obtain ⟨y', zy'⟩ := hP _ ((eT l).symm.trans_ne l2)
  choose K Y M z1 z2 z3 using l1
  rw [show _ + l • _ = ∑ s, (a₀ + l • v) s • E s by rw [← e0]; simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]] at z1
  let ι := (Fintype.equivFin (Σ i, Fin (K i))).symm
  obtain ⟨_, f, f', _, _, d₁, g, d₁', -, -, gd, -⟩ := exists_matched_zeros_liesOverPoint p2 sh w lm L ⟨curveWithCusps_le_self D, curveWithCusps_le_self D', fun g u j => iff_of_true j ((L.2.2 g u (L.1.1.1 j)).1 j)⟩ (d := fun s => Y _ (ι s).2) (μ := fun s => M _ (ι s).2) (integralClass_sum_smul hE _) (ms _)
    ⟨r0, fun s => ⟨(z1 _ _).1, fun s' g j W u u' => ι.injective (by
      beta_reduce at u u'
      generalize ι s = q at u
      generalize ι s' = q' at u'
      obtain ⟨i, q⟩ := q
      obtain ⟨i', q'⟩ := q'
      obtain rfl := (zy i).2 i' g j W ((z3 i q).1 u) ((z3 i' q').1 u')
      exact congrArg _ ((z1 i q).2 q' g j W u u'))⟩, zy', ⟨c, by
      rw [ι.sum_comp fun q => M _ q.2, Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => z2 i, show ∑ i, (μ ∘ a) i = _ from sy, s]; exact (ev_holds p X p2 B).2 _ c D eB b⟩, fun s => by
      rcases (z3 _ (ι s).2).2 with q | ⟨q, u⟩ <;> simp only [q]
      · exact ⟨hp.out.two_le.lt_of_ne' p2, fun o => (o rfl).elim⟩
      obtain ⟨β, β', h, h', o, ne⟩ := pt (ι s).1
      exact ⟨(Nat.succ_le_succ (zb p X p2 A r c D β _ _ w.hy.1 w.hy.2.2 ev L.1 nD h (fun q => ne fun φ l j _ => by simp [(q.2 _ _ _ _ _ _ l).2, dv, ser]) (zy _).1.1 fun δ j => (cv h' o j).elim fun γ c => mn L b' c.1 c.2 (zy _).1.1 (ly _))).trans_lt lt,
        fun _ C C' β β' d₁ v h o pn y => mn (st_tr p2 L v) (hz_le p2 b' v.2.1) h o pn (liesOverPoint_trans b (ly _) (liesOverPoint_trans (curveWithCusps_le_self D) u y))⟩⟩
  exact ⟨D, D', f, f', _, _, d₁, _, d₁', L, gd⟩
end ProPGrothendieck.CurvesOverTowers
