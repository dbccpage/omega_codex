import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.PuncturedCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.InertiaAtGoodPlace

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}
theorem exists_tower_punctured_double_cover (yc : GaussPointInertiaCentralises) (B : Finset X.Ω) (cB : B.card = 2 * 1 + 1) (h0 : 0 ∉ B) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q)
    (_ : TotallyDisconnectedSpace Q) (a b : Fin 1 → Q) (u : Multiplicative ℤ_[p] →* Q) (T : BranchedGaloisCover X.Ω Q) (P : _) (x : fx X.Ω T.af ⊤) (y : T.KK), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ SurfaceActionLimitTower.F2 p a b ∧
    Continuous u ∧ u (.ofAdd 1) = rel a b ∧ IsRamifiedOnlyAtPuncture T 1 (rel a b) P ∧ x.1 ∉ P.1 ∧ IsUnramifiedOutside₄ x B ∧ (∀ (O : Place X.Ω T.KK) d (l : ContinuousPadicCharacter p Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → l.1 d = 1) ∧ y ≠ 0 ∧ y ^ 2 = ∏ b ∈ B, (x.1 - algebraMap _ _ b) ∧
    X.Ω⟮x.1, y⟯ = fx X.Ω T.af ⊤ ∧ relfinrank X.Ω⟮x.1⟯ (fx X.Ω T.af ⊤) = 2 ∧ IsUnramifiedOutside₄ x.1 B ∧ IsUnramifiedOutside₄ x.1⁻¹ (insert 0 (B.image (·⁻¹))) ∧
    ∀ (σ : X.Ω ≃+* X.Ω) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ x = x ∧ τ y = (u : ℤ) • y := by
  obtain ⟨M, _, _, x, y, ⟨_, _, _, gn⟩, y0, ey, tp, rk, e1, e2, th⟩ := openImage_hq_holds X.Ω 1 B cB h0
  obtain ⟨V, xV, kV⟩ := exists_place_pole_stable (f := ∏ b ∈ B, (Polynomial.X - C b)) (by simp [ey]) (by rw [natDegree_finsetProd_X_sub_C_eq_card]; exact ⟨1, cB⟩) tp e1.1
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, h3⟩ := CurveSurfaceGroup.curveGroupExists_holds p X.Ω M (AlgebraicClosure M) {V}
  have g := inertia_image_iff_mem_cyclic_relator (openImage_tx_holds p X).1.some hπ
  rw [gn] at g
  obtain ⟨a, b, O, hF, hO, hx⟩ := g
  obtain ⟨T, P, μ, pu, pV, lf⟩ := exists_tower_automorphism_over hπ hO hx
  rw [gn] at pu
  obtain ⟨-, u, hu, h1, -⟩ := MarkedGraphOfGroups.exists_padicPower (h3 Q π hπ).1 (rel a b) 0
  obtain ⟨ι, hι, ht⟩ := exists_algHom_map_top_eq_fixedField T μ
  have hT (O : Place X.Ω T.KK) (d) (m : (μ x).1 ∈ O.1) (hd : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) : d = 1 :=
    by_contra fun n => (pu.2.2 O d n hd).elim fun f hf => xV ((pV x).1 ((hf _).2 (by rwa [(tower_mem_fixedField_top_iff T _).1 (μ x).2])))
  refine ⟨Q, _, _, ‹_›, ‹_›, ‹_›, ‹_›, a, b, u, T, P, μ x, μ y, SurfaceGroupOuterActions.A.index_eq_prime_pow_of_proP (h3 Q π hπ).1, hF, hu, h1, pu, mt (pV x).1 xV, eo_map_algEquiv μ e1, fun O d l hd => by_contra fun n => ?_, by simpa using y0,
    by simpa [hι] using congrArg ι ey, by rw [hι, hι, ← ht, ← tp, adjoin_map, Set.image_pair], by rw [hι, ← ht, ← Set.image_singleton, ← adjoin_map, relfinrank_map_map, relfinrank_top_right, rk],
    (yc _ Q T _).1 _ (eo_map_algEquiv μ e1) fun O d c _ h => hT O d (by simpa using add_mem ((O.1.valuation_le_one_iff _).1 h.le) (O.2.1 c)), ?_, fun σ w h => ?_⟩
  · obtain ⟨f, hf⟩ := pu.2.2 O d (fun h => n (by simp [h])) hd
    have : f⁻¹ * d * f ∈ l.1.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (by simp [rel])) (isClosed_singleton.preimage l.2) ((pu.2.1 _).1 fun z => by
      rw [hf, hd, hf, ← RingAut.mul_apply (T.af f), ← map_mul, ← RingAut.mul_apply, ← map_mul]; group)
    exact n (by simpa using this)
  · simpa using (yc _ Q T _).1 _ (eo_map_algEquiv μ e2) fun O d c hc h => hT O d (by_contra fun n => by
      have := O.1.valuation.map_sub_lt (valuation_lt_one_iff_eq_zero_or_inv_notMem₂.2 (.inr (by simpa using n)) : O.1.valuation (μ x⁻¹).1 < 1) h
      rw [sub_sub_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, ← map_inv₀, map_eq_zero] at this
      exact this.elim (fun h => hc (by simp [h])) fun h => h (O.2.1 _))
  · obtain ⟨θ, t1, t2, t3⟩ := th σ w h
    obtain ⟨τ, κ, ov, h⟩ := lf _ θ t1 (kV _ θ t1 t2)
    exact ⟨τ, κ, ov, by rw [h, t2], by simp [h, t3, -zsmul_eq_mul]⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem exists_conj_eq_on_stabilizer_gauss_point [T2Space Q] [TotallyDisconnectedSpace Q] (yc : GaussPointInertiaCentralises) (ht : Transcendental (Qb p) t) (T : BranchedGaloisCover X.Ω Q) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {x y : T.KK} (f : V[X])
    (e : y ^ 2 = aeval x (f.map V.subtype)) (hf : ¬ IsSquare (f.map (placeValueRingHom v))) (h : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤) {R} (gs : LiesOverGaussPoint V x R) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (sV : s • V = V)
    {τ κ} (ov : T.LiesOverWithActionFixing s τ κ ∅) (tx : τ x = x) (ty : τ y = y) : ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → κ d = q * d * q⁻¹ := by
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  have hx : x ∈ fx X.Ω T.af ⊤ := h ▸ subset_adjoin _ _ (by simp)
  refine ((yc _ Q T ⟨x, hx⟩).2 (Qb p) V _ (rs_ev_of_pl v)).2 R s τ κ ((fx X.Ω T.af ⊤).toSubfield ⊓ (τ : T.KK →+* T.KK).eqLocusField (.id _)) gs ov
    (isAlgebraic_of_mem_coordinates T ht h _ ⟨hx, tx⟩ ⟨h.le (subset_adjoin _ _ (by simp)), ty⟩ fun a => ⟨IntermediateField.algebraMap_mem _ _, (ov.1 _).trans (congrArg _ ?_)⟩) (fun z hz => hz) fun z hz => ?_
  · exact adjoin_le_iff.2 (show {t} ⊆ (fixedField (MulAction.stabilizer X.Au t) : Set X.Ω) from Set.singleton_subset_iff.2 fun m => m.2) a.2 ⟨s, s1⟩
  refine openImage_hr_holds X.Ω (Qb p) V _ (rs_ev_of_pl v) _ x y R _ _ s τ gs e (fun i => ?_) hf ov.1 (fun a ha => ?_) tx ty z (h.ge hz)
  · simp only [coeff_map]; exact ⟨(f.coeff i).2, rfl⟩
  · have m := (smul_valuationSubring_eq_iff₂.1 sV a).2 ha
    have := ev_smul_apply_of_fixes_c v s2 ha
    rw [← ev_eq_zero_iff_valuation_lt_one v (sub_mem m ha), place_ev_sub v m ha, ← this, sV, sub_self]
omit [IsTopologicalGroup Q] in
theorem exists_normal_dist_hom_lt {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q} {π : E →* X.Au} (c : Continuous fun x : E × Q => κ x.1 x.2) (op : ∀ z, IsOpen {e | π e z = z})
    (l : ContinuousPadicCharacter p Q) (k : ∀ e ∈ π.ker, ∀ q, l.1 (κ e q) = l.1 q) {ε : ℝ} (hε : 0 < ε) : ∃ W : Subgroup E, W.Normal ∧ (∃ S : Finset X.Ω, ∀ e, π e ∈ X.PointwiseFixingSubgroup S → e ∈ W) ∧
    κ.ker ≤ W ∧ ∀ e ∈ W, ∀ q, dist (l.1 (κ e q)).toAdd (l.1 q).toAdd < ε := by
  let U : Subgroup E :=
    { carrier := {e | ∀ q, dist (l.1 (κ e q)).toAdd (l.1 q).toAdd < ε}
      one_mem' := fun q => by simpa using hε
      mul_mem' := fun {a b} ha hb q => by
        rw [map_mul]; exact (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt (ha _) (hb q))
      inv_mem' := fun {a} ha q => by simpa [dist_comm] using ha (κ a⁻¹ q) }
  have o : IsOpen (U : Set E) := by
    have := l.2
    have := isClosedMap_fst_of_compactSpace _ (isClosed_le (continuous_const (y := ε)) (show Continuous fun x : E × Q => dist (l.1 (κ x.1 x.2)).toAdd (l.1 x.2).toAdd by fun_prop))
    convert this.isOpen_compl
    ext e; simp [U]
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have o' := U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen o))
  have k : π.ker ≤ U.normalCore := Subgroup.normal_le_normalCore.2 fun e h d => by simpa [k e h] using hε
  refine ⟨U.normalCore, inferInstance, ?_, Subgroup.normal_le_normalCore.2 fun e (h : _ = _) q => by simpa [h] using hε, fun e h => U.normalCore_le h⟩
  obtain ⟨S, hS⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o'.isClosed_compl.isCompact) (fun z => ((MulAction.stabilizer X.Au z).comap π : Set E)) (fun z => Subgroup.isClosed_of_isOpen _ (op z))
    (Set.eq_empty_of_forall_notMem fun e h => h.1 (k (AlgEquiv.ext (Set.mem_iInter.1 h.2))))
  exact ⟨S, fun e h => by_contra fun n => hS.le ⟨n, Set.mem_iInter₂.2 (mem_Fx_iff_forall_apply_eq.1 h)⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
