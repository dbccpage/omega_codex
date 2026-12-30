import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.RankBound.RankAndGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.GroupMapContinuity

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {B : Set (Qb p)} {n : ℕ} {G : Fin n → X.Ω} {D : CurveWithCusps X}
theorem rankBound_aux_of_odd_prime (p2 : p ≠ 2) (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (g1 : ∀ i, ∀ s ∈ J, s (G i) = G i) (g2 : ∀ W ∈ X.PP t Bᶜ, ∀ i, G i ∈ W) {P : Qb p → Prop} (hY : ∀ᶠ x in cofinite, P x)
    (one : ∀ W ∈ X.PP t Bᶜ, ∃ H ∈ Submodule.span (Qb p) (Set.range G), X.ev W H ≠ 0)
    (two : ∀ᶠ x in cofinite, ∀ W ∈ X.PP t {x}, ∀ U ∈ X.PP t {x}, (∀ s ∈ J, s • W ≠ U) → ∃ H ∈ Submodule.span (Qb p) (Set.range G), X.ev W H ≠ 0 ∧ X.ev U H = 0) :
    ∃ a : Fin n → Qb p, (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ X.PP t Bᶜ → ∀ H ∈ Submodule.span (Qb p) (Set.range G), V.valuation H ≤ V.valuation (∑ i, a i • G i)) ∧ HasSimpleSeparatedZeros t B J (∑ i, a i • G i) P := by
  have ht := rc.1
  have jl := re_le rc ft
  have jg := homomorphismSpace_gm_of_rc rc
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ p2 ht
  choose Sf fS hf using derivation_eval_cofinite p2 d
  have gd := (eventually_all.2 fun i => hf (G i)).and (hY.and two)
  obtain ⟨R, -, fR, hR⟩ := exists_finite_place_representatives p2 ht jl jg ((mem_cofinite.1 gd).union rc.2.1)
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := t⁻¹) p2 (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  have : Uncountable ℚ_[p] := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField _))
  obtain ⟨a, fa⟩ := exists_derivationValuesFree (algebraMap ℚ_[p] (Qb p)) n _ ((Set.finite_iUnion fun i => fS (G i)).union ((fR.union fR').image2 X.ev (Set.finite_range fun i : _ × _ => G i.1 / G i.2)))
  generalize algebraMap ℚ_[p] (Qb p) ∘ a = a at fa
  refine ⟨a, ?_⟩
  generalize hω : ∑ i, a i • G i = ω
  have sp : ∀ W ∈ X.PP t Bᶜ, ∀ H ∈ Submodule.span (Qb p) (Set.range G), H ∈ W := fun W w H h => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    exact (sum_smul_mem_and_eval_sum w.1 b (g2 W w)).1
  have lw : ∀ W ∈ X.PP t Bᶜ, ω ∈ W := fun W w => hω ▸ (sum_smul_mem_and_eval_sum w.1 a (g2 W w)).1
  have mx : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ W ∈ R ∪ R', ∃ s ∈ J, s • W = V) → ∀ H ∈ Submodule.span (Qb p) (Set.range G), V.valuation H ≤ V.valuation ω := by
    rintro _ v ⟨W, w, s, m, rfl⟩
    refine hω ▸ valuation_le_free_combination v fa fun i j k => .inr ⟨W, w, _, ⟨(i, j), rfl⟩, ?_⟩
    have e : s (G i / G j) = G i / G j := by rw [map_div₀, g1 i s m, g1 j s m]
    have := ev_smul_apply_of_fixes_c (by simpa using Pl_smul_valuationSubring v s⁻¹) (mem_Fx_insert_Cs_iff.1 (jl m)).2 (apply_mem_smul_valuationSubring_iff.1 (e.symm ▸ k : s _ ∈ s • W))
    rw [← this, e]
  have key := fun W (w : W ∈ X.PP t Bᶜ) (z : X.ev W ω = 0) => Set.notMem_compl_iff.1 fun b => by
    obtain ⟨H, h, e⟩ := one W w
    obtain ⟨U, m, k⟩ := hR W ⟨w.1, w.2.1, .inl b⟩
    exact (((valuation_eq_one_iff_mem_and_ev_ne_zero w.1).2 ⟨sp W w H h, e⟩).ge.trans (mx W w.1 ⟨U, .inl m, k⟩ H h)).not_gt ((ev_eq_zero_iff_valuation_lt_one w.1 (lw W w)).1 z)
  have der : ∀ H ∈ Submodule.span (Qb p) (Set.range G), ∃ δ : intDerivation (Qb p), ∀ W ∈ X.PP t Bᶜ, X.ev W ω = 0 → X.ev W H + X.ev W (D ω) * δ (X.ev W t) = 0 := fun H h => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    obtain ⟨δ, d1, d2⟩ := fa b
    refine ⟨δ, fun W u z => ?_⟩
    have k1 := (key W u z).1
    have w : W ∈ X.PP t {X.ev W t} := ⟨u.1, u.2.1, rfl⟩
    have m := g2 W u
    have e := fun i => (k1 i W w).2 (m i) δ fun c m => d1 c (.inl (Set.mem_iUnion.2 ⟨i, m⟩))
    have := congrArg δ ((sum_smul_mem_and_eval_sum w.1 a m).2.symm.trans (hω ▸ z))
    simp only [← hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum w.1 b m).2, (sum_smul_mem_and_eval_sum w.1 a fun i => (k1 i W w).1).2, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [map_sum, Derivation.leibniz, e, d2, map_zero, smul_eq_mul] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans this
  have nd : ∀ W ∈ X.PP t Bᶜ, X.ev W ω = 0 → X.ev W (D ω) ≠ 0 := fun W w z o => by
    obtain ⟨H, h, e⟩ := one W w
    obtain ⟨δ, k⟩ := der H h
    simpa [e, o] using k W w z
  refine ⟨fun V v o => mx V v ?_, fun W w z => ⟨(key W w z).2.1, ?_, fun U u z' => by_contra fun o => ?_⟩⟩
  · by_cases m : t ∈ V
    · exact (hR V ⟨v, m, .inr (not_not.1 fun b => o ⟨v, m, b⟩)⟩).imp fun _ k => ⟨.inl k.1, k.2⟩
    · exact (hR' V ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v m⟩).imp fun _ k => ⟨.inr k.1, k.2⟩
  · have o := taylorPoly_ord p2 rc ft w D d 2 (fun s k => by simp only [← hω, map_sum, Algebra.smul_def, map_mul, g1 _ s k, ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 (jl k)).2]) (lw W w)
    have q : W.valuation (X.c (X.ev W (D ω)) * (t - X.c (X.ev W t))) = W.valuation (t - X.c (X.ev W t)) := by
      rw [map_mul, valuation_c_eq_one w.1 (nd W w z), one_mul]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one w.1 w.2.1) one_lt_two
  have u' := PP_mono (Set.singleton_subset_iff.2 w.2.2) u
  obtain ⟨H, h, e, e'⟩ := (key W w z).2.2 W ⟨w.1, w.2.1, rfl⟩ U u fun s m q => o ⟨s, m, q⟩
  obtain ⟨δ, k⟩ := der H h
  have k1 := k U u' z'
  rw [e', zero_add, show X.ev U t = _ from u.2.2] at k1
  simpa [e, (mul_eq_zero.1 k1).resolve_left (nd U u' z')] using k W w z
theorem eventually_cofinite_exists_form_separating_places (p2 : p ≠ 2) (ht : Transcendental (Qb p) t) {ι : Type} [Fintype ι] {r : ι → X.Au} (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) {u H : X.Ω} (H0 : H ≠ 0) (u1 : ∀ s ∈ J, s u = u)
    (u2 : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s u = u → s ∈ J) {N : Submodule (Qb p) X.Ω} (a : H ∈ N) (b : u * H ∈ N) :
    ∀ᶠ x in cofinite, ∀ W ∈ X.PP t {x}, ∀ U ∈ X.PP t {x}, (∀ s ∈ J, s • W ≠ U) → ∃ H ∈ N, X.ev W H ≠ 0 ∧ X.ev U H = 0 := by
  have E := (ev_holds₂ p X p2).2 t ht
  filter_upwards [E.2.2 H H0, eventually_cofinite_mem_of_mem_PP ht u, eventually_all.2 fun q => eventually_imp_distrib_left.2 fun n : r q u - u ≠ 0 => E.2.2 _ n] with x h m k W w U v n
  obtain ⟨s, g, rfl⟩ := (E.2.1 x).2 W w U v
  obtain ⟨q, c, -⟩ := R.2 s g
  have e : r q u = s u := by rw [← u1 _ c, ← AlgEquiv.mul_apply, mul_inv_cancel_left, u1 _ c]
  have ev {V} (o : V ∈ X.PP t {x}) : X.ev V (u * H - X.c (X.ev (s • W) u) * H) = (X.ev V u - X.ev (s • W) u) * X.ev V H := by
    have := ((valuation_eq_one_iff_mem_and_ev_ne_zero o.1).1 (h V o)).1
    rw [place_ev_sub o.1 (mul_mem (m V o) this) (mul_mem (c_mem_valuationSubring o.1 _) this), place_ev_mul o.1 (m V o) this, place_ev_c_mul o.1 _ this, sub_mul]
  refine ⟨_, sub_mem b (by rw [c_eq_algebraMap₂, ← Algebra.smul_def]; exact N.smul_mem _ a), ev w ▸ mul_ne_zero ?_ ((valuation_eq_one_iff_mem_and_ev_ne_zero w.1).1 (h W w)).2, by rw [ev v, sub_self, zero_mul]⟩
  have := ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (k q (e ▸ sub_ne_zero.2 fun z => n s (u2 s g z) rfl) _ v)).2
  rwa [e, place_ev_sub v.1 (apply_mem_smul_valuationSubring_iff.2 (m W w)) (m _ v), ev_smul_apply_of_fixes_c w.1 (mem_Fx_insert_Cs_iff.1 g).2 (m W w)] at this
theorem rankBound_of_Rc (p2 : p ≠ 2) (rc : IsUnramifiedContinuousRep X t B D.J (n := 0) 1) (ft : D.J ≤ X.PointwiseFixingSubgroup {t}) : ∃ u, (∀ s ∈ D.J, s u = u) ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s u = u → s ∈ D.J := by
  obtain ⟨z, y⟩ := rc.2.1.infinite_compl.nonempty
  obtain ⟨V, v⟩ := (((ev_holds₂ p X p2).2 t rc.1).2.1 z).1
  obtain ⟨S, fS, hS⟩ := (go_geo D).2
  obtain ⟨T, fT, hJ, -⟩ := exists_finite_eq_Fx_union ev_holds₂ p2 rc.1 (Set.mem_insert t X.ConstantField₃) fS (fun s hs => hS s (Fx_le_Fx_of_subset (Set.union_subset Set.subset_union_right fun _ o => .inl (.inr o)) hs)) (re_le rc ft)
  obtain ⟨u, b1, b2, b3⟩ := exists_element_separating_conjugates ev_holds₂ p2 rc.1 v.1 fT hJ fun s m o => (rc.2.2.2.2.2.2 V (PP_mono (Set.singleton_subset_iff.2 y) v) s m o).1
  exact ⟨u, b1, fun s m o => by_contra fun c => one_ne_zero (b2.symm.trans (o ▸ (b3 s m).2 c))⟩
theorem exists_coordinate_generating_field_with (p2 : p ≠ 2) (D : CurveWithCusps X) {u : X.Ω} (hu : Transcendental (Qb p) u) (fu : D.J ≤ X.PointwiseFixingSubgroup {u}) : ∃ t, Transcendental (Qb p) t ∧ D.J ≤ X.PointwiseFixingSubgroup {t} ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s u = u → s ∈ D.J := by
  obtain ⟨Q, _, _, _, _, _, _, B, π, mp, -⟩ := exists_proPGroupOf p2 D hu fu Set.finite_empty
  obtain ⟨y, a, b⟩ := rankBound_of_Rc p2 mp.rc fu
  by_cases h : Transcendental (Qb p) y
  · exact ⟨y, h, fun s m => mem_Fx_singleton_iff.2 (a s m), fun s m o => b s (mem_Fx_insert_Cs_iff.2 ⟨o, (mem_Fx_insert_Cs_iff.1 m).2⟩) (mem_Fx_insert_Cs_iff.1 m).1⟩
  obtain ⟨c, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (not_not.1 h)
  exact ⟨u, hu, fu, fun s m _ => b s m ((mem_Fx_insert_Cs_iff.1 m).2 c)⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {E : HyperbolicCurves.Cu X Q} (h : IsProPGroupOf D E)
include h
omit [T2Space Q] in
theorem Hz_apply_pi_of_continuous_additive {ν : Q → ℤ_[p]} (c : Continuous ν) (a : ∀ u w, ν (u * w) = ν u + ν w) : D.IsPadicClass p fun s => ν (E.π s) := by
  have o : ν 1 = 0 := by simpa using a 1 1
  have ad : ∀ s ∈ D.J, ∀ s' ∈ D.J, ν (E.π (s * s')) = ν (E.π s) + ν (E.π s') := fun s i s' b => by rw [E.mp.mul s (h.2.1.ge i) s' (h.2.1.ge b), a]
  refine ⟨ad, fun s m => (congrArg ν (h.2.2.1 s m)).trans o, fun U u => ?_⟩
  obtain ⟨K, n⟩ := NonarchimedeanAddGroup.is_nonarchimedean U u
  obtain ⟨H, k⟩ := exists_subgroup_mem_iff_additive_mem (l := fun s => ν (E.π s)) ad K.toAddSubgroup
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (K.isOpen.preimage c) (show ν 1 ∈ K from o ▸ zero_mem _)
  exact ⟨H, ⟨fun s m => ((k s).1 m).1, gm_imp (gm_and_homomorphismSpace (go_geo D).2 (E.mp.con O.toOpenSubgroup)) fun s m => (k s).2 ⟨m.1, hO m.2⟩, fun W w c s m r => (k s).2 ⟨m, by
    rw [show E.π s = 1 from by_contra fun q => c (h.2.2.2.1 W ⟨w, s, h.2.1.ge m, r, q⟩), o]; exact zero_mem _⟩⟩, fun s m => n ((k s).1 m).2⟩
omit [T2Space Q] in
theorem exists_eq_sum_integralClass_mul {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : ∃ (N : ℕ) (f : Fin N → X.Au → ℤ_[p]) (β : Fin N → ℂ_[p]), (∀ i, D.IsPadicClass p (f i)) ∧ ∀ s, l (E.π s) = ∑ i, zC p (f i s) * β i := by
  obtain ⟨M, C, k, G, -⟩ := h.1
  obtain ⟨T, d⟩ := exists_finset_dense_closure_of_Gh G
  have c := continuousOn_univ.1 z.2.1
  have a u w : l (u * w) = l u + l w := by simpa using (z.2.2.2 u trivial w trivial).2
  let W := Submodule.span ℚ_[p] (l '' T)
  have : FiniteDimensional ℚ_[p] W := FiniteDimensional.span_of_finite _ (T.finite_toSet.image l)
  have m u : l u ∈ W := closure_minimal (t := l ⁻¹' W) ((Subgroup.closure_le (W.toAddSubgroup.toSubgroup.comap (.mk' (fun u => Multiplicative.ofAdd (l u)) a))).2 fun u m => Submodule.subset_span ⟨u, m, rfl⟩)
    (W.closed_of_finiteDimensional.preimage c) (d u)
  let b := Module.finBasis ℚ_[p] W
  have cc : Continuous fun u i => b.repr ⟨l u, m u⟩ i := continuous_pi fun i => (b.coord i).continuous_of_finiteDimensional.comp (c.subtype_mk m)
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn cc.continuousOn
  obtain ⟨γ, g⟩ := NormedField.exists_lt_norm ℚ_[p] R
  have g0 := ((norm_nonneg _).trans (hR 1 trivial)).trans_lt g
  refine ⟨_, fun i s => ⟨b.repr ⟨_, m (E.π s)⟩ i / γ, by rw [norm_div, div_le_one g0]; exact ((norm_le_pi_norm _ i).trans (hR _ trivial)).trans g.le⟩, fun i => γ • (b i).1, fun i => Hz_apply_pi_of_continuous_additive h (ν := fun u => ⟨b.repr ⟨_, m u⟩ i / γ, _⟩)
    ((((continuous_apply i).comp cc).div_const γ).subtype_mk fun u => by rw [norm_div, div_le_one g0]; exact ((norm_le_pi_norm _ i).trans (hR _ trivial)).trans g.le) fun u w => Subtype.ext ?_, fun s => ?_⟩
  · refine Eq.trans ?_ (add_div _ _ _)
    rw [← Finsupp.add_apply, ← map_add]
    exact congrArg (b.repr · i / γ) (Subtype.ext (a u w))
  · refine (congrArg W.subtype (b.sum_repr ⟨_, m (E.π s)⟩)).symm.trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_smul, ← div_mul_cancel₀ (b.repr _ i) (norm_pos_iff.1 g0), mul_smul, Algebra.smul_def]
    rfl
end ProPGrothendieck.CurvesOverTowers
