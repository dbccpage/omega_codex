import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.FirstCoefficient

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {B : Set (Qb p)} {n : ℕ} {G : Fin n → X.Ω}
def HasSimpleSeparatedZeros (t : X.Ω) (B : Set (Qb p)) (J : Subgroup X.Au) (ω : X.Ω) (P : Qb p → Prop) : Prop := ∀ W ∈ X.PP t Bᶜ, X.ev W ω = 0 → P (X.ev W t) ∧ W.valuation ω = W.valuation (t - X.c (X.ev W t)) ∧
  ∀ U ∈ X.PP t {X.ev W t}, X.ev U ω = 0 → ∃ s ∈ J, s • W = U
theorem formRoots_gen (p2 : p ≠ 2) (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (g1 : ∀ i, ∀ s ∈ J, s (G i) = G i) (g2 : ∀ W ∈ X.PP t Bᶜ, ∀ i, G i ∈ W) {P : Qb p → Prop} (hY : ∀ᶠ x in cofinite, P x)
    (two : ∀ W ∈ X.PP t Bᶜ, ∀ U ∈ X.PP t Bᶜ, ∃ H ∈ Submodule.span (Qb p) (Set.range G), X.ev W H ≠ 0 ∧ ((∀ s ∈ J, s • W ≠ U) → X.ev U H = 0)) :
    ∃ a : Fin n → Qb p, (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ X.PP t Bᶜ → ∀ H ∈ Submodule.span (Qb p) (Set.range G), V.valuation H ≤ V.valuation (∑ i, a i • G i)) ∧ HasSimpleSeparatedZeros t B J (∑ i, a i • G i) P := by
  have ht := rc.1
  have jl := re_le rc ft
  have jg := homomorphismSpace_gm_of_rc rc
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ p2 ht
  choose Sf fS hf using derivation_eval_cofinite p2 d
  have gd := (eventually_all.2 fun i => hf (G i)).and hY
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
    obtain ⟨H, h, e, -⟩ := two W w W w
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
    obtain ⟨H, h, e, -⟩ := two W w W w
    obtain ⟨δ, k⟩ := der H h
    simpa [e, o] using k W w z
  refine ⟨fun V v o => mx V v ?_, fun W w z => ⟨(key W w z).2, ?_, fun U u z' => by_contra fun o => ?_⟩⟩
  · by_cases m : t ∈ V
    · exact (hR V ⟨v, m, .inr (not_not.1 fun b => o ⟨v, m, b⟩)⟩).imp fun _ k => ⟨.inl k.1, k.2⟩
    · exact (hR' V ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v m⟩).imp fun _ k => ⟨.inr k.1, k.2⟩
  · have o := taylorPoly_ord p2 rc ft w D d 2 (fun s k => by simp only [← hω, map_sum, Algebra.smul_def, map_mul, g1 _ s k, ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 (jl k)).2]) (lw W w)
    have q : W.valuation (X.c (X.ev W (D ω)) * (t - X.c (X.ev W t))) = W.valuation (t - X.c (X.ev W t)) := by
      rw [map_mul, valuation_c_eq_one w.1 (nd W w z), one_mul]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one w.1 w.2.1) one_lt_two
  have u' := PP_mono (Set.singleton_subset_iff.2 w.2.2) u
  obtain ⟨H, h, e, e'⟩ := two W w U u'
  obtain ⟨δ, k⟩ := der H h
  have k1 := k U u' z'
  rw [e' fun s m q => o ⟨s, m, q⟩, zero_add, show X.ev U t = _ from u.2.2] at k1
  simpa [e, (mul_eq_zero.1 k1).resolve_left (nd U u' z')] using k W w z
theorem formRoots_root {ι : Type} [Fintype ι] {r : ι → X.Au} (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) (g1 : ∀ i, ∀ s ∈ J, s (G i) = G i) (g2 : ∀ W ∈ X.PP t Bᶜ, ∀ i, G i ∈ W)
    {N d} (h : IsNormFormQuotient t r G N d) {a : Fin n → Qb p} {P} (z : HasSimpleSeparatedZeros t B J (∑ i, a i • G i) P) {W} (w : W ∈ X.PP t Bᶜ) (o : X.ev W (∑ i, a i • G i) = 0) (d0 : d.eval (X.ev W t) ≠ 0) : IsSimpleRootOffRoots (normFormEval (.id _) a N) d (X.ev W t) := by
  have e : aeval t (normFormEval (.id _) a N) = aeval t d * ∏ q, r q (∑ i, a i • G i) := by
    have := congrArg (MvPolynomial.eval (X.c ∘ a)) h.2
    rw [MvPolynomial.eval_map] at this
    rw [← eval_map_algebraMap, map_normFormEval, eval_normFormEval]
    refine this.trans ?_
    simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, Algebra.smul_def, ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 (R.1 _)).2, Function.comp_apply, mul_comm (X.c _)]
  obtain ⟨q, a1, a2⟩ := R.2 1 (one_mem _)
  have v : W.valuation (aeval t (normFormEval (.id _) a N)) = W.valuation (t - X.c (X.ev W t)) := by
    rw [e, map_mul, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1).2 ⟨(aeval_mem_and_ev_aeval w.1 w.2.1 d).1, by rwa [(aeval_mem_and_ev_aeval w.1 w.2.1 d).2]⟩, one_mul, map_prod, Finset.prod_eq_single q (fun j _ k => ?_) (by simp), ← (z W w o).2.1]
    · simp only [map_sum, Algebra.smul_def, map_mul, g1 _ (r q) (by simpa using a1), ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 (R.1 _)).2]
    have u := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 j)) w
    have m : r j (∑ i, a i • G i) ∈ W := by simpa only [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv] using (sum_smul_mem_and_eval_sum u.1 a (g2 _ u)).1
    refine (valuation_eq_one_iff_mem_and_ev_ne_zero w.1).2 ⟨m, fun c => k (a2 j ?_)⟩
    obtain ⟨s, s1, s2⟩ := (z W w o).2.2 _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 j)) ⟨w.1, w.2.1, rfl⟩) ((ev_inv_smul_eq_ev_apply (R.1 j) w.1 m).trans c)
    simpa [mul_mem_cancel_right s1] using (rc.2.2.2.2.2.2 W w _ (mul_mem (R.1 j) (re_le rc ft s1)) (by rw [mul_smul, s2, smul_inv_smul])).1
  generalize normFormEval (.id _) a N = f at v
  have f0 : f.eval (X.ev W t) = 0 := by rw [← (aeval_mem_and_ev_aeval w.1 w.2.1 f).2, ev_eq_zero_iff_valuation_lt_one w.1 (aeval_mem_and_ev_aeval w.1 w.2.1 f).1, v]; exact valuation_sub_placeValue_lt_one w.1 w.2.1
  refine ⟨f0, ?_, d0⟩
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 f0
  rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, ← c_eq_algebraMap₂, mul_eq_left₀ ((_root_.map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ rc.1 _)), valuation_eq_one_iff_mem_and_ev_ne_zero w.1, (aeval_mem_and_ev_aeval w.1 w.2.1 g).2] at v
  simpa using v.2
variable {Q : Type} [Group Q] [TopologicalSpace Q]
theorem exists_injective_zeros_of_form (p2 : p ≠ 2) (A : HyperbolicCurves.Cu X Q) (tg : A.IsProPGroupOfCurve₂) {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (mc : A.IsCuspMarking ⊤ a b y) (n2 : 2 ≤ n) :
    (∀ W ∈ X.PP A.t A.Bᶜ, ∀ U ∈ X.PP A.t A.Bᶜ, ∃ H, A.Lw ⊤ H ∧ X.ev W H ≠ 0 ∧ ((∀ s ∈ A.J, s • W ≠ U) → X.ev U H = 0)) ∧ (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → A.t ∈ V → ¬ A.IsCuspPlace V → ∃ H, A.Lw ⊤ H ∧ H ≠ 0 ∧ H⁻¹ ∈ V) ∧
    ∀ ω P, A.Lw ⊤ ω → (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ X.PP A.t A.Bᶜ → ∀ H, A.Lw ⊤ H → V.valuation H ≤ V.valuation ω) → HasSimpleSeparatedZeros A.t A.B A.J ω P → ∀ r, r + 1 ≤ g + g + n →
      ∃ W : Fin r → X.ValuationRings, (∀ i, W i ∈ X.PP A.t A.Bᶜ ∧ X.ev (W i) ω = 0) ∧ Function.Injective fun i => X.ev (W i) A.t := by
  obtain ⟨-, ⟨L, hL, gn⟩, V, s, hV, hu⟩ := mc
  have ht := A.mp.rc.1
  have eJ : X.PointwiseFixingSubgroup L = A.J := le_antisymm (by
    obtain ⟨M, -, -, -, e, -⟩ := tg
    exact (Fx_le_Fx_of_subset fun z m => hL.ge fun s o => mem_Fx_iff_forall_apply_eq.1 (e.le o.1) z m).trans e.ge) fun s m => mem_Fx_iff_forall_apply_eq.2 fun z o => hL.le o s ⟨m, trivial⟩
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn gn
  have : IsAlgClosure L X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _, _, rfl⟩ := gn
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ ht
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have cj : ∀ {W W' : X.ValuationRings}, IsPlaceTrivialOnConstants ℚ_[p] W → IsPlaceTrivialOnConstants ℚ_[p] W' → (pl W = pl W' ↔ ∃ s ∈ A.J, s • W = W') := fun v v' => by
    refine (eq_comm.trans Subtype.ext_iff).trans ?_
    rw [← hpl _ v, ← hpl _ v', SurfaceActionWeightCriterion.comap_eq_comap_iff_exists_smul_eq, eJ]
  let D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L := -∑ k, Finsupp.single (pl (V k)) 1
  have dD : deg D = -(n + 1) := by rw [deg_neg, deg_sum_single_one_eq_card]; simp
  have hD : ∀ {W}, IsPlaceTrivialOnConstants ℚ_[p] W → D (pl W) = if A.IsCuspPlace W then -1 else 0 := fun {W} v => by
    simp only [D, Finsupp.neg_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, cj (hV _).1.1 v]
    split_ifs with c
    · obtain ⟨k, ⟨s, a, a'⟩, b⟩ := hu W c
      rw [Finset.sum_eq_single k (fun j _ n => if_neg fun ⟨s, e, e'⟩ => n (b j ⟨s, ⟨e, trivial⟩, e'⟩)) (by simp), if_pos ⟨s, a.1, a'⟩]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun ⟨s, a, b⟩ => c (b ▸ i4_cs A (hV j).1 a), neg_zero]
  have ur : ∀ W ∈ X.PP A.t A.Bᶜ, D (pl W) = 0 ∧ formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W w =>
    ⟨(hD w.1).trans (if_neg fun ⟨_, s, a, b, c⟩ => c (A.mp.ur _ w s a b)), basePoints_aux (hpl _ w.1) p2 (by rw [hτ, eJ]; exact A.mp.rc) (by rw [hτ]; exact w)⟩
  have lw : ∀ {f : L} {E}, f ≠ 0 → D ≤ E → (∀ R, E R ≤ ord R f + formOrder₂ R (dx (Qb p) L τ)) → A.Lw ⊤ f := fun {f E} f0 l h => by
    have m := fun R => (l R).trans (h R)
    refine ⟨hL.le f.2, fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W W.2; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0, or_iff_not_imp_left]
    rw [hD v] at a
    refine ⟨by split_ifs at a <;> omega, fun c => .inr ?_⟩
    rw [if_neg c] at a
    omega
  have ne : ∀ {W} {f : L}, IsPlaceTrivialOnConstants ℚ_[p] W → f ≠ 0 → ord (pl W) f = 0 → X.ev W f ≠ 0 := fun v f0 o e => by
    rw [ev_eq_zero_iff_valuation_lt_one v ((i4_mem (hpl _ v) _).2 o.ge), i4_lt (hpl _ v)] at e
    exact e.elim f0 (by omega)
  have jp := fun R => i4_jump hd D R (by omega)
  refine ⟨fun W w U u => ?_, fun W v m c => ?_, fun ω P l mx z r le => ?_⟩
  · have := ur W w
    have := ur U u
    by_cases e : pl W = pl U
    · obtain ⟨f, f0, h1, h2⟩ := jp (pl W)
      exact ⟨f, lw f0 le_rfl h1, ne w.1 f0 (by omega), fun o => ((cj w.1 u.1).1 e).elim fun s k => (o s k.1 k.2).elim⟩
    obtain ⟨f, f0, h1, h2⟩ := i4_jump hd (D + Finsupp.single (pl U) 1) (pl W) (by rw [deg_add, deg_single]; omega)
    have a := h1 (pl U)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at a
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne e] at h2
    refine ⟨f, lw f0 (le_add_of_nonneg_right (by simp)) h1, ne w.1 f0 (by omega), fun _ => ?_⟩
    rw [ev_eq_zero_iff_valuation_lt_one u.1 ((i4_mem (hpl _ u.1) _).2 (by omega)), i4_lt (hpl _ u.1)]
    exact .inr (by omega)
  · obtain ⟨f, f0, h1, h2⟩ := jp (pl W)
    obtain ⟨u, -, -, u1, u2⟩ := i4_fin (hpl _ v) ht' v (hτ ▸ m)
    rw [hD v, if_neg c] at h2
    exact ⟨f, lw f0 le_rfl h1, by simpa using f0, (i4_mem (hpl _ v) f⁻¹).2 (by rw [ord_inv]; omega)⟩
  obtain ⟨ω, rfl⟩ : ∃ z : L, z.1 = ω := ⟨⟨ω, hL.ge l.1⟩, rfl⟩
  have w0 : ω ≠ 0 := by
    rintro rfl
    obtain ⟨f, f0, h1, -⟩ := jp (pl (V 0))
    simpa [f0] using mx _ (hV 0).1.1 (fun o => by have := (ur _ o).1; rw [hD o.1, if_pos (hV 0).1] at this; omega) f (lw f0 le_rfl h1)
  let T := (dv (Qb p) ω).support.filter fun R => ∃ W ∈ X.PP A.t A.Bᶜ, X.ev W ω = 0 ∧ pl W = R
  have c := deg_mono (D := dw (Qb p) (ω * dx (Qb p) L τ)) (E := D + ∑ R ∈ T, Finsupp.single R 1) fun R => by
    obtain ⟨W, e⟩ := (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) L X.Ω X.ζ R X.ep).1
    have v := (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := L) W).2 ⟨R, e⟩
    obtain rfl : pl W = R := Subtype.ext ((hpl _ v).symm.trans e)
    simp only [form_divisor_apply_eq_formOrder, ordw_mul_eq_ord_add_ordw _ w0 hd, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases w : W ∈ X.PP A.t A.Bᶜ
    · have := ur W w
      by_cases o : ord (pl W) ω ≤ 0
      · split_ifs <;> omega
      have e := (ev_eq_zero_iff_valuation_lt_one v (l.2.1 ⟨W, w⟩)).2 ((i4_lt (hpl _ v) ω).2 (.inr (by omega)))
      obtain ⟨u, u0, u1, -, u2⟩ := i4_fin (hpl _ v) ht' v (hτ ▸ w.2.1)
      have := (i4_le (hpl _ v) u1 w0).1 (by rw [u0, hτ, (z W w e).2.1])
      rw [if_pos (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (show ord (pl W) ω ≠ 0 by omega), W, w, e, rfl⟩)]
      omega
    obtain ⟨f, f0, h1, h2⟩ := jp (pl W)
    have := (i4_le (hpl _ v) f0 w0).1 (mx W v w f (lw f0 le_rfl h1))
    split_ifs <;> omega
  rw [deg_form_divisor_eq_two_genus_sub_two (mul_ne_zero w0 hd), deg_add, dD, deg_sum_single_one_eq_card T fun R => R] at c
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
  choose W w1 w2 w3 using fun i => (Finset.mem_filter.1 (f i).2).2
  refine ⟨W, fun i => ⟨w1 i, w2 i⟩, fun i j e => f.injective (Subtype.ext ?_)⟩
  rw [← w3, ← w3, cj (w1 i).1 (w1 j).1]
  exact (z _ (w1 i) (w2 i)).2.2 _ ⟨(w1 j).1, (w1 j).2.1, e.symm⟩ (w2 j)
end ProPGrothendieck.CurvesOverTowers
