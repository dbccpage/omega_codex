import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.SurfaceGroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.ParameterIndependence

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem finite_critical_values (u : F) : {c | ∃ R : Place k F, 1 < ord R (u - algebraMap k F c)}.Finite := by
  refine ((finite_support_ordw (k := k) (dx k F u)).biUnion (t := fun R => {c | 0 < ord R (u - algebraMap k F c)}) fun R _ => Set.Subsingleton.finite fun a h c h' => ?_).subset fun c ⟨R, o⟩ => ?_
  · have := ord_add_ge R (f := u - algebraMap k F c) (g := -(u - algebraMap k F a)) (n := 1) (.inr h') (.inr (by rwa [ord_neg]))
    rw [show u - algebraMap k F c + -(u - algebraMap k F a) = algebraMap k F (a - c) by rw [map_sub]; ring, ord_const] at this
    simpa [sub_eq_zero] using this
  · have w := (ordw_dx_eq_ord_sub_one R (f := u - algebraMap k F c) (by omega)).2
    rw [show dx k F (u - algebraMap k F c) = dx k F u by simp] at w
    exact Set.mem_biUnion (x := R) (show formOrder₂ R _ ≠ 0 by omega) (zero_lt_one.trans o)
theorem exists_simple_zeros_through_places (Z : Finset (Place k F)) : ∃ τ : F, (∀ P ∈ Z, ord P τ = 1) ∧ ∀ P : Place k F, ord P τ ≤ 1 := by
  classical
  obtain ⟨a, ha⟩ := approx Z 0 1
  obtain ⟨P₀⟩ := exists_place (k := k) (F := F)
  obtain ⟨v, hv⟩ := approx (insert P₀ (dv k a).support) 0 fun P => if P ∈ Z then 1 else 0
  simp only [Pi.zero_apply, sub_zero, Pi.one_apply, Finset.mem_insert, Finsupp.mem_support_iff, principal_divisor_apply_eq_ord] at ha hv
  have v0 := (hv P₀ (.inl rfl)).1
  obtain ⟨z, hz⟩ := (finite_critical_values (k := k) (a / v ^ 2)).infinite_compl.nonempty
  have lt : ∀ P : Place k F, a ≠ 0 → ord P a < 2 * ord P v → ord P (a - z • v ^ 2) = ord P a := fun P a0 l => by
    rw [sub_eq_add_neg]
    refine (ord_add_of_lt P a0 (or_iff_not_imp_left.2 fun n => ?_)).2
    rwa [ord_neg, ord_smul _ (by rintro rfl; simp at n), ord_pow]
  have e1 : ∀ P ∈ Z, ord P (a - z • v ^ 2) = 1 := fun P m => by
    have := (hv P (.inr (by rw [(ha P m).2]; simp))).2
    rw [if_pos m] at this
    rw [lt P (ha P m).1 (by rw [(ha P m).2]; omega), (ha P m).2]
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, fun P m => ((ha P m).1 rfl).elim, fun P => by simp [ord_zero]⟩
  refine ⟨_, e1, fun P => ?_⟩
  by_cases m : P ∈ Z
  · exact (e1 P m).le
  by_cases c : 0 < ord P v
  · have : ord P a = 0 := by_contra fun n => by have := (hv P (.inr n)).2; rw [if_neg m] at this; omega
    rw [lt P a0 (by omega)]
    omega
  have := not_lt.1 (not_exists.1 hz P)
  rcases eq_or_ne (a / v ^ 2 - algebraMap k F z) 0 with o | o
  · rw [show a - z • v ^ 2 = 0 by rw [sub_eq_zero, div_eq_iff (pow_ne_zero _ v0)] at o; rw [o, Algebra.smul_def, sub_self], ord_zero]
    omega
  rw [show a - z • v ^ 2 = v ^ 2 * (a / v ^ 2 - algebraMap k F z) by rw [Algebra.smul_def]; field_simp, ord_mul _ (pow_ne_zero _ v0) o, ord_pow]
  omega
theorem exists_form_ordw_eq_zero (g : 1 ≤ gen k F) (P : Place k F) : ∃ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F), ω ≠ 0 ∧ formOrder₂ P ω = 0 := by
  classical
  by_contra! h
  have := infinite_places (k := k) (F := F)
  have r := riemann_roch₂ (0 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have r' := riemann_roch₂ (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have := finiteDimensional_WS (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have e := Submodule.finrank_mono (show FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1) from fun ω m => (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun o R => by
    have a : 0 ≤ formOrder₂ R ω := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left o R
    rw [Finsupp.single_apply]
    split_ifs with c
    · subst c
      have := h ω m o
      omega
    · exact a))
  rw [dm_WW_eq_finrank_WS, dim_riemannRoch_zero, deg_zero] at r
  rw [dm_WW_eq_finrank_WS, deg_single] at r'
  obtain ⟨ω, m, o⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F)) fun e => by
    rw [e, finrank_bot] at r
    omega
  obtain ⟨Q, hQ⟩ := (finite_support_ordw (k := k) ω).infinite_compl.nonempty
  have a := dim_riemannRoch_add_single_le (Finsupp.single P 1 - Finsupp.single Q 1) Q
  rw [sub_add_cancel] at a
  obtain ⟨f, f0, l⟩ := exists_effective_of_finrank_riemannRoch_pos (D := Finsupp.single P 1 - Finsupp.single Q 1) (by omega)
  have e := eq_of_le_of_deg l (by rw [deg_add, deg_sub, deg_principal_divisor_eq_zero₂, deg_single, deg_single, deg_zero]; omega)
  have b := dim_riemannRoch_add_principal (Finsupp.single P 1) f0
  rw [show Finsupp.single P 1 + dv k f = Finsupp.single Q 1 by rw [← sub_eq_zero, e]; abel] at b
  have := ((mem_formSubspaceOfDivisor_iff _ _).1 (differentials_le_of_finrank_sub_degree_le (zero_le_single_place Q) (by rw [dim_riemannRoch_zero, deg_zero, deg_single]; omega) m)).resolve_left o Q
  rw [Finsupp.single_eq_same, show formOrder₂ Q ω = 0 from not_not.1 hQ] at this
  omega
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y₀ Y : ClosedProPSurfaceGroup p} {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} {u : (Y.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]}
theorem exists_form_of_weightOne₂ (tg : A.IsProPGroupOfCurve₂) {m} (w : A.HasWeight₂ ⊤ 1 m) : ∃ H, A.Lw ⊤ H ∧ (∀ V, A.bz 1 m V = X.ev V H) ∧ (H = 0 → m = 0) := by
  have hp := Y.odd
  obtain ⟨_, _, e', l', G', li, sp', he', hl', un⟩ := weightsZeroAndOne_holds p X hp Y.Q A tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩
  obtain ⟨b, h⟩ := exists_eq_sum_of_wv hp ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1 (fun i => (he' i).1) (fun i => (hl' i).1) un w
  refine ⟨∑ k, b k • G' k, (sp' _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, rfl⟩), fun V => ?_, fun o => funext fun a => ?_⟩
  · rw [bz_eq_sum_ev ⊤ he' hl' (a := 0) (b := fun k => b k) (fun u _ => by simpa using h u), (eval_sum_smul_of_mem V.2.1 b fun k => ((sp' _).2 (Submodule.subset_span ⟨k, rfl⟩)).2.1 V).2]
    simp only [PadicComplex.coe_eq, map_sum, map_mul]
  · simp [h, Fintype.linearIndependent_iff.1 li b o]
theorem Wv_map_of_Uq (tg : A.IsProPGroupOfCurve₂) (q : IsInjectiveLinearOnHoms A₀ A u) {n l} (w : A.HasWeight₂ ⊤ n l) : A₀.HasWeight₂ ⊤ n (u l) := by
  obtain ⟨S, f, h⟩ := nearOne_and (nearOne_and ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1 w.2) q.2
  refine ⟨(q.1 l w.1).1, S, f, fun s m μ g a _ => ?_⟩
  obtain ⟨⟨⟨κ, g', -⟩, h1⟩, h2⟩ := h s m
  obtain ⟨h3, h4⟩ := h2 μ κ g g' l w.1
  have z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (X.res s • l) := ⟨continuousOn_const, (galoisExtendCompletion_continuous _).comp_continuousOn w.1.2.1, rfl, fun x o y o' => ⟨by simp, by
    simp only [Pi.smul_apply, Pi.one_apply, one_mul, (w.1.2.2.2 x o y o').2]
    exact map_add (galoisExtendCompletion (X.res s)) _ _⟩⟩
  have := (Zc_sum_and_map_sum q {()} (fun _ => zC p (X.χ s) ^ n) fun _ => z).2
  rw [Finset.sum_singleton, Finset.sum_singleton, h4, ← show l ∘ κ = zC p (X.χ s) ^ n • X.res s • l from funext fun y => h1 κ g' y trivial, h3] at this
  exact congrFun this a
variable {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Y.Q} (G : IsProPCurveGroup p ∅ k) (hJ : A.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap A.J A.π .refl k)
include G hJ i
theorem exists_weightOne_form_ne_zero_at (V : A.P) : ∃ l, A.HasWeight₂ ⊤ 1 l ∧ A.bz 1 l V ≠ 0 := by
  have hp := Y.odd
  have := G.1.2.2.2.1
  have nc := dualBasis_not_Cs A G hJ i
  have hL := coe_field_eq_fibreSums_openTop A G hJ
  obtain ⟨_, _, -, l, H, -, sp, -, hl, -⟩ := weightsZeroAndOne_holds p X hp Y.Q A ⟨M, ∅, k, G, hJ, i⟩ ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩
  obtain ⟨_, _, _, g⟩ := gn_of_gq G
  have tL : A.t ∈ M := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  obtain ⟨P, hP⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V.1).1 V.2.1
  obtain ⟨ω, a, b, c⟩ := exists_form_ordw_eq_zero (by have := Y.sf.1; omega) P
  obtain ⟨d0, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  have w := (lw (ω / _)).2 (by rwa [div_mul_cancel₀ _ d0])
  have n := (eval_ne_zero_iff_ord_mul_differential_eq_zero hp nc hL tL hP w V.2).2 ⟨div_ne_zero b d0, by rwa [div_mul_cancel₀ _ d0]⟩
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 w)
  rw [← ht, (eval_sum_smul_of_mem V.2.1 t fun k => ((sp _).2 (Submodule.subset_span ⟨k, rfl⟩)).2.1 V).2] at n
  obtain ⟨j, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  exact ⟨l j, (hl j).1, by rw [(hl j).2, PadicComplex.coe_eq]; simpa using right_ne_zero_of_mul o⟩
theorem basePointFree_of_surjective_on_homs {Q : Type} [Group Q] [TopologicalSpace Q] {v : (Q → ℂ_[p]) → Y.Q → ℂ_[p]} (o : ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ v l = m) : IsBasePointFree₂ A v := fun V =>
  let ⟨m, a, b⟩ := exists_weightOne_form_ne_zero_at G hJ i V
  let ⟨l, c, d⟩ := o m a.1
  ⟨l, c, d ▸ b⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_Cu_Nb_of_Uq {M₀ : IntermediateField (Qb p) X.Ω} {k₀ : ProPGrothendieck.Ge M₀ →* Y₀.Q} (G₀ : IsProPCurveGroup p ∅ k₀) (J₀ : A₀.J = X.PointwiseFixingSubgroup M₀) (i₀ : InducesGroupMap A₀.J A₀.π .refl k₀) (q : IsInjectiveLinearOnHoms A₀ A u) :
    ∃ A₁ : Cu X Y₀.Q, A₁.J = A₀.J ∧ A₁.π = A₀.π ∧ NoBasePointOverMarkedValues A₁ u := by
  classical
  have hp := Y.odd
  have tg₀ : A₀.IsProPGroupOfCurve₂ := ⟨M₀, ∅, k₀, G₀, J₀, i₀⟩
  obtain ⟨V⟩ := (neBot_and_eventually_eval_ne_zero (A := A) hp).1.nonempty
  obtain ⟨l, w, n⟩ := exists_weightOne_form_ne_zero_at G hJ i V
  obtain ⟨H, h1, h2, h3⟩ := exists_form_of_weightOne₂ tg₀ (Wv_map_of_Uq ⟨M, ∅, k, G, hJ, i⟩ q w)
  have nc := dualBasis_not_Cs A₀ G₀ J₀ i₀
  have hL := coe_field_eq_fibreSums_openTop A₀ G₀ J₀
  obtain ⟨H, rfl⟩ : ∃ f : M₀, f.1 = H := ⟨⟨H, hL.ge h1.1⟩, rfl⟩
  have H0 : H ≠ 0 := fun e => n (by
    rw [(q.1 l w.1).2.1 (h3 (by simp [e]))]
    simpa using congrFun (cocycle_sum_smul_and_form_sum (A := A) (ι := Empty) hp ⊤ ∅ 0 (l := 0) nofun).2 V)
  obtain ⟨-, _, -, -, pl⟩ := SurfaceActionWeightCriterion.curveGroupComparison_holds p X hp M₀ _ (gn_of_gq G₀)
  obtain ⟨_, _, _, -⟩ := gn_of_gq G₀
  have tL : A₀.t ∈ M₀ := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A₀.mp.ft hs.1)
  have d := (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1
  obtain ⟨P₀⟩ := exists_place (k := Qb p) (F := M₀)
  obtain ⟨τ, t1, t2⟩ := exists_simple_zeros_through_places (insert P₀ (dw (Qb p) (H * dx (Qb p) M₀ ⟨A₀.t, tL⟩)).support)
  have ht : Transcendental (Qb p) τ.1 := (transcendental_algebraMap_iff (algebraMap M₀ X.Ω).injective).2 fun a => (const_of_algebraic a).elim fun c e => by
    have := t1 P₀ (Finset.mem_insert_self _ _)
    rw [e, ord_const] at this
    omega
  let A₁ : Cu X Y₀.Q := ⟨τ, _, A₀.J, A₀.π, mp_of_stabilizers_mem nc ht ((finite_critical_values (k := Qb p) τ).insert 1) (Set.insert_nonempty _ _) (hL.le τ.2) fun W m s a b => by
    obtain ⟨P, hP⟩ := (pl W).1.1 m.1
    obtain ⟨y, y1, -, y2, -⟩ := i4_fin hP ht m.1 m.2.1
    have : ¬ 1 < ord P y := fun o => m.2.2 (.inr ⟨P, by rwa [show τ - algebraMap _ _ (X.ev W τ) = y from Subtype.ext y1.symm]⟩)
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 a
    exact J₀ ▸ ((pl W).2 P hP).2.2.2.2.2 y ((((pl W).2 P hP).2.1 y).2 (isUnif_of_ord P (by omega))) s (mem_Fx_insert_Cs_iff.2 ⟨by rw [y1, map_sub, a1, a2], a2⟩) b⟩
  obtain ⟨c, c0, hc⟩ := forms_independent_of_parameter_up_to_const (A := A₀) (A' := A₁) rfl rfl nc hL tL τ.2 tg₀
  have lw := lw_dx_div_mul_of_lw (A := A₀) (A' := A₁) rfl rfl nc hL tL τ.2 c h1
  refine ⟨A₁, rfl, rfl, fun W => ⟨l, _, w.1, lw, fun a a' m => ?_, hc _ _ (q.1 l w.1).1 h1 h2⟩⟩
  have v := pl_of_pm_homomorphismSpace m
  have n : W ∉ X.PP A₁.t A₁.Bᶜ := fun o => m.elim (fun e => o.2.2 e.1.2.2) fun e => e.2.1 o.2.1
  obtain ⟨P, hP⟩ := (pl W).1.1 v
  have d' := (dx_ne_zero_and_lw_iff_mem_ws (A := A₁) hp nc hL τ.2).1
  have c1 := (map_ne_zero (algebraMap (Qb p) M₀)).2 c0
  rw [← MulMemClass.coe_mul] at lw ⊢
  refine (rg_iff_ordw_eq_zero (A := A₁) hp nc hL τ.2 hP lw v n).2 ⟨mul_ne_zero (div_ne_zero (smul_ne_zero c0 d) d') H0, ?_⟩ a a' m
  rw [mul_right_comm, div_mul_cancel₀ _ d', Algebra.smul_def, mul_assoc, ordw_mul_eq_ord_add_ordw _ c1 (mul_ne_zero d H0), ord_const, zero_add, mul_comm]
  by_contra o
  have e := t1 P (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 o))
  have tW := (i4_mem hP τ).2 (by omega)
  refine n ⟨v, tW, ?_⟩
  rw [show X.ev W A₁.t = 0 from (ev_eq_zero_iff_valuation_lt_one v tW).2 ((i4_lt hP τ).2 (.inr e.ge))]
  rintro (o | ⟨R, o⟩)
  · exact zero_ne_one o
  · have := t2 R
    rw [map_zero, sub_zero] at o
    omega
end ProPGrothendieck.HyperbolicCurves
