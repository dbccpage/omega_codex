import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Main
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.BasePoints.HyperplaneOfForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PairingWithVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedPlaces

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem regular_forms_not_glue_three_places {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (g : 2 ≤ gen k F) (P : Place k F) (s : Finset (Place k F)) (c : s.card = 3) (h : ∀ ω : F, ω ≠ 0 → (∀ R : Place k F, 0 ≤ formOrder₂ R ω) → 1 ≤ formOrder₂ P ω → ∀ R ∈ s, 1 ≤ formOrder₂ R ω) : False := by
  classical
  obtain ⟨D, d, e⟩ : ∃ D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F, deg D = s.card ∧ ∀ R, D R = if R ∈ s then 1 else 0 :=
    ⟨_, deg_sum_single_one_eq_card s id, fun R => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]⟩
  have a : dm k (WW (Finsupp.single P 1)) ≤ dm k (WW D) := by
    have := finiteDimensional_WS D
    rw [dm_WW_eq_finrank_WS, dm_WW_eq_finrank_WS]
    refine Submodule.finrank_mono fun ω m => ?_
    rw [mem_formSubspaceOfDivisor_iff, or_iff_not_imp_left] at m ⊢
    intro o R
    have n : ∀ R : Place k F, 0 ≤ formOrder₂ R ω := fun R => le_trans (by rw [Finsupp.single_apply]; split_ifs <;> simp) (m o R)
    rw [e]
    split_ifs with i
    exacts [h ω o n (by simpa using m o P) R i, n R]
  have b := (sep (show 1 ≤ gen k F by omega)).1 P
  have r := riemann_roch₂ D
  have := cliffordInequality_holds₃ D (by omega) (by omega)
  omega
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem false_of_valuation_lt_one_of_no_cusps {Y : ClosedProPSurfaceGroup p} {A : HyperbolicCurves.Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) {O : Subgroup Y.Q} [O.Normal] {h} {x : Ix h → Y.Q} (sy : Y.IsSurfaceSystemOf O x) (K : OpenSubgroup Y.Q) (le : K.toSubgroup ≤ O) {s} (sJ : s ∈ A.J) (s1 : A.π s ∉ K)
    (s2 : A.π (s * s) ∉ K) {V : X.ValuationRings} (v : V ∈ X.PP A.t {0}) (un : ∀ f ∈ A.LayerFunctionSet K.toSubgroup, f ≠ 0 → ∃ n : ℤ, V.valuation f = V.valuation A.t ^ n)
    (va : ∀ G, A.Lw K.toSubgroup G → V.valuation G < 1 → V.valuation (s G) < 1 ∧ V.valuation ((s * s) G) < 1) : False := by
  classical
  have hp := Y.odd
  obtain ⟨h2, mc⟩ := sy.2.elim fun _ k => And.intro k.2.1 (exists_layer_field_genus_of_isProPSurfaceGroup tg nc sy.1 k.2)
  obtain ⟨L, hL, g, gn⟩ : ∃ L : IntermediateField (Qb p) X.Ω, L = A.LayerFunctionSet K.toSubgroup ∧ ∃ g, IsFunctionFieldOfGenus (Qb p) L g := by
    obtain ⟨M, C, k, G, hJ, hI⟩ := tg
    have := G.1.2.2.2.1
    obtain ⟨L, -, cL, -, -, eL⟩ := mk_fld hJ hI G K.isOpen
    exact ⟨L, eL, exists_genus_of_curve cL⟩
  have g2 : 2 ≤ g := by
    obtain ⟨d, G, li, a, b, -⟩ := exists_basis_eigenforms_dim_eq_genus_or_pred hp nc ⟨O, sy.1⟩ mc (η := 1) rfl (M := 0) (by simp) one_ne_zero (by simp)
    obtain ⟨d', G', li', a', b', -⟩ := exists_basis_eigenforms_dim_eq_genus_or_pred hp nc K ⟨L, hL, gn⟩ (η := 1) rfl (M := 0) (by simp) one_ne_zero (by simp)
    have := FiniteDimensional.span_of_finite (Qb p) (Set.finite_range G')
    have := Submodule.finrank_mono (fun f m => (a' f).1 (((a f).2 m).imp_left fun o s i => o s ⟨i.1, le i.2⟩) : Submodule.span (Qb p) (Set.range G) ≤ Submodule.span (Qb p) (Set.range G'))
    rw [finrank_span_eq_card li, finrank_span_eq_card li', Fintype.card_fin, Fintype.card_fin, b fun _ _ => rfl, b' fun _ _ => rfl] at this
    omega
  have e : X.PointwiseFixingSubgroup L = co_sub A.mp K.toSubgroup := hL ▸ fx_LO_eq_co_sub hp K
  have hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup := fun s => e ▸ Iff.rfl
  have rc : IsUnramifiedContinuousRep X A.t A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := e ▸ co_rc0 A.mp K
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ A.mp.rc.1
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have fr : ∀ g ∈ A.J, A.π g ∉ K → ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → pl W ≠ pl (g⁻¹ • W) := fun g m n W v k => by
    obtain ⟨u, u1, u2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := L) W (g⁻¹ • W)).1 (by rw [hpl _ v, hpl _ (Pl_smul_valuationSubring v _), k])
    have : A.π (g * u) = 1 := by_contra fun c => nc _ ⟨v, _, mul_mem m ((hJ u).1 u1).1, by rw [mul_smul, u2, smul_inv_smul], c⟩
    rw [A.mp.mul _ m _ ((hJ u).1 u1).1] at this
    exact n (eq_inv_of_mul_eq_one_left this ▸ inv_mem ((hJ u).1 u1).2)
  have ur : ∀ W : A.P, formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W => basePoints_aux (hpl _ W.2.1) hp (hτ ▸ rc) (by rw [hτ]; exact W.2)
  have dv : ∀ ω : L, ω ≠ 0 → ∀ R : Place (Qb p) L, formOrder₂ R ω = ord R (ω / dx (Qb p) L τ) + formOrder₂ R (dx (Qb p) L τ) := fun ω o R => by
    rw [← ordw_mul_eq_ord_add_ordw R (div_ne_zero o hd) hd, div_mul_cancel₀ _ hd]
  have lw : ∀ f : L, f ≠ 0 → (∀ R : Place (Qb p) L, 0 ≤ ord R f + formOrder₂ R (dx (Qb p) L τ)) → A.Lw K.toSubgroup f := fun f f0 m => by
    refine ⟨hL.le f.2, fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0]
    exact ⟨by omega, .inr (.inr (by omega))⟩
  refine regular_forms_not_glue_three_places g2 (pl V) {pl V, pl (s⁻¹ • V), pl ((s * s)⁻¹ • V)} (Finset.card_eq_three.2 ⟨_, _, _, fr s sJ s1 V v.1, fr _ (mul_mem sJ sJ) s2 V v.1,
    by simpa [mul_smul] using fr s sJ s1 _ (Pl_smul_valuationSubring v.1 s⁻¹), rfl⟩) fun ω o m z => ?_
  have o' := div_ne_zero o hd
  have k : ∀ g ∈ A.J, V.valuation (g (ω / dx (Qb p) L τ).1) < 1 → 1 ≤ formOrder₂ (pl (g⁻¹ • V)) ω := fun g i l => by
    have w := Pl_smul_valuationSubring v.1 g⁻¹
    rw [← smul_inv_smul g V, valuation_smul_apply_lt_one_iff, i4_lt (hpl _ w), or_iff_right o'] at l
    obtain ⟨u, -, -, a, b⟩ := i4_fin (hpl _ w) ht' w (hτ ▸ (smul_mem_PP_of_mem_Fx_insert_Cs (mem_fixing_coordinate_and_constants (inv_mem i)) v).2.1)
    rw [dv ω o]
    omega
  obtain ⟨a, b⟩ := va _ (lw _ o' fun R => dv ω o R ▸ m R) (by
    obtain ⟨u, u1, u0, a, b⟩ := i4_fin (hpl _ v.1) ht' v.1 (hτ ▸ v.2.1)
    rw [hτ, show X.ev V A.t = 0 from v.2.2, map_zero, sub_zero] at u1
    obtain ⟨f, f0, f1⟩ := exists_ord_eq (pl V) 1
    obtain ⟨n, c⟩ := un f (hL.le f.2) (by simpa using f0)
    have t1 := (i4_lt (hpl _ v.1) u).2 (.inr a)
    have t0 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 (show u.1 ≠ 0 by simpa using u0))
    have f2 := (i4_lt (hpl _ v.1) f).2 (.inr f1.ge)
    rw [← u1] at c
    rw [c, zpow_lt_one_iff_right_of_lt_one₀ t0 t1] at f2
    have := (i4_le (hpl _ v.1) f0 u0).1 (c.trans_le ((zpow_le_zpow_right_of_le_one₀ t0 t1.le f2).trans_eq (by simp)))
    rw [dv ω o] at z
    exact (i4_lt (hpl _ v.1) _).2 (.inr (by omega)))
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro _ (rfl | rfl | rfl)
  exacts [z, k s sJ a, k _ (mul_mem sJ sJ) b]
theorem exists_coordinate_of_transcendental (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] (A : HyperbolicCurves.Cu X Q) (nc : ∀ V, ¬ A.IsCuspPlace V) {D : CurveWithCusps X} (j : A.J = D.J) {t : X.Ω} (ht : Transcendental (Qb p) t) (l : D.J ≤ X.PointwiseFixingSubgroup {t}) :
    ∃ B, 0 ∈ B ∧ IsUnramifiedContinuousMap X t B A.J A.π := by
  obtain ⟨S, f, e, -⟩ := D.lv
  have ev := ((eventually_all_finite f).2 fun f _ => eventually_cofinite_stabilizer_fixes₂ ev_holds₂ hp ht f).and (eventually_cofinite_ne 0)
  exact ⟨_, fun a => a.2 rfl, ⟨ht, ev, A.mp.rc.2.2.1, rfl, fun _ _ _ _ => (mul_one _).symm, A.mp.rc.2.2.2.2.2.1, fun V v s a b => ⟨(j.trans e).ge (mem_Fx_iff_forall_apply_eq.2 fun f l =>
    l.elim (fun l => (not_not.1 v.2.2).1 f l V ⟨v.1, v.2.1, rfl⟩ s a b) fun l => mem_Fx_iff_forall_apply_eq.1 a f (.inr l)), rfl⟩⟩, j ▸ l, ⟨0, fun a => a.2 rfl⟩, A.mp.mul, A.mp.con, fun V v s m b => by_contra fun n => nc V ⟨v.1, s, m, b, n⟩⟩
theorem norm_series_sub_linear_term_le {φ : ℕ → ℂ_[p]} {r : ℝ} (r0 : 0 < r) (h : Bd φ r) {z : ℂ_[p]} (l : ‖z‖ < r) : ‖ser (th φ) z - φ 1 * z‖ ≤ (‖z‖ / r) ^ 2 := by
  have x1 := (div_lt_one r0).2 l
  have x0 : 0 ≤ ‖z‖ / r := by positivity
  have b : ∀ k, ‖th φ k * z ^ k‖ ≤ (‖z‖ / r) ^ k := fun k => by
    have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (NeZero.pos p)
    rw [th, norm_mul, norm_mul, norm_pow, div_pow, le_div_iff₀ (pow_pos r0 k), mul_right_comm, mul_assoc ‖(k : ℂ_[p])‖]
    refine mul_le_of_le_one_left (by positivity) (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ k) (by positivity) (le_trans ?_ (h.2 k)))
    gcongr
    exact le_mul_of_one_le_left r0.le p1
  rw [ser, ← (Summable.of_norm_bounded (summable_geometric_of_lt_one x0 x1) b).sum_add_tsum_nat_add 2, sub_eq_iff_eq_add'.2 (congrArg (· + _) (by simp [Finset.sum_range_succ, th]))]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (b _).trans (pow_le_pow_of_le_one x0 x1.le (by omega))
variable {D : CurveWithCusps X} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p} {B : Set (Qb p)}
variable (t b V ρ B) in
def nbF : Filter (X.PP t Bᶜ) := comap (fun W => X.ev W t) (𝓝 0) ⊓ 𝓟 {W | W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b}
theorem eventually_mem_sheet_of_eventually_nhds_zero {P : Qb p → Prop} (h : ∀ᶠ z in 𝓝 0, P z) : ∀ᶠ W : X.PP t Bᶜ in nbF t b V ρ B, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ P (X.ev W t) :=
  Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (preimage_mem_comap h))
theorem eventually_norm_lt_norm_of_ne_zero (a : Qb p) : ∀ᶠ z : Qb p in 𝓝 0, a ≠ 0 → ‖z‖ < ‖a‖ := eventually_imp_distrib_left.2 fun o => (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using o)
theorem exists_valuation_eq_zpow_pos_of_tendsto_zero (sw : SheetWeierstrassFactorization) (p2 : p ≠ 2) (s : D.IsDiscSheet₂ t V ρ b) (f : B.Finite) (b0 : 0 ∈ B) {y : X.Ω} (m : ∀ s ∈ D.J, s y = y) (y0 : y ≠ 0) :
    ∃ n : ℤ, V.valuation y = V.valuation t ^ n ∧ (Tendsto (fun W : X.PP t Bᶜ => ‖X.ev W y‖) (nbF t b V ρ B) (𝓝 0) → 0 < n) := by
  classical
  obtain ⟨s1, s2, s3, s4, -⟩ := s
  obtain ⟨c, n, u, e, -, k⟩ := (sw p X p2 D.J ⟨t, b, y, V, ρ⟩ s1 (l1_le s2) (go_geo D).2 s4 m).1 y0
  dsimp only at e
  have c0 : c ≠ 0 := fun o => y0 (by simp [e, o])
  replace k : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, u ∈ W ∧ ‖X.ev W u‖ = 1 := fun W w => ⟨(k W w).1, by
    simpa [(k W w).2.1.le] using norm_sub_eq_max_of_norm_ne_norm (z := X.ev W u - 1) (a := -1) (by simpa using (k W w).2.1.ne)⟩
  have v := s4.2.1
  refine ⟨n 0, ?_, fun h => not_le.1 fun n0 => ?_⟩
  · rw [e, map_mul, map_mul, valuation_c_eq_one v.1.1 c0, (valuation_eq_one_iff_mem_and_ev_ne_zero v.1.1).2 ⟨(k V v).1, norm_ne_zero_iff.1 ((k V v).2 ▸ one_ne_zero)⟩, valuation_prod_sub_const_zpow₂ v.1.1 v.1.2.1 n (fun j => j) rfl, s3]
    simp
  have : (nbF t b V ρ B).NeBot := inf_principal_neBot_iff.2 fun U i => by
    obtain ⟨T, i, j⟩ := mem_comap.1 i
    obtain ⟨z, ⟨⟨z1, z2⟩, z3⟩, z0⟩ := (((((eventually_norm_lt_norm_of_ne_zero ρ).and ((eventually_all_finite f).2 fun a _ => eventually_norm_lt_norm_of_ne_zero a)).and i).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    obtain ⟨W, w, rfl⟩ := (s4.2.2.2.1 z (by simpa [s3] using (z1 s4.1).le)).2.1
    exact ⟨⟨W, w.1.1, w.1.2.1, fun o => (z2 _ o z0).false⟩, j z3, w⟩
  refine (ge_of_tendsto (b := ‖c‖ * ∏ a ∈ n.support, if a = 0 then 1 else ‖a‖ ^ n a) h ((eventually_mem_sheet_of_eventually_nhds_zero ((eventually_norm_lt_norm_of_ne_zero 1).and ((eventually_all_finset n.support).2 fun a _ => eventually_norm_lt_norm_of_ne_zero a))).mono fun W ⟨w, z1, z2⟩ => ?_)).not_gt
    (mul_pos (norm_pos_iff.2 c0) (Finset.prod_pos fun a _ => by split_ifs <;> positivity))
  have z0 : X.ev W t ≠ 0 := fun o => W.2.2.2 (o ▸ b0)
  have q : ∀ a ∈ n.support, (t - X.c a) ^ n a ∈ W.1 ∧ X.ev W ((t - X.c a) ^ n a) = (X.ev W t - a) ^ n a := fun a i => by
    have := place_ev_sub w.1.1 w.1.2.1 (c_mem_valuationSubring w.1.1 a)
    rw [placeValue_const w.1.1] at this
    exact this ▸ zpow_mem_and_ev_zpow w.1.1 (sub_mem w.1.2.1 (c_mem_valuationSubring w.1.1 a)) (by rw [this, sub_ne_zero]; exact fun o => (z2 a i (o ▸ z0)).ne (congrArg _ o)) _
  have g := prod_mem fun a i => (q a i).1
  rw [e, Finsupp.prod, place_ev_mul w.1.1 (mul_mem (c_mem_valuationSubring w.1.1 _) g) (k _ w).1, place_ev_c_mul w.1.1 _ g, place_ev_prod w.1.1 _ _ fun a i => (q a i).1, norm_mul, (k _ w).2, mul_one, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun a _ => by split_ifs <;> positivity) fun a i => ?_) (norm_nonneg _)
  rw [(q a i).2, norm_zpow]
  split_ifs with o
  · rw [o, sub_zero]
    exact one_le_zpow_of_nonpos₀ (norm_pos_iff.2 z0) (by simpa using (z1 one_ne_zero).le) n0
  · rw [norm_sub_eq_max_of_norm_ne_norm (z2 a i o).ne, max_eq_right (z2 a i o).le]
end ProPGrothendieck.CurvesOverTowers
