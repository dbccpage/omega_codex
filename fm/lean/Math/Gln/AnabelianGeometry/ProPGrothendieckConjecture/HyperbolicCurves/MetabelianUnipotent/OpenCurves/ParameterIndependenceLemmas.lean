import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.BasePointFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Proportionality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.SumOfLocalTerms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Classical
theorem exists_function_simple_zeros_given_poles {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (Z : Finset (Place k F)) {P₀} (h₀ : P₀ ∈ Z) (C : Place k F → Prop) : ∃ τ : F, (∀ P ∈ Z, ord P τ = if C P then -1 else 1) ∧ ∀ P : Place k F, ord P τ ≤ 1 := by
  obtain ⟨a, ha⟩ := approx Z 0 fun P => if C P then -1 else 1
  obtain ⟨v, hv⟩ := approx (dv k a).support 0 fun P => if P ∈ Z then 1 else 0
  simp only [Pi.zero_apply, sub_zero, Finsupp.mem_support_iff, principal_divisor_apply_eq_ord] at ha hv
  have a0 := (ha P₀ h₀).1
  have n0 : ∀ P ∈ Z, ord P a ≠ 0 ∧ ord P a ≤ 1 := fun P m => by rw [(ha P m).2]; split_ifs <;> simp
  have v0 := (hv P₀ (n0 P₀ h₀).1).1
  obtain ⟨z, hz⟩ := (finite_critical_values (k := k) (a / v ^ 2)).infinite_compl.nonempty
  have lt : ∀ P : Place k F, ord P a < 2 * ord P v → ord P (a - z • v ^ 2) = ord P a := fun P l => by
    rw [sub_eq_add_neg]
    refine (ord_add_of_lt P a0 (or_iff_not_imp_left.2 fun n => ?_)).2
    rwa [ord_neg, ord_smul _ (by rintro rfl; simp at n), ord_pow]
  have e1 : ∀ P ∈ Z, ord P (a - z • v ^ 2) = ord P a := fun P m => by
    have := (hv P (n0 P m).1).2
    have := n0 P m
    rw [if_pos m] at *
    exact lt P (by omega)
  refine ⟨_, fun P m => (e1 P m).trans (ha P m).2, fun P => ?_⟩
  by_cases m : P ∈ Z
  · exact (e1 P m).le.trans (n0 P m).2
  by_cases c : 0 < ord P v
  · have : ord P a = 0 := by_contra fun n => by have := (hv P n).2; rw [if_neg m] at this; omega
    rw [lt P (by omega)]
    omega
  have := not_lt.1 (not_exists.1 hz P)
  rcases eq_or_ne (a / v ^ 2 - algebraMap k F z) 0 with o | o
  · rw [show a - z • v ^ 2 = 0 by rw [sub_eq_zero, div_eq_iff (pow_ne_zero _ v0)] at o; rw [o, Algebra.smul_def, sub_self], ord_zero]
    omega
  rw [show a - z • v ^ 2 = v ^ 2 * (a / v ^ 2 - algebraMap k F z) by rw [Algebra.smul_def]; field_simp, ord_mul _ (pow_ne_zero _ v0) o, ord_pow]
  omega
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} (hp : p ≠ 2)
theorem parameter_value_unique {t : X.Ω} {B V a a' w w'} (h : IsParameterWithDlog t B V a a') (k : IsParameterWithDlog t B V w w') : a' = w' := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨-, h, -, rfl⟩ <;> rcases k with ⟨k, rfl, rfl⟩ | ⟨-, k, -, rfl⟩
  exacts [rfl, (k h.2.1).elim, (h k.2.1).elim, rfl]
theorem notMem_unmarked_places_of_cusp {W} (h : A.IsCuspPlace W) : W ∉ X.PP A.t A.Bᶜ := fun w => let ⟨_, s, a, b, c⟩ := h; c (A.mp.ur W w s a b)
include hp
section
variable {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (hL : L = A.LayerFunctionSet ⊤) (tL : A.t ∈ L)
omit hp in
theorem differential_parameter_ne_zero : dx (Qb p) L ⟨A.t, tL⟩ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => A.mp.rc.1 (by
  rw [show A.t = algebraMap _ _ a from congrArg Subtype.val e]; exact isAlgebraic_algebraMap a)
include hL
theorem logForm_iff_orders {f : L} (f0 : f ≠ 0) : A.Lw ⊤ f ↔ ∀ (W : X.ValuationRings) (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → -1 ≤ formOrder₂ P (f * dx (Qb p) L ⟨A.t, tL⟩) ∧ (A.IsCuspPlace W ∨ 0 ≤ formOrder₂ P (f * dx (Qb p) L ⟨A.t, tL⟩)) := by
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp ⊤ := hL ▸ fx_LO_eq_co_sub hp ⊤
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  simp only [ordw_mul_eq_ord_add_ordw _ f0 (differential_parameter_ne_zero tL)]
  have ur := fun W P h => basePoints_aux (τ := ⟨A.t, tL⟩) (W := W) (P := P) h hp (fx ▸ co_rc0 A.mp ⊤)
  have k : ∀ (W : X.ValuationRings) (P : Place (Qb p) L) w w', W.comap (algebraMap L _) = P.1 → IsParameterWithDlog A.t A.B W w w' → (w' * f ∈ W ↔ -1 ≤ ord P f + formOrder₂ P (dx (Qb p) L ⟨A.t, tL⟩)) ∧ (W.valuation (w' * f) < 1 ↔ 0 ≤ ord P f + formOrder₂ P (dx (Qb p) L ⟨A.t, tL⟩)) :=
    fun W P w w' h m => by
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (τ := ⟨A.t, tL⟩) h A.mp.rc.1 m
    rw [← IntermediateField.coe_mul, i4_mem h, i4_lt h, or_iff_right (mul_ne_zero u0 f0), ord_mul P u0 f0]
    omega
  refine ⟨fun l W P h => ?_, fun l => ⟨hL.le f.2, fun W => ?_, fun W w w' m => ?_⟩⟩
  · have v := (pl_iff_exists_place_comap_eq₂ (L := L) W).2 ⟨P, h⟩
    by_cases c : W ∈ X.PP A.t A.Bᶜ
    · have := (i4_mem h f).1 (l.2.1 ⟨W, c⟩)
      rw [ur W P h c]
      exact ⟨by omega, .inr (by omega)⟩
    obtain ⟨w, w', m⟩ : ∃ w w', IsParameterWithDlog A.t A.B W w w' := by
      by_cases m : A.t ∈ W
      · exact ⟨_, _, .inl ⟨⟨v, m, not_not.1 fun n => c ⟨v, m, n⟩⟩, rfl, rfl⟩⟩
      · exact ⟨_, _, .inr ⟨v, m, rfl, rfl⟩⟩
    rw [← (k W P w w' h m).1, ← (k W P w w' h m).2]
    exact l.2.2 W w w' m
  · obtain ⟨P, h⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W.1).1 W.2.1
    have := (l W P h).2.resolve_left fun c => notMem_unmarked_places_of_cusp c W.2
    rwa [ur W P h W.2, add_zero, ← i4_mem h] at this
  · obtain ⟨P, h⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W).1 (pl_of_pm_homomorphismSpace m)
    rw [(k W P w w' h m).1, (k W P w w' h m).2]
    exact l W P h
omit hp in
theorem regular_nonvanishing_of_order_eq_zero {W : X.ValuationRings} {P : Place (Qb p) L} (h : W.comap (algebraMap L _) = P.1) (c : ¬ A.IsCuspPlace W) {f : L} (f0 : f ≠ 0) (b : formOrder₂ P (f * dx (Qb p) L ⟨A.t, tL⟩) = 0) : A.IsRegularAtPlace ⊤ f W := fun w w' m => by
  obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (τ := ⟨A.t, tL⟩) h A.mp.rc.1 m
  rw [ordw_mul_eq_ord_add_ordw _ f0 (differential_parameter_ne_zero tL)] at b
  have e := ord_mul P u0 f0
  rw [← IntermediateField.coe_mul]
  refine .inr ⟨c, hL.le (u * f).2, (i4_lt h _).2 (.inr (by omega)), fun z m q => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z' : L, z'.1 = z := ⟨⟨z, hL.ge m⟩, rfl⟩
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  have := ((i4_lt h _).1 q).resolve_left z0
  rw [i4_le h z0 (mul_ne_zero u0 f0)]
  omega
end
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_logForm_of_weight_one (tg : A.IsProPGroupOfCurve₂) {m} (w : A.HasWeight₂ ⊤ 1 m) : ∃ H, A.Lw ⊤ H ∧ ∀ V, A.bz 1 m V = X.ev V H := by
  obtain ⟨n, l, g, -, sp, h, rt, -⟩ := exists_weight_one_basis_lifting_forms A hp tg
  obtain ⟨b, rfl⟩ := rt m w
  exact ⟨_, (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, rfl⟩), (wv_sum_smul_and_bz_eq_ev hp h b).2⟩
omit [T2Space Q] in
theorem class_eq_zero_on_inertia_of_no_pole {m} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) {H} (l : A.Lw ⊤ H) (e : ∀ V, A.bz 1 m V = X.ev V H) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) (n : ∀ w w', IsParameterWithDlog A.t A.B W w w' → X.ev W (w' * H) = 0) {s} (a : s ∈ A.J) (b : s • W = W) : m (A.π s) = 0 :=
  eq_zero_on_inertia_of_no_pole hp (l := m ∘ A.π) (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ z) (fun _ o => A.mp.ft o.1) A.mp.ne ⟨l.1, fun V o => l.2.1 ⟨V, o⟩, fun V w w' o => (l.2.2 V w w' o).1⟩ (fun V o => e ⟨V, o⟩) v
    (fun w w' o => (ev_eq_zero_iff_valuation_lt_one v (l.2.2 W w w' o).1).1 (n w w' o)) ⟨a, trivial⟩ b
end ProPGrothendieck.HyperbolicCurves
