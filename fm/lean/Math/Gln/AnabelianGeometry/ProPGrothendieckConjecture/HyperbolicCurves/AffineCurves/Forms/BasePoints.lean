import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacyCriterion

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem i4_jump {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {d : F} (hd : d ≠ 0) (E : Dv k F) (P : Place k F) (h : deg E < -1) :
    ∃ f : F, f ≠ 0 ∧ (∀ R, E R ≤ ord R f + formOrder₂ R d) ∧ ord P f + formOrder₂ P d = E P := by
  classical
  have e : deg (E + Finsupp.single P 1) = deg E + 1 := by rw [deg_add, deg_single]
  have a := riemann_roch₂ E
  have b := riemann_roch₂ (E + Finsupp.single P 1)
  rw [dim_riemannRoch_eq_zero_of_deg_neg (by omega), dm_WW_eq_finrank_WS] at a b
  have := finiteDimensional_WS (E + Finsupp.single P 1)
  obtain ⟨ω, m, n⟩ := SetLike.not_le_iff_exists.1 fun l : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor E ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (E + Finsupp.single P 1) => by
    have := Submodule.finrank_mono l
    omega
  rw [mem_formSubspaceOfDivisor_iff] at m n
  push Not at n
  obtain ⟨o, R, r⟩ := n
  have m := m.resolve_left o
  have q : ∀ R : Place k F, formOrder₂ R ω = ord R (ω / d) + formOrder₂ R d := fun R => by rw [← ordw_mul_eq_ord_add_ordw R (div_ne_zero o hd) hd, div_mul_cancel₀ _ hd]
  refine ⟨ω / d, div_ne_zero o hd, fun R => q R ▸ m R, ?_⟩
  have := m R
  rw [Finsupp.add_apply, Finsupp.single_apply] at r
  split_ifs at r with c
  · subst c
    rw [← q]
    omega
  · omega
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) L] {P : Place (Qb p) L} {W : X.ValuationRings} (h : W.comap (algebraMap L _) = P.1)
include h
theorem i4_mem (x : L) : x.1 ∈ W ↔ 0 ≤ ord P x := by rw [← mem_iff_ord, ← h]; rfl
theorem i4_lt (x : L) : W.valuation x.1 < 1 ↔ x = 0 ∨ 1 ≤ ord P x := by
  rw [Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, ← IntermediateField.coe_inv, i4_mem h, ord_inv, ZeroMemClass.coe_eq_zero]
  exact or_congr_right (by omega)
theorem i4_le {x y : L} (a : x ≠ 0) (b : y ≠ 0) : W.valuation x.1 ≤ W.valuation y.1 ↔ ord P y ≤ ord P x := by
  rw [← div_le_one₀ (zero_lt_iff.2 (by simpa using b)), ← map_div₀, W.valuation_le_one_iff, ← IntermediateField.coe_div, i4_mem h, ord_div P a b, sub_nonneg]
variable {τ : L} (ht : Transcendental (Qb p) τ.1)
include ht
theorem i4_fin (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : τ.1 ∈ W) : ∃ u : L, u.1 = τ.1 - X.c (X.ev W τ) ∧ u ≠ 0 ∧ 1 ≤ ord P u ∧ formOrder₂ P (dx (Qb p) L τ) = ord P u - 1 := by
  have n : τ - algebraMap (Qb p) L (X.ev W τ) ≠ 0 := fun e => sub_const_ne_zero_of_transcendental₂ ht _ (congrArg Subtype.val e)
  have o := ((i4_lt h _).1 (show W.valuation (τ - algebraMap (Qb p) L (X.ev W τ)).1 < 1 from valuation_sub_placeValue_lt_one v m)).resolve_left n
  refine ⟨_, rfl, n, o, ?_⟩
  rw [← (ordw_dx_eq_ord_sub_one P (by omega)).2]
  simp
theorem exists_ord_differential_eq_ord_sub_one {B w w'} (m : IsParameterWithDlog τ.1 B W w w') : ∃ u : L, u.1 = w' ∧ u ≠ 0 ∧ formOrder₂ P (dx (Qb p) L τ) = ord P u - 1 := by
  rcases m with ⟨m, rfl, rfl⟩ | ⟨-, m, -, rfl⟩
  · obtain ⟨u, a, b, -, c⟩ := i4_fin h ht m.1 m.2.1
    exact ⟨u, a, b, c⟩
  · rw [i4_mem h] at m
    refine ⟨-τ, rfl, fun e => m (by rw [neg_eq_zero.1 e, ord_zero]), ?_⟩
    rw [ord_neg, (ordw_dx_eq_ord_sub_one P (by omega)).2]
omit ht in
theorem basePoints_aux (hp : p ≠ 2) {B} (rc : IsUnramifiedContinuousRep X τ.1 B (X.PointwiseFixingSubgroup L) (n := 0) 1) (m : W ∈ X.PP τ.1 Bᶜ) : formOrder₂ P (dx (Qb p) L τ) = 0 := by
  obtain ⟨u, a, b, c, d⟩ := i4_fin h rc.1 m.1 m.2.1
  obtain ⟨f, f0, f1⟩ := exists_ord_eq P 1
  have := valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp rc (Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 τ.2)) m (fun s k => mem_Fx_iff_forall_apply_eq.1 k _ f.2) ((i4_lt h f).2 (.inr f1.ge))
  rw [← a, i4_le h f0 b] at this
  omega
end ProPGrothendieck.HyperbolicCurves
