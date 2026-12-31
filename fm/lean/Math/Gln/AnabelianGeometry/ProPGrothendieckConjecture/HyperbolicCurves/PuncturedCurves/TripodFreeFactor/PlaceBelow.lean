import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.PlaceAvoidance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField ProPGrothendieck.SenTheoryCharts
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem exists_ord_eq_of_two_genus_sub_one_le_deg (D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F) (P : Place k F) (d : 2 * (gen k F : ℤ) - 1 ≤ deg D) : ∃ r : F, r ≠ 0 ∧ ord P r = -D P - 1 ∧ ∀ Q, Q ≠ P → -D Q ≤ ord Q r := by
  classical
  have d' : deg (D + Finsupp.single P 1) = deg D + 1 := by rw [deg_add, deg_single]
  have a := (riemann_roch_of_large_deg d).2
  have b := (riemann_roch_of_large_deg (D := D + Finsupp.single P 1) (by omega)).2
  have := riemannRochSpace_finiteDimensional D
  obtain ⟨r, m, o⟩ := SetLike.not_le_iff_exists.1 fun l : RiemannRochSubspace₄ (D + Finsupp.single P 1) ≤ RiemannRochSubspace₄ D => by
    have := Submodule.finrank_mono l
    rw [dim_eq_finrank_riemannRochSpace] at a b
    omega
  rw [mem_riemannRochSpace_iff₆] at m o
  push Not at o
  obtain ⟨r0, R, o⟩ := o
  have m := m.resolve_left r0
  simp only [Finsupp.add_apply, Finsupp.single_apply] at m o
  exact ⟨r, r0, by have := m R; grind, fun Q h => by have := m Q; grind⟩
theorem exists_function_with_one_zero (P : Place k F) {S : Set (Place k F)} (fS : S.Finite) : ∃ (x u : F) (n : ℕ) (B : Finset k), 0 ∈ B ∧ x ≠ 0 ∧ n ≠ 0 ∧ IsUnif P u ∧ P.1.valuation x = P.1.valuation u ^ n ∧
    (∀ Q : Place k F, Q.1.valuation x < 1 ↔ Q = P) ∧ (∀ Q : Place k F, ∀ c ∉ B, Q.1.valuation (x - algebraMap k F c) < 1 → Q ∉ S ∧ IsUnif Q (x - algebraMap k F c)) ∧
    ∀ Q₁ Q₂ : Place k F, Q₁ ≠ P → Q₂ ≠ P → Q₁ ≠ Q₂ → ∃ f : F, (∀ Q : Place k F, Q ≠ P → f ∈ Q.1) ∧ Q₁.1.valuation f < 1 ∧ ¬ Q₂.1.valuation f < 1 := by
  classical
  obtain ⟨r, r0, r1, r2⟩ := exists_ord_eq_of_two_genus_sub_one_le_deg (Finsupp.single P (2 * gen k F)) P (by rw [deg_single]; omega)
  obtain ⟨u, hu⟩ := exists_isUnif_thm P
  have x1 : ord P r⁻¹ = (2 * gen k F + 1 : ℕ) := by rw [ord_inv, r1]; simp; ring
  have fB : {c | ∃ Q ∈ S ∪ Function.support fun V : Place k F => formOrder₂ V (dx k F r⁻¹), Q.1.valuation (r⁻¹ - algebraMap k F c) < 1}.Finite :=
    ((fS.union (finite_support_ordw _)).biUnion fun Q _ => Set.Subsingleton.finite (s := {c | Q.1.valuation (r⁻¹ - algebraMap k F c) < 1}) fun c u c' u' => by
      have := Q.1.valuation.map_sub_lt u' u
      rw [sub_sub_sub_cancel_left, ← map_sub, val_lt_one_iff, ord_const, map_eq_zero, sub_eq_zero] at this
      exact this.resolve_right (by omega)).subset fun c ⟨Q, a, b⟩ => Set.mem_biUnion a b
  refine ⟨r⁻¹, u, 2 * gen k F + 1, insert 0 fB.toFinset, by simp, inv_ne_zero r0, by omega, hu, by rw [ord_spec P hu (inv_ne_zero r0), x1, zpow_natCast],
    fun Q => ?_, fun Q c n l => ?_, fun Q₁ Q₂ a b c => ?_⟩
  · rw [val_lt_one_iff, or_iff_right (inv_ne_zero r0)]
    refine ⟨fun h => by_contra fun n => ?_, fun e => by rw [e, x1]; omega⟩
    have := r2 Q n
    rw [Finsupp.single_eq_of_ne n] at this
    rw [ord_inv] at h
    omega
  · have q : Q ∉ S ∪ Function.support fun V : Place k F => formOrder₂ V (dx k F r⁻¹) := fun h => n (by simpa using .inr ⟨Q, by simpa using h, l⟩)
    rw [Set.mem_union, not_or, Function.notMem_support] at q
    have l := ((val_lt_one_iff ..).1 l).resolve_left fun e => by
      rw [sub_eq_zero.1 e, ord_const] at x1
      omega
    have := (ordw_dx_eq_ord_sub_one Q (f := r⁻¹ - algebraMap k F c) (by omega)).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero, q.2] at this
    exact ⟨q.1, isUnif_of_ord Q (by omega)⟩
  obtain ⟨f, f0, f1, f2⟩ := exists_ord_eq_of_two_genus_sub_one_le_deg (Finsupp.single P (2 * gen k F + 1 : ℤ) - Finsupp.single Q₁ 1 - Finsupp.single Q₂ 1) Q₂ (by simp only [deg_sub, deg_single]; omega)
  simp only [Finsupp.sub_apply, Finsupp.single_apply] at f1 f2
  simp only [val_lt_one_iff, mem_iff_ord]
  exact ⟨f, fun Q h => by have := f2 Q; grind, .inr (by have := f2 Q₁; grind), by grind⟩
end
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {L : IntermediateField k Ω}
theorem comap_valuation_lt_one_iff₃ (V : ValuationSubring Ω) (f : L) : (V.comap (algebraMap L Ω)).valuation f < 1 ↔ V.valuation f < 1 := by
  simp [valuation_lt_one_iff_eq_zero_or_inv_notMem₃]
theorem valuation_le_of_comap_valuation_le (V : ValuationSubring Ω) {f g : L} (h : (V.comap (algebraMap L Ω)).valuation f ≤ (V.comap (algebraMap L Ω)).valuation g) : V.valuation f ≤ V.valuation g := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff ..).1 h
  exact (V.valuation_le_iff ..).2 ⟨⟨c.1, c.2⟩, rfl⟩
theorem fixes_field_of_fixes_parameter (g : isRationalPlace k W) {P : Place k L} (e : W.comap (algebraMap L Ω) = P.1) {π : L} (h : IsUnif P π) (s : Ω →+* Ω) (s1 : ∀ a, s (algebraMap k Ω a) = algebraMap k Ω a)
    (s2 : s π = π) (s3 : ∀ x ∈ L, x ∈ W → s x ∈ W) : ∀ x ∈ L, s x = x := by
  rw [IsUnif, ← e] at h
  obtain ⟨π, a⟩ := π
  have b : π ≠ 0 := fun o => h.1 (Subtype.ext o)
  have c : W.valuation π < 1 := (comap_valuation_lt_one_iff₃ ..).1 h.2.1
  have d : ∀ f ∈ L, W.valuation f < 1 → W.valuation f ≤ W.valuation π := fun f m l => valuation_le_of_comap_valuation_le W (h.2.2 ⟨f, m⟩ ((comap_valuation_lt_one_iff₃ ..).2 l))
  replace s2 : s π = π := s2
  have vp : 0 < W.valuation π := (Valuation.pos_iff _).2 b
  have A : ∀ n, ∀ x ∈ L, x ∈ W → W.valuation (s x - x) ≤ W.valuation π ^ n := fun n => by
    induction n with
    | zero => exact fun x u m => by simpa using sub_mem (s3 x u m) m
    | succ n ih =>
      intro x u m
      obtain ⟨z, hz⟩ := g.hr x m
      have w := sub_mem u (L.algebraMap_mem z)
      have := ih _ (div_mem w a) ((W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (d _ w hz) zero_le))
      rw [map_div₀, map_sub s, s1, s2, ← sub_div, sub_sub_sub_cancel_right, map_div₀, div_le_iff₀ vp] at this
      rwa [pow_succ]
  have B : ∀ x ∈ L, x ∈ W → s x = x := fun x u m => by_contra fun o => by
    obtain ⟨n, e⟩ := exists_valuation_pow_le_of_isRationalPlace g b c (sub_ne_zero.2 o)
    exact (e.trans (A (n + 1) x u m)).not_gt (pow_lt_pow_right_of_lt_one₀ vp c n.lt_succ_self)
  exact fun x u => (W.mem_or_inv_mem x).elim (B x u) fun m => by simpa using B _ (inv_mem u) m
end
section
open ProPGrothendieck.CurvesBelowTowersStatements
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
theorem exists_finset_algebraic_mem_closure {z : Ω} (m : z ∈ GeometricFunctionField L) : ∃ S : Finset Ω, (∀ a ∈ S, IsAlgebraic K a) ∧ z ∈ Subfield.closure ((L : Set Ω) ∪ S) := by
  classical
  have u : ∀ {S T : Finset Ω} {z}, S ⊆ T → z ∈ Subfield.closure ((L : Set Ω) ∪ S) → z ∈ Subfield.closure ((L : Set Ω) ∪ T) := fun h o =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Finset.coe_subset.2 h)) o
  induction m using adjoin_induction with
  | mem x h => exact ⟨∅, by simp, Subfield.subset_closure (.inl h)⟩
  | algebraMap c => exact ⟨{c.1}, by simpa using mem_algebraicClosure_iff.1 c.2, Subfield.subset_closure (.inr (by simp))⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, a⟩ := a
    obtain ⟨T, t, b⟩ := b
    exact ⟨S ∪ T, fun z h => (Finset.mem_union.1 h).elim (s z) (t z), add_mem (u Finset.subset_union_left a) (u Finset.subset_union_right b)⟩
  | inv x _ a => exact a.imp fun S s => ⟨s.1, inv_mem s.2⟩
  | mul x y _ _ a b =>
    obtain ⟨S, s, a⟩ := a
    obtain ⟨T, t, b⟩ := b
    exact ⟨S ∪ T, fun z h => (Finset.mem_union.1 h).elim (s z) (t z), mul_mem (u Finset.subset_union_left a) (u Finset.subset_union_right b)⟩
variable [Algebra.IsAlgebraic L Ω]
def placeBelowValuationSubring {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) : Place (algebraicClosure K Ω) (GeometricFunctionField L) :=
  ⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => v.1
    (valuationSubring_eq_top_of_isAlgebraic (A := L) V fun a => (show geometricFunctionFieldInclusion L a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩
variable [CharZero K] [IsAlgClosed Ω]
theorem exists_conj_of_placeBelow_eq {V V' : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) (v' : IsPlaceTrivialOnConstants K V') (e : placeBelowValuationSubring L v = placeBelowValuationSubring L v') : ∃ g : ProPGrothendieck.Ge L, ∀ z, g.1 z ∈ V' ↔ z ∈ V := by
  have := isAlgebraic_constant_extension (L := L)
  have : CharZero (GeometricFunctionField L) := algebraRat.charZero _
  have := (isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField L) Ω).1
  obtain ⟨g, h⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := GeometricFunctionField L) V V' (congrArg Subtype.val e)
  exact ⟨geometricGroupEquiv L g, h⟩
variable [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] (d : Algebra.trdeg K L = 1)
include d
omit [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] in
theorem isRationalPlace_algebraicClosure {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) : isRationalPlace (algebraicClosure K Ω) V := by
  obtain ⟨x, -, -, hxa⟩ := exists_transcendental_over_algebraicClosure L d
  refine ⟨fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), rational_residue_of_isAlgebraic _ Ω x hxa ⟨V, fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), v.1⟩, fun π a b y => ?_⟩
  refine isAlgebraic_adjoin_iff.1 ((trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ?_ _ (mem_adjoin_simple_self _ π) fun o => ?_).2.isAlgebraic y)
  · rw [← d, klT, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add]
  · exact ((valuation_lt_one_iff_eq_zero_or_inv_notMem₃ ..).1 b).elim a (· (v.2 _ ((isAlgebraic_algebraicClosure_iff_base π).1 o).inv))
omit [CharZero K] [IsAlgClosed Ω] in
theorem exists_genus_and_finite_places_above (f : L.FG) : ∃ n, IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n ∧ ∀ C : Set (ValuationSubring L), C.Finite → {V : Place (algebraicClosure K Ω) (GeometricFunctionField L) | V.1.comap (geometricFunctionFieldInclusion L) ∈ C}.Finite := by
  obtain ⟨t, ht⟩ := f
  obtain ⟨x, hxL, hx, hxa⟩ := exists_transcendental_over_algebraicClosure L d
  obtain ⟨n, hn⟩ := exists_genus_of_adjoin_finset x hx t _ (adjoin_algebraicClosure_eq ht) (subset_adjoin _ _ hxL)
  let _ : Algebra L (GeometricFunctionField L) := (geometricFunctionFieldInclusion L).toAlgebra
  have : IsScalarTower L (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L (GeometricFunctionField L) := .tower_bot_of_injective (A := Ω) (algebraMap (GeometricFunctionField L) Ω).injective
  exact ⟨n, hn, finite_places_comap_mem hn⟩
end
open ProPGrothendieck.CurvesBelowTowersStatements in
theorem tripodPlaces_g : DJg := by
  classical
  intro p _ K Ω _ _ _ _ _ L _ C _ f d c V v
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨_, ⟨_, _, _, -⟩, fin⟩ := exists_genus_and_finite_places_above L d f
  obtain ⟨x, u, n, B, b0, x0, n0, hu, xu, h1, h2, h3⟩ := exists_function_with_one_zero (placeBelowValuationSubring L v) (fin C c)
  have h1 : ∀ {W : ValuationSubring Ω} (w : IsPlaceTrivialOnConstants K W), W.valuation (x : Ω) < 1 ↔ placeBelowValuationSubring L w = placeBelowValuationSubring L v := fun w => (comap_valuation_lt_one_iff₃ ..).symm.trans (h1 (placeBelowValuationSubring L w))
  obtain ⟨S, s1, s2⟩ := exists_finset_algebraic_mem_closure L x.2
  obtain ⟨T, t1, t2⟩ := exists_finset_algebraic_mem_closure L u.2
  have al : ∀ a : algebraicClosure K Ω, IsAlgebraic K a.1 := fun a => mem_algebraicClosure_iff.1 a.2
  rw [← map_pow] at xu
  refine ⟨x, u, n, S ∪ T, B.image Subtype.val, fun z h => (Finset.mem_union.1 h).elim (s1 z) (t1 z), by simpa using fun a m _ => al ⟨a, m⟩, Finset.mem_image_of_mem _ b0,
    Subfield.closure_mono (Set.union_subset_union_right _ (by simp)) s2, Subfield.closure_mono (Set.union_subset_union_right _ (by simp)) t2, by simpa using x0, (h1 v).2 rfl, n0,
    by rw [← map_pow]; exact (valuation_le_of_comap_valuation_le V xu.le).antisymm (valuation_le_of_comap_valuation_le V xu.ge), fun W w l => ⟨?_, fun σ a b o z m => ?_⟩, fun W w l => ?_, fun W₁ W₂ w₁ w₂ l₁ l₂ n => ?_⟩
  · obtain ⟨g, h⟩ := exists_conj_of_placeBelow_eq L v w ((h1 w).1 l).symm
    exact ⟨g.1, g.2, h⟩
  · have w' : IsPlaceTrivialOnConstants K (W.comap (σ : Ω →+* Ω)) := ⟨fun e => w.1 (eq_top_iff.2 fun y _ => σ.apply_symm_apply y ▸ (e.ge trivial : σ.symm y ∈ W.comap (σ : Ω →+* Ω))),
      fun y hy => show σ y ∈ W from (a y hy).symm ▸ w.2 y hy⟩
    have e := ((h1 w).1 l).trans ((h1 w').1 (by simpa [valuation_lt_one_iff_eq_zero_or_inv_notMem₃] using o)).symm
    exact fixes_field_of_fixes_parameter (isRationalPlace_algebraicClosure L d w) (congrArg Subtype.val ((h1 w).1 l)) hu (σ : Ω →+* Ω) (fun c => a _ (al c)) b
      (fun y m => (SetLike.ext_iff.1 (congrArg Subtype.val e) ⟨y, m⟩).1) z (subset_adjoin _ _ m)
  · obtain ⟨y, hy⟩ := (isRationalPlace_algebraicClosure L d w).hr x ((W.valuation_le_one_iff _).1 (by simpa using (l _ (Finset.mem_image_of_mem _ b0)).le))
    obtain ⟨a, b⟩ := h2 (placeBelowValuationSubring L w) y (fun m => hy.ne (l _ (Finset.mem_image_of_mem _ m))) ((comap_valuation_lt_one_iff₃ ..).2 hy)
    refine ⟨a, fun σ s t o z m => fixes_field_of_fixes_parameter (isRationalPlace_algebraicClosure L d w) rfl b (σ : Ω →+* Ω) (fun c => s _ (al c)) ?_ (fun y _ m => ?_) z (subset_adjoin _ _ m)⟩
    · change σ (x - y) = x - y
      rw [map_sub, t, s _ (al y)]
    · simpa using add_mem ((W.valuation_le_one_iff _).1 (o y m).le) m
  obtain ⟨y, a, b, o⟩ := h3 (placeBelowValuationSubring L w₁) (placeBelowValuationSubring L w₂) (mt (h1 w₁).2 l₁) (mt (h1 w₂).2 l₂) fun e => n (congrArg (fun P => P.1.comap (geometricFunctionFieldInclusion L)) e)
  obtain ⟨R, r1, r2⟩ := exists_finset_algebraic_mem_closure L y.2
  exact ⟨y, Subfield.closure_mono (Set.union_subset_union_right _ r1) r2, fun W w l => a (placeBelowValuationSubring L w) (mt (h1 w).2 l), (comap_valuation_lt_one_iff₃ ..).1 b, mt (comap_valuation_lt_one_iff₃ ..).2 o⟩
end ProPGrothendieck.HyperbolicCurves
