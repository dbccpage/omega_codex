import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.ProcyclicInjective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Surjectivity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem exists_form_ord_eq_of_finrank_add_single_le {d : F} (hd : d ≠ 0) (E : FunctionFieldAdelesRiemannRoch.Dv k F) (P : Place k F) (h : dm k (LL (E + Finsupp.single P 1)) ≤ dm k (LL E)) :
    ∃ f : F, f ≠ 0 ∧ (∀ R, E R ≤ ord R f + formOrder₂ R d) ∧ ord P f + formOrder₂ P d = E P := by
  classical
  have e : deg (E + Finsupp.single P 1) = deg E + 1 := by rw [deg_add, deg_single]
  have a := riemann_roch₂ E
  have b := riemann_roch₂ (E + Finsupp.single P 1)
  rw [dm_WW_eq_finrank_WS] at a b
  have := finiteDimensional_WS (E + Finsupp.single P 1)
  obtain ⟨ω, m, n⟩ := SetLike.not_le_iff_exists.1 fun l : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor E ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (E + Finsupp.single P 1) => by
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
theorem finrank_add_one_or_two_points_le {D : FunctionFieldAdelesRiemannRoch.Dv k F} (l : D ≤ 0) (h : deg D ≤ -3 ∨ (∀ t : F, Module.finrank (IntermediateField.adjoin k {t}) F ≠ 2) ∧ (D = 0 ∨ deg D ≤ -2)) (P : Place k F) :
    dm k (LL (D + Finsupp.single P 1)) ≤ dm k (LL D) ∧ ∀ R, D P = 0 → D R = 0 → dm k (LL (D + Finsupp.single P 1 + Finsupp.single R 1)) ≤ dm k (LL (D + Finsupp.single P 1)) := by
  have e : ∀ R, deg (D + Finsupp.single P 1) = deg D + 1 ∧ deg (D + Finsupp.single P 1 + Finsupp.single R 1) = deg D + 2 ∧
      deg (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F) = 2 := fun R => ⟨by rw [deg_add, deg_single], by simp [deg_add, deg_single, add_assoc], by simp [deg_add, deg_single]⟩
  rcases h with h | ⟨nh, rfl | h⟩
  · exact ⟨(dim_riemannRoch_eq_zero_of_deg_neg (by have := e P; omega)).trans_le zero_le, fun R _ _ => (dim_riemannRoch_eq_zero_of_deg_neg (by have := e R; omega)).trans_le zero_le⟩
  · rw [zero_add]
    exact ⟨(finrank_riemannRoch_le_one_of_nonhyperelliptic nh (zero_le_single_place P) (by rw [deg_single]; omega)).trans dim_riemannRoch_zero.ge, fun R _ _ => (finrank_riemannRoch_le_one_of_nonhyperelliptic nh (add_nonneg (zero_le_single_place P) (zero_le_single_place R)) (e R).2.2.le).trans
      (dim_riemannRoch_zero.ge.trans (dim_riemannRoch_mono (zero_le_single_place P)))⟩
  refine ⟨(dim_riemannRoch_eq_zero_of_deg_neg (by have := e P; omega)).trans_le zero_le, fun R a b => ?_⟩
  have n := add_nonneg (zero_le_single_place P) (zero_le_single_place R)
  have c := finrank_riemannRoch_le_one_of_nonhyperelliptic nh n (e R).2.2.le
  obtain ⟨Z, z⟩ : ∃ Z, D Z < 0 := by
    by_contra! o
    have := deg_mono (D := 0) (E := D) o
    rw [deg_zero] at this
    omega
  have := riemannRochSpace_finiteDimensional (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have : RiemannRochSubspace₄ (D + Finsupp.single P 1 + Finsupp.single R 1) < RiemannRochSubspace₄ (Finsupp.single P 1 + Finsupp.single R 1) := by
    refine SetLike.lt_iff_le_and_exists.2 ⟨fun f m => (mem_riemannRochSpace_iff₆ _ _).2 (((mem_riemannRochSpace_iff₆ _ _).1 m).imp_right fun o Y => ?_), 1, (mem_riemannRochSpace_iff₆ _ _).2 (.inr fun Y => ?_), fun m => ?_⟩
    · have := o Y
      have : D Y ≤ 0 := l Y
      simp only [Finsupp.add_apply] at *
      omega
    · rw [ord_one]
      exact neg_nonpos.2 (n Y)
    · have := ((mem_riemannRochSpace_iff₆ _ _).1 m).resolve_left one_ne_zero Z
      rw [ord_one, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (by rintro rfl; omega), Finsupp.single_eq_of_ne (by rintro rfl; omega)] at this
      omega
  have := Submodule.finrank_lt_finrank_of_lt this
  rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace] at this
  omega
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
include hp
theorem exists_six_independent_forms_with_cusps {L : IntermediateField (Qb p) X.Ω} (hJ : A.J = X.PointwiseFixingSubgroup L) (hL : (L : Set X.Ω) = A.LayerFunctionSet ⊤) {g N : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) L g) {V : Fin N → X.ValuationRings} (hV : ∀ i, A.IsCuspPlace (V i))
    (hu : ∀ W, A.IsCuspPlace W → ∃! k, ∃ g ∈ A.LayerAutomorphismSet ⊤, g • V k = W) (H : 3 ≤ N ∧ 7 ≤ g + N ∨ 6 ≤ g ∧ N ≠ 1 ∧ ∀ t : L, Module.finrank (IntermediateField.adjoin (Qb p) {t}) L ≠ 2) :
    (∀ V, ∃ G, A.Lw ⊤ G ∧ A.IsRegularAtPlace ⊤ G V) ∧ (∀ V : A.P, ∃ G, A.Lw ⊤ G ∧ X.ev V G ≠ 0) ∧ A.NonhyperellipticSeparation ∧ ∃ f : Fin 6 → X.Ω, LinearIndependent (Qb p) f ∧ ∀ i, A.Lw ⊤ (f i) := by
  classical
  have ht := A.mp.rc.1
  have rc : IsUnramifiedContinuousRep X A.t A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := hJ ▸ A.mp.rc
  replace hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet ⊤ := fun s => ⟨fun m => ⟨hJ ▸ m, trivial⟩, fun m => hJ ▸ m.1⟩
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ ht
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have cj : ∀ {W W' : X.ValuationRings}, IsPlaceTrivialOnConstants ℚ_[p] W → IsPlaceTrivialOnConstants ℚ_[p] W' → (pl W = pl W' ↔ ∃ s ∈ A.LayerAutomorphismSet ⊤, s • W = W') := fun v v' => by
    refine (eq_comm.trans Subtype.ext_iff).trans ?_
    rw [← hpl _ v, ← hpl _ v', SurfaceActionWeightCriterion.comap_eq_comap_iff_exists_smul_eq]
    simp only [hJ]
  let D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L := -∑ k, Finsupp.single (pl (V k)) 1
  have dD : deg D = -N := by rw [deg_neg, deg_sum_single_one_eq_card]; simp
  have D0 : N = 0 → D = 0 := by rintro rfl; simp [D]
  have jj := finrank_add_one_or_two_points_le (D := D) (neg_nonpos.2 (Finset.sum_nonneg fun k _ => zero_le_single_place _)) (H.imp (fun o => by omega) fun o => ⟨o.2.2, (Nat.eq_zero_or_pos N).imp D0 fun _ => by omega⟩)
  have hD : ∀ {W}, IsPlaceTrivialOnConstants ℚ_[p] W → D (pl W) = if A.IsCuspPlace W then -1 else 0 := fun {W} v => by
    simp only [D, Finsupp.neg_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, cj (hV _).1 v]
    split_ifs with c
    · obtain ⟨k, a, b⟩ := hu W c
      rw [Finset.sum_eq_single k (fun j _ n => if_neg fun e => n (b j e)) (by simp), if_pos a]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun ⟨s, a, b⟩ => c (b ▸ i4_cs A (hV j) a.1), neg_zero]
  have ur : ∀ W : A.P, D (pl W) = 0 ∧ formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W =>
    ⟨(hD W.2.1).trans (if_neg fun ⟨_, s, a, b, c⟩ => c (A.mp.ur _ W.2 s a b)), basePoints_aux (hpl _ W.2.1) hp (hτ ▸ rc) (by rw [hτ]; exact W.2)⟩
  have lw : ∀ f : L, f * dx (Qb p) L τ ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D → A.Lw ⊤ f := fun f m => by
    refine ⟨hL.le f.2, ?_⟩
    rcases eq_or_ne f 0 with rfl | f0
    · simp
    have m := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left (mul_ne_zero f0 hd)
    simp only [ordw_mul_eq_ord_add_ordw _ f0 hd] at m
    refine ⟨fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0, or_iff_not_imp_left]
    rw [hD v] at a
    refine ⟨by split_ifs at a <;> omega, fun c => .inr ?_⟩
    rw [if_neg c] at a
    omega
  have ws : ∀ {f : L} {E}, f ≠ 0 → D ≤ E → (∀ R, E R ≤ ord R f + formOrder₂ R (dx (Qb p) L τ)) → f * dx (Qb p) L τ ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := fun f0 l h =>
    (mem_formSubspaceOfDivisor_iff _ _).2 (.inr fun R => by rw [ordw_mul_eq_ord_add_ordw _ f0 hd]; exact (l R).trans (h R))
  have ne : ∀ {W} {f : L}, IsPlaceTrivialOnConstants ℚ_[p] W → f ≠ 0 → ord (pl W) f = 0 → X.ev W f ≠ 0 := fun v f0 o e => by
    rw [ev_eq_zero_iff_valuation_lt_one v ((i4_mem (hpl _ v) _).2 o.ge), i4_lt (hpl _ v)] at e
    exact e.elim f0 (by omega)
  refine ⟨fun W => ?_, fun W => ?_, fun U W h => (cj U.2.1 W.2.1).1 (by_contra fun n => ?_), ?_⟩
  · obtain ⟨f, f0, h1, h2⟩ := exists_form_ord_eq_of_finrank_add_single_le hd D (pl W) (jj _).1
    refine ⟨f, lw f (ws f0 le_rfl h1), fun w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have b := ord_mul (pl W) u0 f0
    rw [hD v] at h2
    rw [← IntermediateField.coe_mul]
    split_ifs at h2 with c
    · exact .inl (ne v (mul_ne_zero u0 f0) (by omega))
    refine .inr ⟨c, hL.le (u * f).2, (i4_lt (hpl _ v) _).2 (.inr (by omega)), fun z m l => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z' : L, z'.1 = z := ⟨⟨z, hL.ge m⟩, rfl⟩
    rcases eq_or_ne z 0 with rfl | z0
    · simp
    have := ((i4_lt (hpl _ v) _).1 l).resolve_left z0
    rw [i4_le (hpl _ v) z0 (mul_ne_zero u0 f0)]
    omega
  · obtain ⟨f, f0, h1, h2⟩ := exists_form_ord_eq_of_finrank_add_single_le hd D (pl W) (jj _).1
    exact ⟨f, lw f (ws f0 le_rfl h1), ne W.2.1 f0 (by have := ur W; omega)⟩
  · obtain ⟨f, f0, h1, h2⟩ := exists_form_ord_eq_of_finrank_add_single_le hd _ (pl W) ((jj (pl U)).2 _ (ur U).1 (ur W).1)
    have a := h1 (pl U)
    rw [Finsupp.add_apply, Finsupp.single_eq_same, (ur U).1, (ur U).2] at a
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' n, (ur W).1, (ur W).2] at h2
    refine ne W.2.1 f0 (by omega) (h f (lw f (ws f0 (le_add_of_nonneg_right (zero_le_single_place _)) h1)) ?_)
    rw [ev_eq_zero_iff_valuation_lt_one U.2.1 ((i4_mem (hpl _ U.2.1) _).2 (by omega)), i4_lt (hpl _ U.2.1)]
    exact .inr (by omega)
  obtain ⟨ω, li⟩ := exists_linearIndependent_of_le_finrank (R := Qb p) (M := FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D) (n := 6) (by
    have a := riemann_roch₂ D
    have b : N = 0 → dm (Qb p) (LL D) = 1 := fun o => D0 o ▸ dim_riemannRoch_zero
    rw [dm_WW_eq_finrank_WS] at a
    omega)
  refine ⟨_, li.map' (L.val.toLinearMap ∘ₗ LinearMap.mulRight (Qb p) (dx (Qb p) L τ)⁻¹ ∘ₗ (FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D).subtype) (LinearMap.ker_eq_bot.2
    (Subtype.val_injective.comp ((mul_left_injective₀ (inv_ne_zero hd)).comp Subtype.val_injective))), fun i => lw ((ω i).1 * (dx (Qb p) L τ)⁻¹) ?_⟩
  rw [inv_mul_cancel_right₀ hd]
  exact (ω i).2
variable {f : Fin 6 → X.Ω} (li : LinearIndependent (Qb p) f) (lf : ∀ i, A.Lw ⊤ (f i)) [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (tg : A.IsProPGroupOfCurve₂)
include li lf tg
theorem rank_six_and_three_le_card_zeros : A.HasRank₂ ⊤ 6 ∧ ∀ G m (V : Fin m → A.P), A.IsZeroSetRepresentatives ⊤ G V → 3 ≤ m := by
  obtain ⟨_, n, -, l, g, -, sp, -, hl, -⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  replace sp : ∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g) := sp
  have z := fun {f} => eq_zero_of_ev_eq_zero_off_finite (f := f) ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1
  have ev := fun (V : A.P) a => (eval_sum_smul_of_mem V.2.1 a fun i => (lf i).2.1 V).2
  refine ⟨?_, fun G m V zs => by_contra fun n => ?_⟩
  · choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 (lf i))
    have c := fun i => wv_sum_smul_and_bz_eq_ev hp (fun i => ⟨(hl i).1, (sp _).2 (Submodule.subset_span ⟨i, rfl⟩), (hl i).2⟩) (a i)
    refine ⟨_, fun i => (c i).1.1, Fintype.linearIndependent_iff.2 fun b e i => (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun φ =>
      Fintype.linearIndependent_iff.1 li (fun i => φ (b i)) (z fun V v => ?_) i⟩
    have := congrArg φ (congrFun e ⟨V, v⟩)
    rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero] at this
    rw [ev ⟨V, v⟩, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, (c i).2, ha, smul_eq_mul, coe_Qb_eq_algebraMap, mul_comm (b i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨U, u⟩ : ∃ U : A.P, X.ev U G ≠ 0 := by
    by_contra! o
    obtain rfl : G = 0 := z fun V v => o ⟨V, v⟩
    exact one_ne_zero (z fun V v => (sub_const_ne_zero_of_transcendental₂ A.mp.rc.1 _ ((map_eq_zero _).1 ((zs.1.2.2 ⟨V, v⟩ (o _)).symm.trans (map_zero _)))).elim)
  obtain ⟨c, e, i, o⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent (Qb p) fun i (j : Option (Fin m)) => X.ev (j.elim U V).1 (f i) => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  have e' : ∀ j : Option (Fin m), X.ev (j.elim U V).1 (∑ i, c i • f i) = 0 := fun j => by rw [ev]; simpa using congrFun e j
  have a : A.Lw ⊤ (∑ i, c i • f i) := (sp _).2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((sp _).1 (lf i)))
  obtain ⟨d, k⟩ := div_mem_constants_of_vanishing_at_zeros hp zs.1 a fun Y q => by
    obtain ⟨i, s, b, r⟩ := (zs.2.2 Y).1 q
    rw [← r, eval_smul_eq_of_mem_fibreSums b a.1]
    exact e' (some i)
  replace k : X.c d * G = ∑ i, c i • f i := (eq_div_iff fun q => u (by rw [q, place_ev_zero U.2.1])).1 k
  have := e' none
  rw [← k, Option.elim_none, place_ev_c_mul U.2.1 _ (zs.1.1.2.1 U)] at this
  rw [(mul_eq_zero.1 this).resolve_right u, map_zero, zero_mul] at k
  exact o (Fintype.linearIndependent_iff.1 li c k.symm i)
end ProPGrothendieck.HyperbolicCurves
