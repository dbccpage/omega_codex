import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.ShortestRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EigenspaceDimension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem g1_gen {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (A : Cu X Q) {O : Subgroup Q} (oO : IsOpen (O : Set Q)) {n : ℕ} (G : Fin n → X.Ω) (sp : ∀ f ∈ Submodule.span (Qb p) (Set.range G), A.Lw O f)
    (rg : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ H ∈ Submodule.span (Qb p) (Set.range G), A.IsRegularAtPlace O H V) (one : ∀ V : A.P, ∃ H ∈ Submodule.span (Qb p) (Set.range G), X.ev V H ≠ 0) :
    ∃ H ∈ Submodule.span (Qb p) (Set.range G), A.Gd O H := by
  classical
  obtain ⟨⟨J, hJ, -, mp⟩, -⟩ := co_holds p X hp A.t A.B A.J Q A.π A.mp ⟨O, oO⟩
  replace mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  replace hJ : ∀ s, s ∈ J ↔ s ∈ A.LayerAutomorphismSet O := hJ
  have ht := mp.rc.1
  have jl := re_le mp.rc mp.ft
  have jg := homomorphismSpace_gm_of_rc mp.rc
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  choose Sf fS hf using derivation_eval_cofinite hp d
  have gd := eventually_all.2 fun i => hf (G i)
  obtain ⟨R, -, fR, hR₁⟩ := exists_finite_place_representatives hp ht jl jg ((mem_cofinite.1 gd).union mp.rc.2.1)
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := A.t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  obtain ⟨a, -, fa⟩ := exists_linearIndependent_derivationValuesFree placesOfLargeDegree_holds hp ht n ∅ ((Set.finite_iUnion fun i => fS (G i)).union
    ((fR.union fR').image2 X.ev (Set.finite_range fun i : _ × _ => G i.1 / G i.2)))
  have lg : ∀ i, A.Lw O (G i) := fun i => sp _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ∑ i, a i • G i := ⟨_, rfl⟩
  have lm : ω ∈ Submodule.span (Qb p) (Set.range G) := hω ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have lw := sp _ lm
  have mv : ∀ {f : X.Ω} {s} {W : X.ValuationRings}, s ∈ J → s f = f → IsPlaceTrivialOnConstants ℚ_[p] (s • W) → f ∈ s • W → X.ev (s • W) f = X.ev W f := fun {f s W} m e v k => by
    have := ev_smul_apply_of_fixes_c (by simpa using Pl_smul_valuationSubring v s⁻¹) (mem_Fx_insert_Cs_iff.1 (jl m)).2 (apply_mem_smul_valuationSubring_iff.1 (e.symm ▸ k : s f ∈ s • W))
    rwa [e] at this
  have mx : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ W ∈ R ∪ R', ∃ s ∈ J, s • W = V) → ∀ H ∈ Submodule.span (Qb p) (Set.range G), V.valuation H ≤ V.valuation ω := by
    rintro _ v ⟨W, w, s, m, rfl⟩ H h
    refine hω ▸ valuation_le_free_combination v fa (fun i j k => .inr ⟨W, w, _, ⟨(i, j), rfl⟩, (mv m ?_ v k).symm⟩) H h
    rw [map_div₀, (lg i).1 s ((hJ s).1 m), (lg j).1 s ((hJ s).1 m)]
  have key := fun (W : A.P) (z : X.ev W ω = 0) => Set.notMem_compl_iff.1 fun b => by
    obtain ⟨H, h, e⟩ := one W
    obtain ⟨U, m, k⟩ := hR₁ W ⟨W.2.1, W.2.2.1, .inl b⟩
    exact (((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).2 ⟨(sp _ h).2.1 W, e⟩).ge.trans (mx W W.2.1 ⟨U, .inl m, k⟩ H h)).not_gt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (lw.2.1 W)).1 z)
  have der : ∀ H ∈ Submodule.span (Qb p) (Set.range G), ∃ δ : intDerivation (Qb p), ∀ W : A.P, X.ev W ω = 0 → X.ev W H + X.ev W (D ω) * δ (X.ev W A.t) = 0 := fun H h => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    obtain ⟨δ, d1, d2⟩ := fa b
    refine ⟨δ, fun W z => ?_⟩
    have k1 := key W z
    have w : W.1 ∈ X.PP A.t {X.ev W A.t} := ⟨W.2.1, W.2.2.1, rfl⟩
    have m := fun i => (lg i).2.1 W
    have e := fun i => (k1 i W w).2 (m i) δ fun c m => d1 c (.inl (Set.mem_iUnion.2 ⟨i, m⟩))
    have := congrArg δ ((sum_smul_mem_and_eval_sum w.1 a m).2.symm.trans (hω ▸ z))
    simp only [hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum w.1 b m).2, (sum_smul_mem_and_eval_sum w.1 a fun i => (k1 i W w).1).2, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [map_sum, Derivation.leibniz, e, d2, map_zero, smul_eq_mul] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans this
  have nd : ∀ W : A.P, X.ev W ω = 0 → X.ev W (D ω) ≠ 0 := fun W z o => by
    obtain ⟨H, h, e⟩ := one W
    obtain ⟨δ, k⟩ := der H h
    simpa [e, o] using k W z
  refine ⟨ω, lm, lw, fun W w w' pm => ?_, fun W z => ?_⟩
  · have v : IsPlaceTrivialOnConstants ℚ_[p] W := pm.elim (·.1.1) (·.1)
    obtain ⟨H, h, o⟩ := rg W v
    have l := mul_le_mul_right (mx W v (pm.elim (fun q => (hR₁ W (PP_mono Set.subset_union_right q.1)).imp fun _ k => ⟨.inl k.1, k.2⟩)
      fun q => (hR' W ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v q.2.1⟩).imp fun _ k => ⟨.inr k.1, k.2⟩) H h) (W.valuation w')
    rw [← map_mul, ← map_mul] at l
    have q := lw.2.2 W w w' pm
    refine (o w w' pm).imp (fun o z => (((valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨((sp _ h).2.2 W w w' pm).1, o⟩).ge.trans l).not_gt ((ev_eq_zero_iff_valuation_lt_one v q.1).1 z))
      fun o => ⟨o.1, fun s k => ?_, q.2.resolve_left o.1, fun y a b => (o.2.2.2 y a b).trans l⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (jl ((hJ _).2 k))
    rw [map_mul, lw.1 s k]
    rcases pm with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2]
  · have o := taylorPoly_ord hp mp.rc mp.ft W.2 D d 2 (fun s k => lw.1 s ((hJ _).1 k)) (lw.2.1 W)
    have q : W.1.valuation (X.c (X.ev W (D ω)) * (A.t - X.c (X.ev W A.t))) = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
      rw [map_mul, valuation_c_eq_one W.2.1 (nd W z), one_mul]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one W.2.1 W.2.2.1) one_lt_two
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch in
theorem not_three_base_points_hyperplane {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (g : 2 ≤ gen k F) (φ : F →ₗ[k] k) (s : Finset (Place k F)) (c : s.card = 3) (h : ∀ ω : F, ω ≠ 0 → (∀ R : Place k F, 0 ≤ formOrder₂ R ω) → φ ω = 0 → ∀ R ∈ s, 1 ≤ formOrder₂ R ω) : False := by
  classical
  obtain ⟨D, d, e⟩ : ∃ D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F, deg D = s.card ∧ ∀ R, D R = if R ∈ s then 1 else 0 :=
    ⟨_, deg_sum_single_one_eq_card s id, fun R => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]⟩
  have := finiteDimensional_WS D
  have := finiteDimensional_WS (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F)
  have a := (φ.domRestrict (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor 0)).finrank_range_add_finrank_ker
  have b := (φ.domRestrict (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor 0)).range.finrank_le
  have l : (φ.domRestrict (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor 0)).ker.map (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor 0).subtype ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := by
    rintro _ ⟨⟨ω, m⟩, z, rfl⟩
    refine (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun o R => ?_)
    have m := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left o
    rw [e]
    split_ifs with r
    · exact h ω o m z R r
    · exact m R
  have l := Submodule.finrank_mono l
  have r := riemann_roch₂ D
  have q := cliffordInequality_holds₃ D
  rw [Submodule.finrank_map_subtype_eq, ← dm_WW_eq_finrank_WS] at l
  rw [← dm_WW_eq_finrank_WS] at a
  rw [Module.finrank_self] at b
  rw [gen] at g r
  have := q (by omega) (by omega)
  omega
end ProPGrothendieck.HyperbolicCurves
