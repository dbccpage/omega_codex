import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.DerivationExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem derived_relation_at_zeros_of_generic_form {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (A : Cu X Q) {O : Subgroup Q} (oO : IsOpen (O : Set Q)) {D : Derivation (Qb p) X.Ω X.Ω} (d : D A.t = 1) (rg : ∀ V, ∃ G, A.Lw O G ∧ A.IsRegularAtPlace O G V) (one : ∀ V : A.P, ∃ G, A.Lw O G ∧ X.ev V G ≠ 0) :
    A.S9 O fun m V => ∃ u : Fin m → Qb p, (∀ l, u l ≠ 0) ∧ ∀ c : Fin m → Qb p, (∀ H, A.Lw O H → ∑ l, c l * X.ev (V l) H = 0) → ∀ ξ, A.Lw O ξ → (∀ l, c l ≠ 0 → X.ev (V l) ξ = 0) →
      ∀ H, A.Lw O H → ∑ l, c l * X.ev (V l) (D ξ) * u l * X.ev (V l) H = 0 := by
  classical
  intro n G T S ⟨Y, hY, hS⟩ sp
  obtain ⟨⟨J, hJ, -, mp⟩, -⟩ := co_holds p X hp A.t A.B A.J Q A.π A.mp ⟨O, oO⟩
  replace mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  replace hJ : ∀ s, s ∈ J ↔ s ∈ A.LayerAutomorphismSet O := hJ
  have ht := mp.rc.1
  have jl := re_le mp.rc mp.ft
  have jg := homomorphismSpace_gm_of_rc mp.rc
  choose Sf fS hf using derivation_eval_cofinite hp d
  have E := ((ev_holds₂ p X hp).2 _ ht).2.2
  have gd := (eventually_all.2 fun i => hf (G i)).and hY
  obtain ⟨R, -, fR, hR₁⟩ := exists_finite_place_representatives hp ht jl jg ((mem_cofinite.1 gd).union mp.rc.2.1)
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := A.t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  obtain ⟨a, li, fa⟩ := exists_linearIndependent_derivationValuesFree placesOfLargeDegree_holds hp ht n T ((Set.finite_iUnion fun i => fS (G i)).union
    ((fR.union fR').image2 X.ev (Set.finite_range fun i : _ × _ => G i.1 / G i.2)))
  have lg : ∀ i, A.Lw O (G i) := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ∑ i, a i • G i := ⟨_, rfl⟩
  have lw : A.Lw O ω := (sp _).2 (hω ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have mv : ∀ {f : X.Ω} {s} {W : X.ValuationRings}, s ∈ J → s f = f → IsPlaceTrivialOnConstants ℚ_[p] (s • W) → f ∈ s • W → X.ev (s • W) f = X.ev W f := fun {f s W} m e v k => by
    have := ev_smul_apply_of_fixes_c (by simpa using Pl_smul_valuationSubring v s⁻¹) (mem_Fx_insert_Cs_iff.1 (jl m)).2 (apply_mem_smul_valuationSubring_iff.1 (e.symm ▸ k : s f ∈ s • W))
    rwa [e] at this
  have mx : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ W ∈ R ∪ R', ∃ s ∈ J, s • W = V) → ∀ H, A.Lw O H → V.valuation H ≤ V.valuation ω := by
    rintro _ v ⟨W, w, s, m, rfl⟩ H h
    refine hω ▸ valuation_le_free_combination v fa (fun i j k => .inr ⟨W, w, _, ⟨(i, j), rfl⟩, (mv m ?_ v k).symm⟩) H ((sp _).1 h)
    rw [map_div₀, (lg i).1 s ((hJ s).1 m), (lg j).1 s ((hJ s).1 m)]
  have key := fun (W : A.P) (z : X.ev W ω = 0) => Set.notMem_compl_iff.1 fun b => by
    obtain ⟨H, h, e⟩ := one W
    obtain ⟨U, m, k⟩ := hR₁ W ⟨W.2.1, W.2.2.1, .inl b⟩
    exact (((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).2 ⟨h.2.1 W, e⟩).ge.trans (mx W W.2.1 ⟨U, .inl m, k⟩ H h)).not_gt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (lw.2.1 W)).1 z)
  have der : ∀ H, A.Lw O H → ∃ δ : intDerivation (Qb p), ∀ W : A.P, X.ev W ω = 0 → X.ev W H + X.ev W (D ω) * δ (X.ev W A.t) = 0 ∧
      ∀ i, D (G i) ∈ W.1 ∧ δ (X.ev W (G i)) = X.ev W (D (G i)) * δ (X.ev W A.t) := fun H h => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 h)
    obtain ⟨δ, d1, d2⟩ := fa b
    refine ⟨δ, fun W z => ?_⟩
    obtain ⟨k1, -⟩ := key W z
    have w : W.1 ∈ X.PP A.t {X.ev W A.t} := ⟨W.2.1, W.2.2.1, rfl⟩
    have m := fun i => (lg i).2.1 W
    have e := fun i => (k1 i W w).2 (m i) δ fun c m => d1 c (.inl (Set.mem_iUnion.2 ⟨i, m⟩))
    refine ⟨?_, fun i => ⟨(k1 i W w).1, e i⟩⟩
    have := congrArg δ ((sum_smul_mem_and_eval_sum w.1 a m).2.symm.trans (hω ▸ z))
    simp only [hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum w.1 b m).2, (sum_smul_mem_and_eval_sum w.1 a fun i => (k1 i W w).1).2, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [map_sum, Derivation.leibniz, e, d2, map_zero, smul_eq_mul] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans this
  have nd : ∀ W : A.P, X.ev W ω = 0 → X.ev W (D ω) ≠ 0 := fun W z o => by
    obtain ⟨H, h, e⟩ := one W
    obtain ⟨δ, k⟩ := der H h
    simpa [e, o] using (k W z).1
  have fz : {z | ∃ W : A.P, X.ev W ω = 0 ∧ X.ev W A.t = z}.Finite := by
    by_cases o : ω = 0
    · exact Set.finite_empty.subset fun _ ⟨W, z, _⟩ => nd W z (by rw [o, map_zero, place_ev_zero W.2.1])
    · exact (mem_cofinite.1 (E ω o)).subset fun _ ⟨W, z, e⟩ h => ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (h W ⟨W.2.1, W.2.2.1, e⟩)).2 z
  obtain ⟨R₀, s0, f0, h0⟩ := exists_finite_place_representatives hp ht jl jg fz
  obtain ⟨m, V, hV, inj⟩ := exists_fin_representatives_of_equivalence (fun W : A.P => X.ev W ω = 0) (r := A.AreConjugatePlaces₂ O) ⟨fun _ => ⟨1, (hJ _).1 J.one_mem, one_smul _ _⟩,
    fun ⟨s, m, e⟩ => ⟨s⁻¹, (hJ _).1 (inv_mem ((hJ _).2 m)), inv_smul_eq_iff.2 e.symm⟩,
    fun ⟨s, m, e⟩ ⟨s', m', e'⟩ => ⟨s' * s, (hJ _).1 (mul_mem ((hJ _).2 m') ((hJ _).2 m)), by rw [mul_smul, e, e']⟩⟩
    (f0.preimage Subtype.val_injective.injOn) (fun W z => by
      obtain ⟨U, m, s, k, e⟩ := h0 W ⟨W.2.1, W.2.2.1, W, z, rfl⟩
      exact ⟨⟨U, PP_mono (by rintro _ ⟨W, _, rfl⟩; exact W.2.2.2) (s0 m)⟩, m, s, (hJ _).1 k, e⟩) fun U W ⟨s, k, e⟩ z => by
      rw [← e, mv ((hJ _).2 k) (lw.1 s k) (e ▸ W.2.1) (e ▸ lw.2.1 W), z]
  have z : ∀ i, X.ev (V i) ω = 0 := fun i => (hV _).2 ⟨i, 1, (hJ _).1 J.one_mem, one_smul _ _⟩
  refine ⟨a, m, V, li, hω ▸ ⟨⟨lw, fun W w w' pm => ?_, fun W z => ?_⟩, inj, hV⟩, fun i => hS (key _ (z i)).2, fun l => (X.ev (V l) (D ω))⁻¹, fun l => inv_ne_zero (nd _ (z l)), fun c hc ξ hξ o H h => ?_⟩
  · obtain ⟨H, h, o⟩ := rg W
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := pm.elim (·.1.1) (·.1)
    have l := mul_le_mul_right (mx W v (pm.elim (fun q => (hR₁ W (PP_mono Set.subset_union_right q.1)).imp fun _ k => ⟨.inl k.1, k.2⟩)
      fun q => (hR' W ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v q.2.1⟩).imp fun _ k => ⟨.inr k.1, k.2⟩) H h) (W.valuation w')
    rw [← map_mul, ← map_mul] at l
    have q := lw.2.2 W w w' pm
    refine (o w w' pm).imp (fun o z => (((valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(h.2.2 W w w' pm).1, o⟩).ge.trans l).not_gt ((ev_eq_zero_iff_valuation_lt_one v q.1).1 z))
      fun o => ⟨o.1, fun s k => ?_, q.2.resolve_left o.1, fun y a b => (o.2.2.2 y a b).trans l⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (jl ((hJ _).2 k))
    rw [map_mul, lw.1 s k]
    rcases pm with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2]
  · have o := taylorPoly_ord hp mp.rc mp.ft W.2 D d 2 (fun s k => lw.1 s ((hJ _).1 k)) (lw.2.1 W)
    have q : W.1.valuation (X.c (X.ev W (D ω)) * (A.t - X.c (X.ev W A.t))) = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
      rw [map_mul, valuation_c_eq_one W.2.1 (nd W z), one_mul]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one W.2.1 W.2.2.1) one_lt_two
  · obtain ⟨δ, k⟩ := der H h
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 hξ)
    have e : ∑ i, b i * δ (∑ l, c l * X.ev (V l) (G i)) = 0 := Finset.sum_eq_zero fun i _ => by rw [hc _ (lg i), map_zero, mul_zero]
    simp only [map_sum, Finset.mul_sum] at e
    rw [Finset.sum_comm, ← neg_eq_zero, ← Finset.sum_neg_distrib] at e
    refine (Finset.sum_congr rfl fun l _ => ?_).trans e
    by_cases c0 : c l = 0
    · simp [c0]
    obtain ⟨k1, k2⟩ := k _ (z l)
    have o := ((sum_smul_mem_and_eval_sum (V l).2.1 b fun i => (lg i).2.1 (V l)).2).symm.trans (o l c0)
    have q : ∑ i, b i * δ (c l * X.ev (V l) (G i)) = c l * δ (X.ev (V l) A.t) * ∑ i, b i * X.ev (V l) (D (G i)) + δ (c l) * ∑ i, b i * X.ev (V l) (G i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Derivation.leibniz, (k2 _).2, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum (V l).2.1 b fun i => (k2 i).1).2]
    have := nd _ (z l)
    rw [q, o, eq_neg_of_add_eq_zero_left k1]
    field_simp
    ring
section
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem exists_regular_differential_ord_eq_zero (g : 1 ≤ gen k F) (P : Place k F) : ∃ ω : F, ω ≠ 0 ∧ (∀ R : Place k F, 0 ≤ formOrder₂ R ω) ∧ formOrder₂ P ω = 0 := by
  classical
  have a := (sep g).1 P
  have := finiteDimensional_WS (Finsupp.single P (1 : ℤ))
  obtain ⟨ω, m, n⟩ := SetLike.not_le_iff_exists.1 fun l : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor 0 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P (1 : ℤ)) => by
    have := Submodule.finrank_mono l
    rw [gen, dm_WW_eq_finrank_WS, dm_WW_eq_finrank_WS] at a
    omega
  rw [mem_formSubspaceOfDivisor_iff] at m n
  push Not at n
  obtain ⟨o, R, r⟩ := n
  have m : ∀ R : Place k F, 0 ≤ formOrder₂ R ω := m.resolve_left o
  refine ⟨ω, o, m, ?_⟩
  have := m R
  rw [Finsupp.single_apply] at r
  split_ifs at r with c
  · subst c; omega
  · omega
theorem not_eq_case_special_divisor_bound (nh : ¬ IsHyperelliptic₂ k F) (g : 6 ≤ gen k F) (s : Finset (Place k F)) (P : Place k F) (n : P ∉ s) (c : s.card ≤ 3)
    (h1 : ∀ ω : F, ω ≠ 0 → (∀ R : Place k F, 0 ≤ formOrder₂ R ω) → (∀ R ∈ s, 1 ≤ formOrder₂ R ω) → 1 ≤ formOrder₂ P ω ∧ (2 ≤ formOrder₂ P ω → ∀ R ∈ s, 2 ≤ formOrder₂ R ω)) : False := by
  classical
  obtain ⟨D, d, e⟩ : ∃ D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F, deg D = s.card ∧ ∀ R, D R = if R ∈ s then 1 else 0 :=
    ⟨_, deg_sum_single_one_eq_card s id, fun R => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]⟩
  obtain ⟨E, d', e'⟩ : ∃ E : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F, deg E = 1 ∧ ∀ R, E R = if P = R then 1 else 0 := ⟨_, deg_single P 1, fun R => Finsupp.single_apply⟩
  have w : ∀ D₁ D₂ : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F, (∀ ω : F, ω ≠ 0 → (∀ R, D₁ R ≤ formOrder₂ R ω) → ∀ R, D₂ R ≤ formOrder₂ R ω) → dm k (WW D₁) ≤ dm k (WW D₂) := fun D₁ D₂ h => by
    have := finiteDimensional_WS D₂
    rw [dm_WW_eq_finrank_WS, dm_WW_eq_finrank_WS]
    refine Submodule.finrank_mono fun ω m => ?_
    rw [mem_formSubspaceOfDivisor_iff, or_iff_not_imp_left] at m ⊢
    exact fun o => h ω o (m o)
  have a1 := w D (D + E) fun ω o h R => by
    have := (h1 ω o (fun R => by have := h R; grind) fun R m => by have := h R; grind).1
    have := h R
    rw [Finsupp.add_apply]; grind
  have a2 := w (D + E + E) (D + D + E + E) fun ω o h R => by
    simp only [Finsupp.add_apply] at h ⊢
    have := (h1 ω o (fun R => by have := h R; grind) fun R m => by have := h R; grind).2 (by have := h P; grind) R
    have := h R
    grind
  have a3 := dim_riemannRoch_mono (D := 0) (E := D) fun R => by rw [e]; split_ifs <;> simp
  have a4 := dim_riemannRoch_mono (D := D + E) (E := D + E + E) fun R => by simp only [Finsupp.add_apply]; grind
  have r1 := riemann_roch₂ D
  have r2 := riemann_roch₂ (D + E)
  have r3 := riemann_roch₂ (D + E + E)
  have r4 := riemann_roch₂ (D + D + E + E)
  have r5 := cliffordInequality_holds₃ (D + D + E + E)
  have r6 := clifford_equality_case (D + D + E + E)
  have r7 : deg (D + D + E + E) = s.card + s.card + 1 + 1 := by simp only [deg_add, d, d']
  rw [dim_riemannRoch_zero] at a3
  simp only [deg_add, d, d'] at r1 r2 r3
  rcases r6 (by omega) (by omega) (by have := r5 (by omega) (by omega); omega) with ⟨f, -, h⟩ | ⟨f, o, h⟩ | h
  · have := deg_principal_divisor_eq_zero₂ (k := k) f
    rw [show dv k f = -(D + D + E + E) from Finsupp.ext h, deg_neg] at this
    omega
  · have := deg_form_divisor_eq_two_genus_sub_two (k := k) o
    rw [show dw k f = D + D + E + E from Finsupp.ext h] at this
    omega
  · exact nh h
end
end ProPGrothendieck.HyperbolicCurves
