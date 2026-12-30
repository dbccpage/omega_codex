import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.MultiplicationBoundedBelow
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.TraceTransitivity

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem exists_linearMap_section_on_range_pi {K R ι : Type} [Field K] [AddCommGroup R] [Module K R] [Fintype ι] (φ : R →ₗ[K] ι → K) : ∃ h : ι → R, ∀ m, φ (∑ i, φ m i • h i) = φ m := by
  classical
  obtain ⟨σ, hσ⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  obtain ⟨g, hg⟩ := σ.exists_extend
  refine ⟨fun i => g fun j => if i = j then 1 else 0, fun m => ?_⟩
  rw [← LinearMap.pi_apply_eq_sum_univ]
  have a : g (φ m) = σ (φ.rangeRestrict m) := LinearMap.congr_fun hg (φ.rangeRestrict m)
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun hσ (φ.rangeRestrict m))
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (ev : PlaceValuesAndConjugacy) (gm : MaximumPrinciple₂) (hp : p ≠ 2) {f : X.Ω} {J : Subgroup X.Au} (o : IsOpenUnramifiedOnChart J c)
include ev hp o
theorem exists_finite_orbits_cover_zeros (f0 : f ≠ 0) : ∃ Z : Set X.ValuationRings, Z.Finite ∧ ∀ W ∈ c.Y, X.ev W f = 0 → ∃ W' ∈ Z, ∃ s ∈ J, s • W = W' := by
  obtain ⟨-, S, -, fs, le⟩ := o
  obtain ⟨-, h1, h2⟩ := (ev p X hp).2 _ c.tr
  choose V hV using fun z => (h1 z).1
  have hΓ : X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) ≤ X.PointwiseFixingSubgroup {c.τ 0} := Fx_le_Fx_of_subset (by simp)
  have := finiteIndex_Fx_subgroupOf ev hp c.tr hΓ fs
  have r := isCosetRepSystem_out (X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃)) (X.PointwiseFixingSubgroup S)
  refine ⟨_, ((h2 f f0).prod (Set.finite_univ (α := _ ⧸ (X.PointwiseFixingSubgroup S).subgroupOf (X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃))))).image fun x => (x.2.out : X.Au)⁻¹ • V x.1, fun W m e => ?_⟩
  have m' : W ∈ X.PP (c.τ 0) {X.ev W (c.τ 0)} := ⟨m.1, m.2.1, rfl⟩
  obtain ⟨s, hs, e'⟩ := (h1 _).2 W m' _ (hV _)
  obtain ⟨q, hq, -⟩ := r.2 s hs
  have k := mul_mem (inv_mem (r.1 q)) hs
  refine ⟨_, ⟨(X.ev W (c.τ 0), q), ⟨fun k => ((valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 (k W m')).2 e, trivial⟩, rfl⟩, _, le ⟨hΓ k, ?_⟩, by rw [mul_smul, e']⟩
  rw [Fx_union_eq_inf]
  exact ⟨hq, Fx_le_Fx_of_subset (Set.subset_insert _ _) k⟩
theorem exists_fixed_bounded_with_values {Z : Set X.ValuationRings} (fz : Z.Finite) (hz : Z ⊆ c.Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m ∈ c.Rb, (∀ s ∈ J, s m = m) → ∀ δ, 0 ≤ δ → (∀ W ∈ Z, ‖X.ev W m‖ ≤ δ) →
    ∃ h ∈ c.Rb, (∀ s ∈ J, s h = h) ∧ c.Bd h (δ * C) ∧ ∀ W ∈ Z, X.ev W h = X.ev W m := by
  have := fz.fintype
  let R : Submodule (Qb p) X.Ω :=
    { carrier := {m | m ∈ c.Rb ∧ ∀ s ∈ J, s m = m}
      add_mem' := fun a b => ⟨(boundedUnramifiedSubring₂ c ev hp).add_mem a.1 b.1, fun s hs => by rw [map_add, a.2 s hs, b.2 s hs]⟩
      zero_mem' := ⟨(boundedUnramifiedSubring₂ c ev hp).zero_mem, fun s _ => map_zero s⟩
      smul_mem' := fun a x h => by
        rw [Algebra.smul_def]
        exact ⟨(boundedUnramifiedSubring₂ c ev hp).mul_mem (const_mem_boundedUnramified ev hp a) h.1, fun s hs => by rw [map_mul, h.2 s hs, ← c_eq_algebraMap₂, mem_Fx_Cs_iff.1 (o.1 hs).2]⟩ }
  let φ : R →ₗ[Qb p] Z → Qb p :=
    { toFun := fun m W => X.ev W m
      map_add' := fun a b => funext fun W => place_ev_add (hz W.2).1 (mem_valuationSubring_of_mem_chart_ring a.2.1 (hz W.2)) (mem_valuationSubring_of_mem_chart_ring b.2.1 (hz W.2))
      map_smul' := fun a b => funext fun W => by
        simp only [Submodule.coe_smul, Algebra.smul_def (A := X.Ω)]
        exact place_ev_c_mul (hz W.2).1 a (mem_valuationSubring_of_mem_chart_ring b.2.1 (hz W.2)) }
  obtain ⟨h, hh⟩ := exists_linearMap_section_on_range_pi φ
  choose N hN using fun i => (h i).2.1.2
  have N0 := fun i => bas_Bd_nonneg ev hp (hN i)
  have C0 := Finset.sum_nonneg (s := Finset.univ) fun i _ => N0 i
  refine ⟨_, C0, fun m a b δ d0 d => ?_⟩
  let u : R := ∑ i, φ ⟨m, a, b⟩ i • h i
  refine ⟨u, u.2.1, u.2.2, ?_, fun W w => congrFun (hh ⟨m, a, b⟩) ⟨W, w⟩⟩
  simp only [u, Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def (A := X.Ω)]
  exact chart_Bd_sum _ _ (mul_nonneg d0 C0) fun i _ => chart_Bd_mono (bas_Bd_c_mul ev hp _ (hN i))
    (mul_le_mul (d i i.2) (Finset.single_le_sum (fun i _ => N0 i) (Finset.mem_univ i)) (N0 i) d0)
include gm in
theorem dvd_of_vanishing_at_zeros_of_fixed_approx (M : CompletedChartRing c) (h : f ∈ c.Rb) (f0 : f ≠ 0) (fx : ∀ s ∈ J, s f = f) {a : M.A} (lv : ∀ δ > 0, ∃ m ∈ c.Rb, (∀ s ∈ J, s m = m) ∧ ‖a - M.j m‖ ≤ δ)
    (ha : ∀ W : c.Y, X.ev W f = 0 → M.e W a = 0 ∧ IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f) : M.j f ∣ a := by
  obtain ⟨Z, fz, hz⟩ := exists_finite_orbits_cover_zeros ev hp o f0
  obtain ⟨C, C0, hC⟩ := exists_fixed_bounded_with_values ev hp o (Z := {W ∈ Z | W ∈ c.Y ∧ X.ev W f = 0}) (fz.subset fun _ h => h.1) fun _ h => h.2.1
  obtain ⟨D, hD⟩ := exists_bound_of_mul_bound (c := c) ev gm hp f0
  have same : ∀ g ∈ c.Rb, (∀ s ∈ J, s g = g) → ∀ W ∈ c.Y, ∀ s ∈ J, X.ev (s • W) g = X.ev W g := fun g a b W w s hs => by
    rw [← ev_smul_apply_of_fixes_c w.1 (mem_Fx_Cs_iff.1 (o.1 hs).2) (mem_valuationSubring_of_mem_chart_ring a w), b s hs]
  refine (isClosed_setOf_chartElement_dvd ev gm hp M h f0).closure_subset (Metric.mem_closure_iff.2 fun ε e0 => ?_)
  have d0 : 0 < ε / (C + 2) := by positivity
  obtain ⟨m, m1, m2, m3⟩ := lv _ d0
  obtain ⟨u, u1, u2, u3, u4⟩ := hC m m1 m2 _ d0.le fun W w => by
    have := (M.nm _ _).1 m3 ⟨W, w.2.1⟩
    rwa [map_sub, (ha ⟨W, w.2.1⟩ w.2.2).1, zero_sub, norm_neg, model_eval_map_eq_algebraMap_eval M m1, norm_algebraMap_padicComplex] at this
  have n1 : m - u ∈ c.Rb := (boundedUnramifiedSubring₂ c ev hp).sub_mem m1 u1
  have n2 : ∀ s ∈ J, s (m - u) = m - u := fun s hs => by rw [map_sub, m2 s hs, u2 s hs]
  have e : f * ((m - u) / f) = m - u := mul_div_cancel₀ _ f0
  have g1 : ∀ W ∈ c.Y, (m - u) / f ∈ W := fun W w => by
    by_cases z : X.ev W f = 0
    · obtain ⟨_, w', s, hs, rfl⟩ := hz W w z
      have y := smul_mem_Y_of_mem_G (o.1 hs).1 w
      have : X.ev W (m - u) = 0 := by
        rw [← same _ n1 n2 W w s hs, place_ev_sub y.1 (mem_valuationSubring_of_mem_chart_ring m1 y) (mem_valuationSubring_of_mem_chart_ring u1 y), u4 _ ⟨w', y, (same f h fx W w s hs).trans z⟩, sub_self]
      rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ ((ha ⟨W, w⟩ z).2.2.2 _ n2 ((ev_eq_zero_iff_valuation_lt_one w.1 (mem_valuationSubring_of_mem_chart_ring n1 w)).1 this)) zero_le
    · exact (div_mem_and_ev_div w.1 (mem_valuationSubring_of_mem_chart_ring n1 w) (mem_valuationSubring_of_mem_chart_ring h w) z).1
  have g2 : (m - u) / f ∈ c.Rb := ⟨(unramifiedSubfield c).div_mem n1.1 h.1, _, hD _ n1.2.choose g1 (by rw [e]; exact n1.2.choose_spec)⟩
  refine ⟨M.j (m - u), ⟨_, by rw [← model_map_mul ev hp M h g2, e]⟩, ?_⟩
  rw [dist_eq_norm, model_map_sub ev hp M m1 u1, ← sub_add]
  refine ((norm_add_le _ _).trans (add_le_add m3 ((norm_model_map_le_iff M u1).2 u3))).trans_lt ?_
  have : ε / (C + 2) * (C + 2) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith
end
theorem dvd_of_vanishing_of_fixed_dense (lv : W0 → ForAllCharts₂ fun _ _ _ c => ∀ (M : CompletedChartRing c) J, IsOpenUnramifiedOnChart J c → ∀ a : M.A, (∀ s : c.G, s.1 ∈ J → s • a = a) → ∀ δ > 0, ∃ m ∈ c.Rb, (∀ s ∈ J, s m = m) ∧ ‖a - M.j m‖ ≤ δ) :
    W0 → ForAllCharts₂ fun _ _ X c => ∀ (M : CompletedChartRing c) J, IsOpenUnramifiedOnChart J c → ∀ f ∈ c.Rb, f ≠ 0 → (∀ s ∈ J, s f = f) → ∀ a : M.A, (∀ s : c.G, s.1 ∈ J → s • a = a) →
      (∀ W : c.Y, X.ev W f = 0 → M.e W a = 0 ∧ IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f) → M.j f ∣ a := fun w p _ X hp c M J o _ h f0 fx a fa =>
  dvd_of_vanishing_at_zeros_of_fixed_approx w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.1 hp o M h f0 fx (lv w p X hp c M J o a fa)
end ProPGrothendieck.PadicSimpsonCocycles
