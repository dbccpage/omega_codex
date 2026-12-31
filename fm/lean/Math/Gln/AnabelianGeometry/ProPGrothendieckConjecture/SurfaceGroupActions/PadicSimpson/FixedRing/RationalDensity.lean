import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.Factorisation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c) (w : W0) (hp : p ≠ 2)
include w hp
theorem fixed_approx_by_rational_functions (a : M.A) (δ : ℝ) (d : 0 < δ) (ha : ModelElementCondition c M a) : ∃ f ∈ (Qb p)⟮c.τ 0⟯, f ∈ c.Rb ∧ ‖a - M.j f‖ ≤ δ := by
  obtain ⟨R, hR, h⟩ := (w.ti p X hp c M).1
  obtain ⟨h1, h2⟩ := h _ (c.G.subtype.comp (Subgroup.subtype _)) _ rfl (fun _ => rfl) rfl
  have := (w.cp p _ M.A h1.one h1.iso R _ _ _ _ _ _ h1 (hR ▸ M.de) h2).2 ⊤ (.inr (.inr rfl)) (show a ∈ _ from ⟨trivial, fun s _ => ha s.1 s.2⟩)
  obtain ⟨x, ⟨m, k⟩, l⟩ := Metric.mem_closure_iff.1 this δ d
  rw [hR] at m
  obtain ⟨f, m, rfl⟩ := m
  refine ⟨f, (mem_adjoin_iff_fixed c.tr).2 fun s hs => ?_, m, dist_eq_norm a _ ▸ l.le⟩
  have hs := mem_fx_insert_tau_iff.1 hs
  exact boundedUnramifiedMap_inj M w.gm hp (boundedUnramifiedSubring_smul hs.1 m) m ((smul_j_eq_j_apply M ⟨s, hs.1⟩ m).symm.trans (k ⟨⟨s, hs.1⟩, hs.2⟩ trivial))
theorem exists_rational_approx_of_almost_fixed₂ (h1 : H1) (a : M.A) (δ : ℝ) (d : 0 < δ) (ha : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → ‖s • a - a‖ ≤ δ) : ∃ f ∈ (Qb p)⟮c.τ 0⟯, f ∈ c.Rb ∧ ‖a - M.j f‖ ≤ p ^ 8 * δ := by
  have ts := (w.ti p X hp c M).1.top M w.cp (c.G.subtype.comp (Subgroup.subtype _)) fun _ => rfl
  obtain ⟨u, v⟩ := h1 p _ M.A _ _ 0 _ _ hp ts
  obtain ⟨b, β, l, -, k⟩ := v (fun s => s • a - a) δ (fun s t => by rw [mul_smul, smul_sub]; ring) (fun ε hε => by simpa using ts.con a ε hε) fun s => ha s.1 s.2
  have k' := fun s => And.intro (k s).1 (show s • (a - b) - (a - b) = _ • β by rw [smul_sub]; linear_combination (k s).2)
  have z := u _ _ k'
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  obtain ⟨f, f1, f2, n⟩ := fixed_approx_by_rational_functions M w hp (a - b) (p ^ 8 * δ) (by positivity) fun s hs => by
    have := (k' ⟨s, hs⟩).2
    rw [z, smul_zero, sub_eq_zero] at this
    exact this
  refine ⟨f, f1, f2, ?_⟩
  rw [show a - M.j f = a - b - M.j f + b by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le n (l.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p1 (by omega)) d.le)))
end
theorem exists_div_rem_by_parameter_sub_const : W0 → ForAllCharts₂ fun p _ X c => ∀ M : CompletedChartRing c, c.g = Polynomial.X → ∀ a, ModelElementCondition c M a → ∀ z : ℂ_[p], ‖z‖ = 1 → ∃ w a', ModelElementCondition c M a' ∧ ‖a'‖ ≤ ‖a‖ ∧ a = M.k w + (M.j (c.τ 0) - M.k z) * a' :=
  fun w _ _ _ hp _ M g a ha => (fixedRing_division_and_factorisation M w.ev hp (fixed_approx_by_rational_functions M w hp) g a ha).1
theorem exists_weierstrass_factorization_circle : W0 → ForAllCharts₂ fun p _ X c => ∀ M : CompletedChartRing c, c.g = Polynomial.X → ∀ a, ModelElementCondition c M a → a ≠ 0 →
    ∃ (l : List ℂ_[p]) (u : M.Aˣ), (∀ z ∈ l, ‖z‖ = 1) ∧ a = (l.map fun z => M.j (c.τ 0) - M.k z).prod * u ∧ ∀ W, ‖M.e W u‖ = ‖a‖ :=
  fun w _ _ _ hp _ M g a ha => (fixedRing_division_and_factorisation M w.ev hp (fixed_approx_by_rational_functions M w hp) g a ha).2
theorem fixed_ring_rational_density_of_base : W0 → H1 → FX := fun w h _ _ _ hp _ M => ⟨exists_rational_approx_of_almost_fixed₂ M w hp h, fixedRing_division_and_factorisation M w.ev hp (fixed_approx_by_rational_functions M w hp)⟩
end ProPGrothendieck.PadicSimpsonCocycles
