import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
theorem normOffFiniteFibres_of_hypothesis : W0 → NormOffFiniteFibres := by
  intro w p _ X hp c M a m h
  have m0 : 0 ≤ m := by
    obtain ⟨z, hz, h⟩ := ((bas_Z0_infinite c).diff h).nonempty
    obtain ⟨V, hV⟩ := placesOver_point_nonempty (c := c) w.ev hp z
    have e : X.ev V (c.τ 0) = z := hV.2.2
    exact (norm_nonneg _).trans (not_not.1 h ⟨V, hV.1, hV.2.1, e ▸ hz.1⟩ e)
  refine le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨f, hf, n⟩ := exists_mem_Rb_norm_sub_j_le M a (half_pos d)
  have b := ((w.gm p X hp c).1 f ⟨m + δ / 2, by positivity⟩).2.1 (h.mono fun z h hz V hV => by
    have e : X.ev V (c.τ 0) = z := hV.2.2
    let W : c.Y := ⟨V, hV.1, hV.2.1, e ▸ hz⟩
    have k : ((X.ev V f : Qb p) : ℂ_[p]) = M.e W a - M.e W (a - M.j f) := by rw [map_sub, M.ej f hf]; simp [W]
    have := norm_sub_le (M.e W a) (M.e W (a - M.j f))
    rw [← k, PadicComplex.norm_extends] at this
    exact this.trans (add_le_add (h W e) ((norm_e_le_norm M W _).trans n)))
  have b' : ‖M.j f‖ ≤ m + δ / 2 := (boundedUnramifiedMap_norm M hf).2 b
  have := norm_add_le (a - M.j f) (M.j f)
  rw [sub_add_cancel] at this
  linarith
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (w : W0) (hp : p ≠ 2) (M : CompletedChartRing c)
include w hp
theorem norm_le_of_forall_Y0_norm_e_le {a : M.A} {m : ℝ} (h : ∀ W : c.Y, W.1 ∈ c.Y0 → ‖M.e W a‖ ≤ m) : ‖a‖ ≤ m :=
  normOffFiniteFibres_of_hypothesis w p X hp c M a m ((Set.finite_singleton (0 : Qb p)).subset fun z hz => by_contra fun n => hz fun W e => h W ⟨W.2.1, W.2.2.1, W.2.2.2, e ▸ n⟩)
theorem eq_of_forall_Y0_e_eq {a b : M.A} (h : ∀ W : c.Y, W.1 ∈ c.Y0 → M.e W a = M.e W b) : a = b :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (norm_le_of_forall_Y0_norm_e_le w hp M fun W m => by rw [map_sub, h W m, sub_self, norm_zero]))
end
theorem isClosed_Z₂ {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) : IsClosed c.Z :=
  (isClosed_le continuous_const continuous_norm).inter ((isClosed_le continuous_norm continuous_const).inter (isClosed_eq (c.g.continuous_aeval).norm continuous_const))
private theorem pc1 {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) {u : X.Ω} {α β γ δ : Qb p} (e : c.τ 0 * (X.c γ * u + X.c δ) = X.c α * u + X.c β) (n : δ = 0 → β ≠ 0)
    (h : ∃ᶠ z in 𝓝 (0 : Qb p), ∃ W ∈ X.PP u {z}, W ∈ c.Y) {V : X.ValuationRings} (hV : V ∈ X.PP u {0}) : V ∈ c.Y := by
  have lin : ∀ z, ∀ W ∈ X.PP u {z}, ∀ a b : Qb p, X.c a * u + X.c b ∈ W ∧ X.ev W (X.c a * u + X.c b) = a * z + b := fun z W m a b => by
    have k := mul_mem (c_mem_valuationSubring m.1 a) m.2.1
    exact ⟨add_mem k (c_mem_valuationSubring m.1 b), by rw [place_ev_add m.1 k (c_mem_valuationSubring m.1 b), place_ev_c_mul m.1 a m.2.1, placeValue_const m.1, show X.ev W u = z from m.2.2]⟩
  have h' : ∃ᶠ z in 𝓝 (0 : Qb p), ∃ y ∈ c.Z, y * (γ * z + δ) = α * z + β := h.mono fun z ⟨W, m, k⟩ =>
    ⟨_, k.2.2, by rw [← (lin z W m γ δ).2, ← place_ev_mul m.1 k.2.1 (lin z W m γ δ).1, e, (lin z W m α β).2]⟩
  have d0 : δ ≠ 0 := fun d => by
    have : (0 : Qb p) ∈ {z | ‖α * z + β‖ ≤ ‖γ * z + δ‖} := (isClosed_le (by fun_prop) (by fun_prop)).mem_of_frequently_of_tendsto (h'.mono fun z ⟨y, m, k⟩ => by
      show ‖α * z + β‖ ≤ ‖γ * z + δ‖
      rw [← k, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) m.2.1) tendsto_id
    exact n d (by simpa [d] using this)
  have q := lin 0 V hV γ δ
  have q0 : X.ev V (X.c γ * u + X.c δ) ≠ 0 := by simpa [q.2] using d0
  have q1 : X.c γ * u + X.c δ ≠ 0 := fun z => q0 (by rw [z, place_ev_zero hV.1])
  have r := div_mem_and_ev_div hV.1 (lin 0 V hV α β).1 q.1 q0
  rw [← e, mul_div_cancel_right₀ _ q1, e, q.2, (lin 0 V hV α β).2] at r
  refine ⟨hV.1, r.1, r.2 ▸ ?_⟩
  have ct : ContinuousAt (fun z : Qb p => (α * z + β) / (γ * z + δ)) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using d0)
  have ne : ∀ᶠ z in 𝓝 (0 : Qb p), γ * z + δ ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simpa using d0)
  exact (isClosed_Z₂ c).mem_of_frequently_of_tendsto ((h'.and_eventually ne).mono fun z ⟨⟨y, m, k⟩, o⟩ => by rwa [← k, mul_div_cancel_right₀ _ o]) ct
theorem coeff_ne_zero_of_transcendental {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t u : X.Ω} (ht : Transcendental (Qb p) t) {a b : Qb p} (h : t = X.c a + X.c b * u ∨ t = X.c a + X.c b / u) : b ≠ 0 := by
  rintro rfl
  exact ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by rcases h with h | h <;> simp [h]⟩)
theorem boundaryPlacesOnCharts_of_hypothesis : W0 → BoundaryPlacesOnCharts := by
  intro w p _ X hp t B n c ⟨fB, co, ht, cov, _⟩ V u u' hP
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  have key : Transcendental (Qb p) u → V ∈ X.PP u {0} → (∀ᶠ z in cofinite, ∀ W ∈ X.PP u {z}, W ∈ X.PP t Bᶜ) →
      (∀ i, ∃ α β γ δ : Qb p, (c i).τ 0 * (X.c γ * u + X.c δ) = X.c α * u + X.c β ∧ (δ = 0 → β ≠ 0)) → ∃ i, V ∈ (c i).Y := fun tu hV h m => by
    have : ∃ᶠ z in 𝓝[≠] (0 : Qb p), ∃ i, ∃ W ∈ X.PP u {z}, W ∈ (c i).Y := ((h.filter_mono (nhdsNE_le_cofinite 0)).mono fun z h => by
      obtain ⟨W, hW⟩ := (((w.ev p X hp).2 u tu).2.1 z).1
      obtain ⟨i, k⟩ := Set.mem_iUnion.1 (cov ▸ h W hW)
      exact ⟨i, W, hW, Y0_subset_Y k⟩).frequently
    obtain ⟨i, k⟩ := frequently_exists.1 this
    obtain ⟨α, β, γ, δ, e, n⟩ := m i
    exact ⟨i, pc1 (c i) e n (k.filter_mono nhdsWithin_le_nhds) hV⟩
  rcases hP with ⟨hV, rfl, -⟩ | ⟨hV, hn, rfl, -⟩
  · set z := X.ev V t
    refine key (fun h => ht ?_) ⟨hV.1, sub_mem hV.2.1 (c_mem_valuationSubring hV.1 _), by simp [place_ev_sub hV.1 hV.2.1 (c_mem_valuationSubring hV.1 _), placeValue_const hV.1, z]⟩
      ((fB.image (· - z)).subset fun y hy => by_contra fun o => hy fun W hW => ?_) fun i => ?_
    · simpa using h.add (isAlgebraic_Qb_iff_mem_Cs.2 ⟨z, rfl⟩)
    · have m : t ∈ W := by simpa using add_mem hW.2.1 (c_mem_valuationSubring hW.1 z)
      exact ⟨hW.1, m, fun k => o ⟨_, k, by simpa [place_ev_sub hW.1 m (c_mem_valuationSubring hW.1 _), placeValue_const hW.1] using hW.2.2⟩⟩
    · obtain ⟨a, b, e⟩ := co i
      have b0 := coeff_ne_zero_of_transcendental ht e
      have := tower_tau_ne_zero (c i) 0
      rcases e with e | e
      · exact ⟨1, z - a, 0, b, by simp only [map_sub, map_one, map_zero]; linear_combination -e, fun h => (b0 h).elim⟩
      · exact ⟨0, b, 1, z - a, by simp only [map_sub, map_one, map_zero]; field_simp at e; linear_combination e, fun _ => b0⟩
  · refine key (fun h => ht (by simpa using h.inv)) ⟨hV, inv_mem_and_ev_inv_eq_zero_of_notMem hV hn⟩
      (((fB.image (·⁻¹)).insert 0).subset fun y hy => by_contra fun o => hy fun W hW => ?_) fun i => ?_
    · have e : X.ev W t⁻¹ = y := hW.2.2
      have := inv_mem_and_ev_inv hW.1 hW.2.1 fun z => o (.inl (e ▸ z))
      rw [inv_inv, e] at this
      exact ⟨hW.1, this.1, fun k => o (.inr ⟨_, k, by simp [this.2]⟩)⟩
    · obtain ⟨a, b, e⟩ := co i
      have := tower_tau_ne_zero (c i) 0
      rcases e with e | e
      · exact ⟨-a, 1, b, 0, by simp only [map_neg, map_one, map_zero]; field_simp; linear_combination -e, fun _ => one_ne_zero⟩
      · exact ⟨b, 0, -a, 1, by simp only [map_neg, map_one, map_zero]; field_simp at e ⊢; linear_combination e, fun h => (one_ne_zero h).elim⟩
theorem matrix_exp_of_pow_three_eq_zero {p : ℕ} [Fact p.Prime] {n : ℕ} {x : Matrix (Fin n) (Fin n) ℂ_[p]} (h : x ^ 3 = 0) : exp x = 1 + x + (2⁻¹ : ℂ_[p]) • x ^ 2 := by
  rw [exp_eq_tsum ℂ_[p]]
  refine (tsum_eq_sum (s := Finset.range 3) fun k hk => ?_).trans (by simp [Finset.sum_range_succ])
  rw [pow_eq_zero_of_le (by simpa using hk) h, smul_zero]
theorem matrix_exp_of_sq_eq_zero {p : ℕ} [Fact p.Prime] {n : ℕ} {x : Matrix (Fin n) (Fin n) ℂ_[p]} (h : x ^ 2 = 0) : exp x = 1 + x := by
  rw [matrix_exp_of_pow_three_eq_zero (by rw [pow_succ, h, zero_mul]), h, smul_zero, add_zero]
theorem map_exp_of_norm_le_inv_prime {p : ℕ} [Fact p.Prime] (ex : PadicExponential) (hp : p ≠ 2) {E E' : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Ring E'] [Algebra ℚ_[p] E']
    [TopologicalSpace E'] [IsTopologicalRing E'] [T2Space E'] (o : ‖(1 : E)‖ ≤ 1) (f : E →+* E') (hf : Continuous f) (q : ∀ (a : ℚ_[p]) y, f (a • y) = a • f y) {x : E} (h : ‖x‖ ≤ (p : ℝ)⁻¹) :
    f (exp x) = exp (f x) := by
  rw [← (((ex p E hp o).1 x x h h).1.map f hf).tsum_eq, exp_eq_tsum ℚ_[p]]
  simp [q]
end ProPGrothendieck.PadicSimpsonCocycles
