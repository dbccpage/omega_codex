import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ExponentialSumTransport
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
variable {Om : Type} [Field Om]
def hasIntegralScaledCoeffs (d a : ℕ) (f : Omˣ →₀ Om) : Prop := ∀ (x : Omˣ) (δ : Om), δ ^ d = x → ∃ u, IsIntegral ℤ u ∧ f x = δ ^ a * u
theorem norm_eq_one_of_norm_pow_eq_one {z : ℂ} {n : ℕ} (hn : 1 ≤ n) (h : ‖z ^ n‖ = 1) : ‖z‖ = 1 := by
  rw [norm_pow] at h; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
theorem exists_finite_monomials_of_mul_pow_eq_expSum [IsAlgClosed Om] (e4 : E4) (e0 : Om ≃+* ℂ) (f : Omˣ →₀ Om) (hf : ∀ x ∈ f.support, ∀ io : Om →+* ℂ, ‖io x‖ = 1) (T : Finset ℝ)
    (hT : Tendsto (fun k => ∏ t ∈ T, (‖e0 (ev f k)‖ - t)) atTop (𝓝 0)) (a d t : ℕ) (hd : 1 ≤ d) (ht : 1 ≤ t) (c : Om) (hc : c ≠ 0) :
    ∃ P : Set (Om × Om), P.Finite ∧ (∀ q ∈ P, ∀ io : Om →+* ℂ, ‖io q.2‖ = 1) ∧
      ∀ k μ, μ ≠ 0 → c * μ ^ t = ev f k → ∃ q ∈ P, μ = q.1 * q.2 ^ (a + d * k) := by
  obtain ⟨g, g1, -, g3⟩ := exists_expSum_map_ringHom (e0 : Om →+* ℂ) f
  obtain ⟨d', hd', H⟩ := e4 g T (fun y hy => by obtain ⟨x, hx, rfl⟩ := g3 y hy; exact hf x hx (e0 : Om →+* ℂ)) (by simpa [g1] using hT)
  choose w y h1 _ h3 using H
  have hr : ∀ x : Om, ∃ δ, δ ^ (d * t) = x := fun x => IsAlgClosed.exists_pow_nat_eq x (Nat.mul_pos hd ht)
  choose δ hδ using hr
  refine ⟨⋃ b ∈ Finset.range d', ⋃ x ∈ f.support, (fun κ => (κ, δ x)) '' ((Polynomial.nthRoots t (e0.symm (w b) / c / δ x ^ (a * t))).toFinset : Set Om), ?_, ?_, ?_⟩
  · exact Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ => Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ => (Finset.finite_toSet _).image _
  · intro q hq io
    simp only [Set.mem_iUnion] at hq
    obtain ⟨b, -, x, hx, κ, -, rfl⟩ := hq
    refine norm_eq_one_of_norm_pow_eq_one (Nat.mul_pos hd ht) ?_
    rw [← map_pow, hδ]; exact hf x hx io
  · intro k μ hμ h
    have h4 := h3 (k % d') (k / d')
    rw [Nat.mod_add_div, g1, ← h] at h4
    have hw : w (k % d') ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h4; simp [hc, hμ] at h4
    obtain ⟨x, hx, hy⟩ := g3 _ ((h1 _).resolve_left hw)
    have h5 : c * μ ^ t = e0.symm (w (k % d')) * (x : Om) ^ k := by
      apply e0.injective; rw [hy] at h4; simpa using h4
    have h0 : δ x ≠ 0 := by
      intro h0; have := hδ x; rw [h0, zero_pow (Nat.mul_pos hd ht).ne'] at this; exact x.ne_zero this.symm
    refine ⟨(μ / δ x ^ (a + d * k), δ x), ?_, by simp only; field_simp⟩
    simp only [Set.mem_iUnion]
    refine ⟨k % d', Finset.mem_range.2 (Nat.mod_lt _ hd'), x, hx, _, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots ht]
    have : (x : Om) ^ k = δ x ^ (d * t * k) := by rw [pow_mul, hδ]
    rw [this] at h5
    rw [div_pow]
    field_simp
    linear_combination (δ x ^ (a * t)) * h5
theorem embedding_norm_eq_one_and_norm_coeff_le (e1 : E1) (e3 : E3) {ι η : Type} [Fintype ι] [Fintype η] (μ : ℕ → η → ι → Om) (c : η → Om) (d n₀ s p a : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n₀)
    (io : Om →+* ℂ) (hfr : ∀ n, n₀ ≤ n → ∃ De ∈ unitModulusGeometricSums, De 0 ≠ 0 ∧ ∀ i ρ, (fun m => De m * io (μ (n * (1 + d * m)) i ρ)) ∈ unitModulusGeometricSums)
    (hno : ∀ i, Tendsto (fun n => ∑ ρ, ‖io (μ n i ρ)‖ ^ 2) atTop (𝓝 1)) (σ ρ' ρ : ι) (f : Omˣ →₀ Om)
    (hf : ∀ k, n₀ ≤ a + d * k → ∑ i, c i * (μ (a + d * k) i σ * (μ (a + d * k) i ρ' ^ s * μ (a + d * k) i ρ ^ (s + p))) = ev f k)
    (ε : ℝ) (hε : ∑ i, ‖io (c i)‖ * (if ρ' = ρ then 1 else 1 / 2) ^ s < ε) : ∀ x ∈ f.support, ‖io x‖ = 1 ∧ ‖io (f x)‖ ≤ ε := by
  obtain ⟨g, g1, g2, -⟩ := exists_expSum_map_ringHom io f
  set r : ℝ := if ρ' = ρ then 1 else 1 / 2 with hr
  set M : ℕ → η → ℝ := fun n i => ∑ ρ, ‖io (μ n i ρ)‖ ^ 2 with hM
  have m1 : ∀ n i ρ, ‖io (μ n i ρ)‖ ^ 2 ≤ M n i := fun n i ρ =>
    Finset.single_le_sum (f := fun ρ => ‖io (μ n i ρ)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ _)
  have m2 : ∀ n i ρ, ‖io (μ n i ρ)‖ ≤ √(M n i) := fun n i ρ => Real.le_sqrt_of_sq_le (m1 n i ρ)
  have m3 : ∀ n i, ‖io (μ n i ρ')‖ * ‖io (μ n i ρ)‖ ≤ r * M n i := by
    intro n i
    by_cases h : ρ' = ρ
    · have := m1 n i ρ; simp only [hr, h, if_true]; linarith
    · have : ∑ x ∈ ({ρ', ρ} : Finset ι), ‖io (μ n i x)‖ ^ 2 ≤ M n i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      rw [Finset.sum_pair h] at this
      simp only [hr, h, if_false]; nlinarith [sq_nonneg (‖io (μ n i ρ')‖ - ‖io (μ n i ρ)‖)]
  have hl : Tendsto (fun n => ∑ i, ‖io (c i)‖ * (√(M n i) * ((r * M n i) ^ s * √(M n i) ^ p))) atTop (𝓝 (∑ i, ‖io (c i)‖ * r ^ s)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    simpa using (hno i).sqrt.mul ((((hno i).const_mul r).pow s).mul ((hno i).sqrt.pow p))
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (hl.eventually_lt_const hε)
  have hk : ∀ k, k ≤ a + d * k := fun k => by nlinarith
  have := norm_eq_one_and_norm_coeff_le_of_mem_support e1 e3 g ε (n₀ + n₁) (fun k h => ?_) (fun k h => ?_)
  · intro x hx
    have h := this (Units.map (io : Om →* ℂ) x) (by rw [Finsupp.mem_support_iff, g2]; simpa using hx)
    rw [g2] at h; exact h
  · have := hk k
    rw [g1, ← hf k (by omega), map_sum]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (h1 (a + d * k) (by omega)).le)
    simp only [map_mul, map_pow, norm_mul, norm_pow, pow_add]
    rw [← mul_assoc (_ ^ s), ← mul_pow]
    have := le_trans (by positivity) (m3 (a + d * k) i)
    gcongr _ * (?_ * (?_ ^ s * ?_ ^ p))
    exacts [m2 _ _ _, m3 _ _, m2 _ _ _]
  · have := hk k
    obtain ⟨De, hD, h0, H⟩ := hfr (a + d * k) (by omega)
    refine ⟨De * (De ^ s * De ^ (s + p)), mul_mem hD (mul_mem (pow_mem hD _) (pow_mem hD _)), a + d * k, by omega, by simp [h0], ?_⟩
    convert unitModulusGeometricSums.sum_mem (t := Finset.univ) fun i _ => unitModulusGeometricSums.smul_mem (mul_mem (H i σ) (mul_mem (pow_mem (H i ρ') s) (pow_mem (H i ρ) (s + p)))) (io (c i)) using 1
    ext m
    have e : a + d * (k + (a + d * k) * m) = (a + d * k) * (1 + d * m) := by ring
    rw [g1, ← hf _ (by rw [e]; nlinarith [Nat.zero_le ((a + d * k) * (d * m))]), e]
    simp only [map_sum, map_mul, map_pow, Finset.mul_sum, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
end PadicSections.G.FunctionFieldLanglands
