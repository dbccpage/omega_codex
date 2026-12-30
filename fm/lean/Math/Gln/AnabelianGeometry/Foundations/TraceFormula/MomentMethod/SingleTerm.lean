import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.CoefficientIntegrality
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
variable {Om : Type} [Field Om]
theorem tendsto_prod_sub_limits_zero {η : Type} [Fintype η] (X : ℕ → ℝ) (Y : η → ℕ → ℝ) (y : η → ℝ) (hY : ∀ i, Tendsto (Y i) atTop (𝓝 (y i)))
    (h : ∀ᶠ k in atTop, ∃ i, X k = Y i k) : Tendsto (fun k => ∏ t ∈ Finset.univ.image y, (X k - t)) atTop (𝓝 0) := by
  have h1 : ∀ i, Tendsto (fun k => ∏ t ∈ Finset.univ.image y, (Y i k - t)) atTop (𝓝 0) := fun i => by
    have := tendsto_finsetProd (Finset.univ.image y) fun t _ => (hY i).sub_const t
    rwa [Finset.prod_eq_zero (Finset.mem_image_of_mem y (Finset.mem_univ i)) (sub_self _)] at this
  intro U hU
  have : ∀ᶠ k in atTop, ∀ i, (∏ t ∈ Finset.univ.image y, (Y i k - t)) ∈ U := eventually_all.2 fun i => h1 i hU
  rw [mem_map]
  filter_upwards [this, h] with k a ⟨i, b⟩
  have := a i
  rw [← b] at this
  exact this
theorem exists_finite_unit_modulus_pairs [IsAlgClosed Om] (e1 : E1) (e3 : E3) (e4 : E4) (e0 : Om ≃+* ℂ)
    (hsm : ∀ u : Om, IsIntegral ℤ u → (∀ io : Om →+* ℂ, ‖io u‖ < 1) → u = 0)
    {ι η : Type} [Fintype ι] [Fintype η] (μ : ℕ → η → ι → Om) (c : η → Om) (d n₀ s p : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n₀) (hc : ∀ i, c i ≠ 0)
    (hfr : ∀ io : Om →+* ℂ, ∀ n, n₀ ≤ n → ∃ De ∈ unitModulusGeometricSums, De 0 ≠ 0 ∧ ∀ i ρ, (fun m => De m * io (μ (n * (1 + d * m)) i ρ)) ∈ unitModulusGeometricSums)
    (hno : ∀ io : Om →+* ℂ, ∀ i, Tendsto (fun n => ∑ ρ, ‖io (μ n i ρ)‖ ^ 2) atTop (𝓝 1))
    (hin : ∀ n, n₀ ≤ n → ∀ w : η → Om, (∀ ρ, ∑ i, w i * μ n i ρ = 0) → ∀ i, w i = 0)
    (hep : ∀ a σ ρ' ρ, ∃ f, hasIntegralScaledCoeffs d a f ∧ ∀ k, n₀ ≤ a + d * k →
      ∑ i, c i * (μ (a + d * k) i σ * (μ (a + d * k) i ρ' ^ s * μ (a + d * k) i ρ ^ (s + p))) = ev f k)
    (hs : ∀ io : Om →+* ℂ, ∑ i, ‖io (c i)‖ * (1 / 2) ^ s < 1) (i₀ : η) :
    ∃ P : Set (Om × Om), P.Finite ∧ (∀ q ∈ P, ∀ io : Om →+* ℂ, ‖io q.1‖ = 1 ∧ ‖io q.2‖ = 1) ∧
      ∀ᶠ n in atTop, ∃ ρ, ∃ q ∈ P, μ n i₀ ρ = q.1 * q.2 ^ n ∧ ∀ ρ', ρ' ≠ ρ → μ n i₀ ρ' = 0 := by
  choose f hI hf using hep
  have z1 : ∀ a σ ρ' ρ, ρ' ≠ ρ → f a σ ρ' ρ = 0 := by
    intro a σ ρ' ρ h
    ext x
    by_contra hx
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (x : Om) hd
    obtain ⟨u, hu, e⟩ := hI a σ ρ' ρ x δ hδ
    have : u = 0 := hsm u hu fun io => by
      obtain ⟨ε, a1, a2⟩ := exists_between (hs io)
      obtain ⟨b1, b2⟩ := embedding_norm_eq_one_and_norm_coeff_le e1 e3 μ c d n₀ s p a hd hn io (hfr io) (hno io) σ ρ' ρ _ (hf a σ ρ' ρ) ε (by simpa [h] using a1) x (Finsupp.mem_support_iff.2 hx)
      have : ‖io δ‖ = 1 := norm_eq_one_of_norm_pow_eq_one hd (by rw [← map_pow, hδ, b1])
      rw [e, map_mul, map_pow, norm_mul, norm_pow, this] at b2
      simp at b2; linarith
    simp [e, this] at hx
  have z2 : ∀ n, n₀ ≤ n → ∀ i, ∃ ρ, μ n i ρ ≠ 0 ∧ ∀ ρ', ρ' ≠ ρ → μ n i ρ' = 0 := by
    intro n h i
    have : ∃ ρ, μ n i ρ ≠ 0 := by
      by_contra! h0
      simpa using hin n h (Pi.single i 1) (fun ρ => by simp [Pi.single_apply, h0]) i
    obtain ⟨ρ, hρ⟩ := this
    refine ⟨ρ, hρ, fun ρ' h' => ?_⟩
    have := hin n h (fun i => c i * (μ n i ρ' ^ s * μ n i ρ ^ (s + p))) (fun σ => by
      have := hf n σ ρ' ρ 0 (by simpa using h)
      rw [z1 n σ ρ' ρ h'] at this
      simp only [mul_zero, add_zero, ev, Finsupp.sum_zero_index] at this
      rw [← this]; exact Finset.sum_congr rfl fun _ _ => by ring) i
    simp [hc, hρ] at this; exact this.1
  have z3 : ∀ n, n₀ ≤ n → ∀ i ρ, μ n i ρ ≠ 0 → ∀ ρ', ρ' ≠ ρ → μ n i ρ' = 0 := by
    intro n h i ρ h1
    obtain ⟨ρ₁, -, h2⟩ := z2 n h i
    obtain rfl : ρ = ρ₁ := by by_contra h3; exact h1 (h2 ρ h3)
    exact h2
  have z4 : ∀ n, n₀ ≤ n → ∀ i ρ, μ n i ρ ≠ 0 → ∀ i', i' ≠ i → μ n i' ρ = 0 := by
    intro n h i ρ h1 i' hi
    by_contra h2
    have := hin n h (Pi.single i (μ n i' ρ) - Pi.single i' (μ n i ρ)) (fun σ => by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases h3 : σ = ρ
      · rw [h3]; ring
      · rw [z3 n h i ρ h1 σ h3, z3 n h i' ρ h2 σ h3]; ring) i
    simp [hi.symm] at this; exact h2 this
  have z5 : ∀ a k, n₀ ≤ a + d * k → ∀ i ρ, μ (a + d * k) i ρ ≠ 0 → c i * μ (a + d * k) i ρ ^ (1 + (s + (s + p))) = ev (f a ρ ρ ρ) k := by
    intro a k h i ρ h1
    rw [← hf a ρ ρ ρ k h, Finset.sum_eq_single i (fun i' _ hi => by simp [z4 _ h i ρ h1 i' hi]) (by simp)]; ring
  have z6 : ∀ (io : Om →+* ℂ) n, n₀ ≤ n → ∀ i ρ, μ n i ρ ≠ 0 → √(∑ ρ, ‖io (μ n i ρ)‖ ^ 2) = ‖io (μ n i ρ)‖ := by
    intro io n h i ρ h1
    rw [Finset.sum_eq_single ρ (fun ρ' _ h' => by simp [z3 n h i ρ h1 ρ' h']) (by simp), Real.sqrt_sq (norm_nonneg _)]
  have z7 : ∀ a ρ, ∃ P : Set (Om × Om), P.Finite ∧ (∀ q ∈ P, ∀ io : Om →+* ℂ, ‖io q.2‖ = 1) ∧
      ∀ k m, m ≠ 0 → c i₀ * m ^ (1 + (s + (s + p))) = ev (f a ρ ρ ρ) k → ∃ q ∈ P, m = q.1 * q.2 ^ (a + d * k) := by
    intro a ρ
    have ht : Tendsto (fun k => a + d * k) atTop atTop := tendsto_atTop_mono (fun m => by show m ≤ _; nlinarith) tendsto_id
    refine exists_finite_monomials_of_mul_pow_eq_expSum e4 e0 _ (fun x hx io => (embedding_norm_eq_one_and_norm_coeff_le e1 e3 μ c d n₀ s p a hd hn io (hfr io) (hno io) ρ ρ ρ _ (hf a ρ ρ ρ) _ (lt_add_one _) x hx).1) _
      (tendsto_prod_sub_limits_zero (η := Option η) _ (fun o k => o.elim 0 fun i => ‖e0 (c i)‖ * √(∑ ρ, ‖(e0 : Om →+* ℂ) (μ (a + d * k) i ρ)‖ ^ 2) ^ (1 + (s + (s + p))))
        (fun o => o.elim 0 fun i => ‖e0 (c i)‖ * √1 ^ (1 + (s + (s + p)))) ?_ ?_) a d _ hd (by omega) _ (hc i₀)
    · rintro (_ | i)
      · exact tendsto_const_nhds
      · exact (((hno e0 i).comp ht).sqrt.pow _).const_mul _
    · filter_upwards [ht.eventually_ge_atTop n₀] with k hk
      by_cases h : ∃ i, μ (a + d * k) i ρ ≠ 0
      · obtain ⟨i, h⟩ := h
        refine ⟨some i, ?_⟩
        simp only [Option.elim]
        rw [z6 _ _ hk i ρ h, ← z5 a k hk i ρ h]; simp
      · push Not at h
        exact ⟨none, by simp [← hf a ρ ρ ρ k hk, h]⟩
  choose P P1 P2 P3 using z7
  have Pf : (⋃ a ∈ Finset.range d, ⋃ ρ, P a ρ).Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ => Set.finite_iUnion fun _ => P1 _ _
  have P4 : ∀ q ∈ (⋃ a ∈ Finset.range d, ⋃ ρ, P a ρ), ∀ io : Om →+* ℂ, ‖io q.2‖ = 1 := by
    intro q hq; simp only [Set.mem_iUnion] at hq; obtain ⟨a, -, ρ, h⟩ := hq; exact P2 a ρ q h
  refine ⟨{q ∈ (⋃ a ∈ Finset.range d, ⋃ ρ, P a ρ) | ∀ io : Om →+* ℂ, ‖io q.1‖ = 1}, Pf.sep _, fun q hq io => ⟨hq.2 io, P4 q hq.1 io⟩, ?_⟩
  have : ∀ᶠ n in atTop, ∀ q ∈ (⋃ a ∈ Finset.range d, ⋃ ρ, P a ρ),
      (∀ io : Om →+* ℂ, √(∑ ρ, ‖io (μ n i₀ ρ)‖ ^ 2) = ‖io q.1‖) → ∀ io : Om →+* ℂ, ‖io q.1‖ = 1 := by
    refine (eventually_all_finite Pf).2 fun q _ => ?_
    by_cases h : ∀ io : Om →+* ℂ, ‖io q.1‖ = 1
    · exact Eventually.of_forall fun _ _ => h
    · push Not at h
      obtain ⟨io, h⟩ := h
      filter_upwards [(hno io i₀).sqrt.eventually_ne (show √1 ≠ ‖io q.1‖ by simpa using h.symm)] with n h1 h2
      exact absurd (h2 io) h1
  filter_upwards [this, eventually_ge_atTop n₀] with n h1 h2
  obtain ⟨ρ, a1, a2⟩ := z2 n h2 i₀
  have e := Nat.mod_add_div n d
  have := P3 (n % d) ρ (n / d) _ (by rw [e]; exact a1) (z5 _ _ (by omega) i₀ ρ (by rw [e]; exact a1))
  rw [e] at this
  obtain ⟨q, hq, e2⟩ := this
  have hq' : q ∈ (⋃ a ∈ Finset.range d, ⋃ ρ, P a ρ) := by
    simp only [Set.mem_iUnion]; exact ⟨_, Finset.mem_range.2 (Nat.mod_lt _ hd), ρ, hq⟩
  refine ⟨ρ, q, ⟨hq', h1 q hq' fun io => ?_⟩, e2, a2⟩
  rw [z6 io n h2 i₀ ρ a1, e2]; simp [P4 q hq' io]
end PadicSections.G.FunctionFieldLanglands
