import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.AffineGroup

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem index_eq_prime_pow_of_pow_tendsto_one {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (h : ∀ x : P, ∀ W ∈ 𝓝 (1 : P), ∃ j : ℕ, x ^ (p ^ j) ∈ W) :
    ∀ N : Subgroup P, IsOpen (N : Set P) → N.Normal → ∃ k : ℕ, N.index = p ^ k := by
  intro N hN hn
  have : Finite (P ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have hp : IsPGroup p (P ⧸ N) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨j, hj⟩ := h x N (hN.mem_nhds N.one_mem)
    exact ⟨j, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hj⟩
  exact IsPGroup.iff_card.1 hp

theorem aff_pow (x : rootsOfUnityAffineGroup p n) :
    ∀ W ∈ 𝓝 (1 : rootsOfUnityAffineGroup p n), ∃ j : ℕ, x ^ (p ^ j) ∈ W := by
  intro W hW
  have hW' : W ∈ 𝓝 (((0 : ℂ_[p]), (1 : rootsOfUnity (p ^ n) ℂ_[p])) :
      ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p]) := hW
  obtain ⟨U, hU, Vs, hV, hUV⟩ := mem_nhds_prod_iff.1 hW'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set y := x ^ (p ^ n) with hy
  have hy2 : y.2 = 1 := by
    rw [hy, rootsOfUnityAffineGroup_pow_snd]
    exact Subtype.ext ((mem_rootsOfUnity _ _).1 x.2.2)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < ‖y.1‖ + 1))
    (padicComplex_norm_prime_lt_one₅ (p := p))
  refine ⟨n + k, ?_⟩
  have he : x ^ (p ^ (n + k)) = y ^ (p ^ k) := by rw [hy, pow_add, pow_mul]
  rw [he]
  apply hUV
  refine ⟨hball ?_, ?_⟩
  · rw [rootsOfUnityAffineGroup_pow_fst_of_snd_eq_one y hy2, Metric.mem_ball, dist_zero_right, norm_mul, Nat.cast_pow, norm_pow]
    have h1 : ‖(p : ℂ_[p])‖ ^ k * ‖y.1‖ ≤ ‖(p : ℂ_[p])‖ ^ k * (‖y.1‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : ‖(p : ℂ_[p])‖ ^ k * (‖y.1‖ + 1) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at hk
    linarith
  · show (y ^ p ^ k).2 ∈ Vs
    rw [rootsOfUnityAffineGroup_pow_snd, hy2, one_pow]
    exact mem_of_mem_nhds hV

theorem exists_pow_prime_pow_mem_nhds_affine_subgroup (K : Subgroup (rootsOfUnityAffineGroup p n)) (x : K) :
    ∀ W ∈ 𝓝 (1 : K), ∃ j : ℕ, x ^ (p ^ j) ∈ W := by
  intro W hW
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype (K : Set (rootsOfUnityAffineGroup p n)) 1 W).1 hW
  obtain ⟨j, hj⟩ := aff_pow (x : rootsOfUnityAffineGroup p n) u hu
  exact ⟨j, hsub (by simpa using hj)⟩

theorem sub_proP (K : Subgroup (rootsOfUnityAffineGroup p n)) [CompactSpace K] :
    ∀ N : Subgroup K, IsOpen (N : Set K) → N.Normal → ∃ k : ℕ, N.index = p ^ k :=
  index_eq_prime_pow_of_pow_tendsto_one (exists_pow_prime_pow_mem_nhds_affine_subgroup K)

theorem exists_pow_prime_pow_mem_of_mem_nhds_one (x : Multiplicative ℤ_[p]) :
    ∀ W ∈ 𝓝 (1 : Multiplicative ℤ_[p]), ∃ j : ℕ, x ^ (p ^ j) ∈ W := by
  intro W hW
  have hW' : (Multiplicative.ofAdd ⁻¹' W : Set ℤ_[p]) ∈ 𝓝 (0 : ℤ_[p]) := hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW'
  have hp1 : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
  refine ⟨k, ?_⟩
  have := hball (a := Multiplicative.toAdd (x ^ (p ^ k))) ?_
  · exact this
  rw [Metric.mem_ball, dist_zero_right, toAdd_pow, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
  calc ‖(p : ℤ_[p])‖ ^ k * ‖Multiplicative.toAdd x‖ ≤ ‖(p : ℤ_[p])‖ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ < ε := by rwa [mul_one]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂
