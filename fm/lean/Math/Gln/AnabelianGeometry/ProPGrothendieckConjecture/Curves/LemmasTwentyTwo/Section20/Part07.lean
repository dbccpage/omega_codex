import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers.R ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}
theorem norm_pow_apply_div_sub_div_pow_lt_one (hT : ∀ a, PadicElementCondition a → a ∈ K) (τ : Qb p ≃ₐ[K] Qb p) {c : Qb p} (c0 : c ≠ 0) (j : ℕ) : ‖(τ ^ j) c / c - (τ c / c) ^ j‖ < 1 := by
  have n1 : ∀ σ : Qb p ≃ₐ[K] Qb p, ‖σ c / c‖ = 1 := fun σ => by rw [norm_div, norm_algEquiv_apply_padicAlgCl, div_self (norm_ne_zero_iff.2 c0)]
  have t0 : τ c ≠ 0 := (map_ne_zero τ).2 c0
  induction j with
  | zero => simp [c0]
  | succ j ih =>
    have l := norm_add_lt_of_lt_of_lt (norm_galois_sub_lt_one_of_Te_mem hT τ (n1 (τ ^ j)).le) ih
    rw [show (τ ^ (j + 1)) c / c - (τ c / c) ^ (j + 1) = (τ ((τ ^ j) c / c) - (τ ^ j) c / c + ((τ ^ j) c / c - (τ c / c) ^ j)) * (τ c / c) by
      rw [pow_succ' τ, AlgEquiv.mul_apply, map_div₀, pow_succ (τ c / c)]
      generalize (τ c / c) ^ j = w
      field_simp
      ring, norm_mul, n1, mul_one]
    exact l
theorem norm_iterate_div_sub_inv_zpow_lt_one (hT : ∀ a, PadicElementCondition a → a ∈ K) (τ : Qb p ≃ₐ[K] Qb p) {c δ ω : Qb p} {g : ℕ} {x : ℤ} (c0 : c ≠ 0) (ω1 : ‖ω‖ = 1) (hδ : τ δ = ω * δ)
    (u1 : ‖c ^ g * δ ^ x‖ = 1) : ‖(τ ^ g) c / c - (ω ^ x)⁻¹‖ < 1 := by
  have ω0 : ω ^ x ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.1 (by rw [ω1]; exact one_ne_zero))
  have l := norm_galois_sub_lt_one_of_Te_mem hT τ u1.le
  rw [show τ (c ^ g * δ ^ x) - c ^ g * δ ^ x = ((τ c / c) ^ g - (ω ^ x)⁻¹) * ω ^ x * (c ^ g * δ ^ x) by
    rw [map_mul, map_pow, map_zpow₀, hδ, mul_zpow, div_pow]
    have := pow_ne_zero g c0
    generalize ω ^ x = w at ω0
    generalize c ^ g = w' at this
    field_simp, norm_mul, norm_mul, u1, norm_zpow, ω1, one_zpow, mul_one, mul_one] at l
  have := norm_add_lt_of_lt_of_lt (norm_pow_apply_div_sub_div_pow_lt_one hT τ c0 g) l
  rwa [sub_add_sub_cancel] at this
theorem mem_centralizer_range_of_mapClusterPt_pow (Y : A.P.Su p) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (i : Y.Q →* G) (c : Continuous i) (j : Function.Injective i)
    (n : i.range.Normal) {γ δ : G} (zc : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, ∀ q q', i q' = γ * i q * γ⁻¹ → φ q' = φ q) (d : MapClusterPt δ atTop fun k : ℕ => γ ^ p ^ k) : δ ∈ Subgroup.centralizer (i.range : Set G) := by
  have em := (c.isClosedEmbedding j).isEmbedding
  choose a ha using fun (γ : G) q => n.conj_mem _ ⟨q, rfl⟩ γ
  have ac : ∀ γ, Continuous (a γ) := fun γ => em.continuous_iff.2 (by
    rw [show i ∘ a γ = _ from funext (ha γ)]; exact (continuous_const.mul c).mul continuous_const)
  let z : Y.Q ≃ₜ* Y.Q := ⟨⟨⟨a γ, a γ⁻¹, fun q => j (by simp [ha, mul_assoc]), fun q => j (by simp [ha, mul_assoc])⟩, fun q r => j (by simp [ha, mul_assoc])⟩, ac γ, ac γ⁻¹⟩
  have zi : ∀ k q, i (z^[k] q) = γ ^ k * i q * (γ ^ k)⁻¹ := fun k q => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', show i (z _) = _ from ha γ _, ih, pow_succ']; group
  replace zc : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, ∀ q, φ (z q) = φ q := fun φ h q => zc φ h q _ (ha γ q)
  rintro _ ⟨q, rfl⟩
  by_contra t
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (i q)⁻¹ * (δ * i q * δ⁻¹))) fun s =>
    t (by rw [← mul_inv_eq_iff_eq_mul.1 (inv_mul_eq_one.1 (Eq.symm s)).symm])
  obtain ⟨l, s⟩ := Y.pro (W.toOpenSubgroup.comap i c)
  have r := FreeQuotientUniqueCurveFinGen.A.map_iterate_prime_pow_eq_of_pGroup z zc l (Y.Q ⧸ W.toSubgroup.comap i) s (QuotientGroup.mk' (W.toSubgroup.comap i)) (by rw [QuotientGroup.ker_mk']; exact W.isOpen.preimage c)
  refine w ((W.toOpenSubgroup.isClosed.preimage (f := fun g => (i q)⁻¹ * (g * i q * g⁻¹)) (by fun_prop)).mem_of_mapClusterPt d ((eventually_ge_atTop l).mono fun k b => ?_)) rfl
  obtain ⟨b, s⟩ := pow_dvd_pow p b
  have : ∀ b q, QuotientGroup.mk' (W.toSubgroup.comap i) (z^[p ^ l * b] q) = QuotientGroup.mk' _ q := fun b q => by
    induction b with
    | zero => rfl
    | succ b ih => rw [mul_add_one, add_comm, Function.iterate_add_apply, r, ih]
  have := QuotientGroup.eq.1 (this b q).symm
  rwa [Subgroup.mem_comap, map_mul, map_inv, zi, ← s] at this
end ProPGrothendieck.CurveTowers.V
