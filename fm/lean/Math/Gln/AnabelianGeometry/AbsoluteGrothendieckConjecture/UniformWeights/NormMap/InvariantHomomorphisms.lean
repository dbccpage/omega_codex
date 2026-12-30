import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.ExtensionAfterMultiplication

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V W N N' : Subgroup F}
  (ch : V →* Multiplicative (ZMod p)) (hiff : ∀ v : V, (v : F) ∈ W ↔ ch v = 1) (hWV : W ≤ V)
include hiff hWV

theorem nr_ext_hom {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) (hNW : N ≤ W) {x : F} (hxV : x ∈ V)
    (hxW : x ∉ W) (hinv : ∀ y ∈ W, l (x * y * x⁻¹) = l y) : IsContinuousHomKilling p V N (fun v => l (v ^ p)) := by
  have hW : ∀ k : ℕ, ∀ y ∈ W, x ^ k * y * (x ^ k)⁻¹ ∈ W := fun k y hy =>
    nr_norm p ch hiff (V.pow_mem hxV k) hWV hy
  have hxp : x ^ p ∈ W := pow_prime_mem_of_mem p ch hiff hxV
  refine ⟨⟨?_, fun v hv v' hv' => ?_⟩, fun y hy => ?_⟩
  · exact hl.1.1.comp (continuous_pow p).continuousOn (fun v hv => pow_prime_mem_of_mem p ch hiff hv)
  · obtain ⟨j, hj⟩ := nr_dec p ch hiff hxV hxW hv
    obtain ⟨j', hj'⟩ := nr_dec p ch hiff hxV hxW hv'
    have hc := hW j _ hj'
    have e : v * v' * (x ^ (j + j'))⁻¹ =
        (v * (x ^ j)⁻¹) * (x ^ j * (v' * (x ^ j')⁻¹) * (x ^ j)⁻¹) := by
      rw [pow_add]; group
    have hm : v * v' * (x ^ (j + j'))⁻¹ ∈ W := by rw [e]; exact W.mul_mem hj hc
    simp only
    rw [invariant_hom_pow_prime p hl.1 hW hinv hxp hm, invariant_hom_pow_prime p hl.1 hW hinv hxp hj, invariant_hom_pow_prime p hl.1 hW hinv hxp hj', e,
      hl.1.2 _ hj _ hc, nr_inv_pow p hl.1 hW hinv _ _ hj']
    push_cast; ring
  · simp only
    rw [isHom_map_pow₂ p hl.1 (hNW hy), hl.2 y hy, mul_zero]

theorem nr_kill {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) (hNW : N ≤ W) {x : F} (hxV : x ∈ V)
    (hxW : x ∉ W) (hinv : ∀ y ∈ W, l (x * y * x⁻¹) = l y)
    (hH : ∀ l : F → ℤ_[p], IsContinuousHomKilling p V N l → IsContinuousHomKilling p V N' l) : ∀ y ∈ N', y ∈ W → l y = 0 := by
  intro y hy hyW
  have := (hH _ (nr_ext_hom p ch hiff hWV hl hNW hxV hxW hinv)).2 y hy
  simp only at this
  rw [isHom_map_pow₂ p hl.1 hyW] at this
  exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

omit hiff in
def nr_res {Γ : Type} [Group Γ] (π : V →* Γ) : W →* Γ := π.comp (Subgroup.inclusion hWV)

omit hiff in
theorem nr_res_apply {Γ : Type} [Group Γ] (π : V →* Γ) (w : W) :
    nr_res hWV π w = π ⟨w, hWV w.2⟩ := rfl

theorem nr_res_quo {Γ : Type} [Group Γ] [TopologicalSpace Γ] {π : V →* Γ} (hQ : Quo V N' π)
    (hN'V : N' ≤ V) (hN'W : ¬ N' ≤ W) : Quo W (N' ⊓ W) (nr_res hWV π) := by
  refine ⟨?_, fun γ => ?_, fun w => ?_⟩
  · show Continuous fun w : W => π ⟨w, hWV w.2⟩
    exact hQ.1.comp (continuous_subtype_val.subtype_mk _)
  · obtain ⟨v, rfl⟩ := hQ.2.1 γ
    obtain ⟨n0, hn0, hn0W⟩ := Set.not_subset.mp hN'W
    obtain ⟨j, hj⟩ := nr_dec p ch hiff (hN'V hn0) hn0W v.2
    refine ⟨⟨_, hj⟩, ?_⟩
    rw [nr_res_apply]
    have h1 : π ⟨n0, hN'V hn0⟩ = 1 := (hQ.2.2 _).mpr hn0
    have : (⟨v * (n0 ^ j)⁻¹, hWV hj⟩ : V) = v * (⟨n0, hN'V hn0⟩ ^ j)⁻¹ := rfl
    rw [this, map_mul, map_inv, map_pow, h1]
    simp
  · rw [nr_res_apply, hQ.2.2]
    exact ⟨fun h => ⟨h, w.2⟩, fun h => h.1⟩

theorem nr_desc {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T2Space Γ] [CompactSpace W]
    {π : V →* Γ} (hQ : Quo V N' π) (hN'V : N' ≤ V) (hN'W : ¬ N' ≤ W) {l : F → ℤ_[p]}
    (hl : IsHom p W l) (hk : ∀ y ∈ N', y ∈ W → l y = 0) :
    ∃ μ : Γ → ℤ_[p], IsHom p ⊤ μ ∧ ∀ w : W, l w = μ (nr_res hWV π w) :=
  nr_down p (nr_res_quo p ch hiff hWV hQ hN'V hN'W) ⟨hl, fun y hy => hk y hy.1 hy.2⟩

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
