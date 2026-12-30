import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.MonomialGroup
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups

section
variable {F P : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group P] {n m : ℕ}
  {x : Fin n → F} {V : Subgroup F} {cu : Fin (m + 1) → Fin n} {τ : Fin (m + 1) → F}
  {μ : Fin (m + 1) → ℕ} {y : Fin (m + 1) → V}

theorem conjugator_eq_of_double_coset_eq (hC : CuspData x V cu τ μ y) (θ θ' : V →* P) (κ : Fin (m + 1) → P)
    (hκ : ∀ e, θ (y e) = κ e * θ' (y e) * (κ e)⁻¹) (e : Fin (m + 1)) (v v2 : V) (a a2 : ℕ)
    (h : (v : F) * τ e * x (cu e) ^ a = v2 * τ e * x (cu e) ^ a2) :
    θ v * κ e * (θ' v)⁻¹ = θ v2 * κ e * (θ' v2)⁻¹ := by
  wlog hle : a ≤ a2 generalizing v v2 a a2
  · exact (this v2 v a2 a h.symm (le_of_not_ge hle)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hy, _, hμ⟩ := hC.1 e
  have h1 : (v2 : F)⁻¹ * v = τ e * x (cu e) ^ d * (τ e)⁻¹ := by
    calc (v2 : F)⁻¹ * v = (v2 : F)⁻¹ * (v * τ e * x (cu e) ^ a) * (x (cu e) ^ a)⁻¹ * (τ e)⁻¹ := by
          group
      _ = (v2 : F)⁻¹ * (v2 * τ e * x (cu e) ^ (a + d)) * (x (cu e) ^ a)⁻¹ * (τ e)⁻¹ := by rw [h]
      _ = τ e * x (cu e) ^ d * (τ e)⁻¹ := by rw [pow_add]; group
  have h2 : τ e * x (cu e) ^ d * (τ e)⁻¹ ∈ V := by
    rw [← h1]; exact V.mul_mem (V.inv_mem v2.2) v.2
  obtain ⟨k, rfl⟩ := (hμ d).1 h2
  have hv : v = v2 * y e ^ k := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_pow]
    rw [hy, conj_pow, ← pow_mul, ← h1]; group
  rw [hv, map_mul, map_mul, map_pow, map_pow, hκ, conj_pow]
  group

theorem beta_exists (hC : CuspData x V cu τ μ y) (θ θ' : V →* P) (κ : Fin (m + 1) → P)
    (hκ : ∀ e, θ (y e) = κ e * θ' (y e) * (κ e)⁻¹) :
    ∃ b : Fin n → F → P, ∀ c s e (v : V) (a : ℕ), cu e = c → s = v * τ e * x c ^ a →
      b c s = θ v * κ e * (θ' v)⁻¹ := by
  have key : ∀ c s, ∃ b : P, ∀ e (v : V) (a : ℕ), cu e = c → s = v * τ e * x c ^ a →
      b = θ v * κ e * (θ' v)⁻¹ := by
    intro c s
    obtain ⟨e0, ⟨hc, v0, hv0, a0, h0⟩, hu⟩ := hC.2.2 c s
    refine ⟨θ ⟨v0, hv0⟩ * κ e0 * (θ' ⟨v0, hv0⟩)⁻¹, ?_⟩
    intro e v a hce hs
    obtain rfl : e = e0 := hu e ⟨hce, v, v.2, a, hs⟩
    subst hce
    exact conjugator_eq_of_double_coset_eq hC θ θ' κ hκ e ⟨v0, hv0⟩ v a0 a (h0.symm.trans hs)
  choose b hb using key
  exact ⟨b, hb⟩

variable (σ : F ⧸ V → F) (hσ : ∀ q, ((σ q : F) : F ⧸ V) = q)

theorem inducedActionCocycle_cusp_eq_conj (hC : CuspData x V cu τ μ y) (θ θ' : V →* P) (κ : Fin (m + 1) → P)
    (b : Fin n → F → P) (hb : ∀ c s e (v : V) (a : ℕ), cu e = c → s = v * τ e * x c ^ a →
      b c s = θ v * κ e * (θ' v)⁻¹) (c : Fin n) (q : F ⧸ V) :
    inducedActionCocycle V σ hσ θ (x c) q =
      b c (σ (x c • q))⁻¹ * inducedActionCocycle V σ hσ θ' (x c) q * (b c (σ q)⁻¹)⁻¹ := by
  obtain ⟨e, ⟨hce, v, hv, a, hs⟩, _⟩ := hC.2.2 c (σ q)⁻¹
  subst hce
  obtain ⟨hy, hpos, _⟩ := hC.1 e
  obtain ⟨j, hj⟩ : ∃ j, a + μ e = j + 1 := ⟨a + μ e - 1, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : V, w = ⟨_, inducedActionCocycle_mem V σ hσ (x (cu e)) q⟩ := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v1 : V, v1 = ⟨v, hv⟩ * (y e)⁻¹ := ⟨_, rfl⟩
  have hq : (σ q)⁻¹ = (v1 : F) * τ e * x (cu e) ^ (j + 1) := by
    rw [hs, ← hj]
    simp only [hv1, Subgroup.coe_mul, Subgroup.coe_inv, hy]
    rw [pow_add]; group
  have e3 : (v1 : F) * τ e * x (cu e) ^ j = (σ q)⁻¹ * (x (cu e))⁻¹ := by
    rw [hq, pow_succ]; group
  have hxq : (σ (x (cu e) • q))⁻¹ = ((w * v1 : V) : F) * τ e * x (cu e) ^ j := by
    rw [Subgroup.coe_mul, mul_assoc (w : F), mul_assoc (w : F), e3]
    simp only [hw]
    group
  rw [hb _ _ e v1 (j + 1) rfl hq, hb _ _ e (w * v1) j rfl hxq]
  have c1 : inducedActionCocycle V σ hσ θ (x (cu e)) q = θ w := by rw [hw]; rfl
  have c2 : inducedActionCocycle V σ hσ θ' (x (cu e)) q = θ' w := by rw [hw]; rfl
  rw [c1, c2, map_mul, map_mul]
  group
end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
