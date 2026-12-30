import Mathlib

namespace PadicSections
namespace G

theorem exists_sylow_normalizer_sup_eq_top {G' : Type} [Group G'] (r : ℕ) [hr : Fact r.Prime] (V W : Subgroup G')
    [V.Normal] [W.Normal] [Finite (G' ⧸ W)] (hWV : W ≤ V) (y₀ : G') (hy : y₀ ∈ V)
    (k : ℕ) (hk : y₀ ^ (r ^ k) ∈ W) :
    ∃ P : Subgroup G', W ≤ P ∧ P ≤ V ∧ y₀ ∈ P ∧ Subgroup.normalizer (P : Set G') ⊔ V = ⊤ := by
  classical
  let f : G' →* G' ⧸ W := QuotientGroup.mk' W
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective W
  let Vb : Subgroup (G' ⧸ W) := V.map f
  have hVb : Vb.Normal := Subgroup.Normal.map inferInstance f hf
  let yb : Vb := ⟨f y₀, Subgroup.mem_map_of_mem f hy⟩
  have hyb : yb ^ (r ^ k) = 1 := by
    apply Subtype.ext
    simp only [yb, Subgroup.coe_pow, OneMemClass.coe_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hk
  have hpg : IsPGroup r (Subgroup.zpowers yb) := by
    intro z
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 z.2
    refine ⟨k, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, OneMemClass.coe_one, ← hj]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hyb, one_zpow]
  obtain ⟨S, hS⟩ := hpg.exists_le_sylow
  let S' : Subgroup (G' ⧸ W) := (S : Subgroup Vb).map Vb.subtype
  have hFr : Subgroup.normalizer (S' : Set (G' ⧸ W)) ⊔ Vb = ⊤ := Sylow.normalizer_sup_eq_top S
  refine ⟨S'.comap f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    show f x ∈ S'
    rw [show f x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact S'.one_mem
  · intro x hx
    obtain ⟨z, -, hz⟩ := hx
    obtain ⟨v, hv, hvz⟩ := z.2
    have : f x = f v := by rw [← hz, hvz]; rfl
    have hm : x⁻¹ * v ∈ W := by
      rw [← QuotientGroup.eq]; exact this
    have := V.mul_mem (hWV hm) (V.inv_mem hv)
    simpa using V.inv_mem this
  · show f y₀ ∈ S'
    exact ⟨yb, hS (Subgroup.mem_zpowers yb), rfl⟩
  · have hN : Subgroup.normalizer ((S'.comap f : Subgroup G') : Set G') =
        (Subgroup.normalizer (S' : Set (G' ⧸ W))).comap f :=
      (Subgroup.comap_normalizer_eq_of_surjective S' hf).symm
    have hV : V = Vb.comap f := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
      exact (sup_eq_left.2 hWV).symm
    rw [hN, hV, Subgroup.comap_sup_eq (f := f) _ _ hf, hFr, Subgroup.comap_top]

end G
end PadicSections
