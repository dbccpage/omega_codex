import Mathlib

namespace PadicSections
namespace G

theorem frattini_normalizer_sup_eq_top {G' : Type} [Group G'] (r : ℕ) (hr : r.Prime) (P W V : Subgroup G')
    [W.Normal] [V.Normal] (hWP : W ≤ P) (hPV : P ≤ V) (hk : ∃ k : ℕ, W.relIndex P = r ^ k)
    (hidx : ¬ r ∣ P.index) : Subgroup.normalizer (P : Set G') ⊔ V = ⊤ := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk⟩ := hk
  have hPi : P.index ≠ 0 := fun h => hidx (h ▸ dvd_zero r)
  have hWi : W.index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index hWP, hk]
    exact mul_ne_zero (pow_ne_zero _ hr.ne_zero) hPi
  have : W.FiniteIndex := ⟨hWi⟩
  set f := QuotientGroup.mk' W with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective W
  have hker : f.ker = W := QuotientGroup.ker_mk' W
  set Vb := V.map f
  set Pb := P.map f
  have : Vb.Normal := Subgroup.Normal.map inferInstance f hsurj
  have hPbV : Pb ≤ Vb := Subgroup.map_mono hPV
  have hPb : IsPGroup r Pb := by
    rintro ⟨x, hx⟩
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.1 hx
    refine ⟨k, ?_⟩
    have h1 := Subgroup.pow_index_mem (W.subgroupOf P) (⟨p, hp⟩ : P)
    have h2 : (W.subgroupOf P).index = r ^ k := hk
    rw [h2, Subgroup.mem_subgroupOf] at h1
    apply Subtype.ext
    simp only [SubgroupClass.coe_pow, Subgroup.coe_one]
    rw [← map_pow, ← MonoidHom.mem_ker, hker]
    simpa using h1
  have hQ : IsPGroup r (Pb.subgroupOf Vb) :=
    hPb.comap_of_injective Vb.subtype Subtype.coe_injective
  have hQi : ¬ r ∣ (Pb.subgroupOf Vb).index := by
    intro h
    apply hidx
    have h3 : (Pb.subgroupOf Vb).index ∣ Pb.index := Subgroup.relIndex_dvd_index_of_le hPbV
    have hkP : f.ker ≤ P := by rw [hker]; exact hWP
    rw [Subgroup.index_map_eq _ hsurj hkP] at h3
    exact h.trans h3
  have hS := Sylow.normalizer_sup_eq_top (hQ.toSylow hQi)
  rw [IsPGroup.toSylow_coe, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hPbV] at hS
  have hc := congrArg (Subgroup.comap f) hS
  rw [← Subgroup.comap_sup_eq _ _ _ hsurj, Subgroup.comap_normalizer_eq_of_surjective _ hsurj,
    Subgroup.comap_map_eq_self (by rw [hker]; exact hWP),
    Subgroup.comap_map_eq_self (by rw [hker]; exact hWP.trans hPV),
    Subgroup.comap_top] at hc
  exact hc

end G
end PadicSections
