import Mathlib

namespace PadicSections
namespace G

theorem map_mul_mul_inv_eq_of_additive_on_subgroup {G : Type} [Group G] (N : Subgroup G) [N.Normal] {r : ℕ}
    (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (a : G) (ha : a ∈ N) (b : G) (hb : b ∈ N) : be (a * b * a⁻¹) = be b := by
  have h1 : be 1 = 0 := by
    have := hbe 1 N.one_mem 1 N.one_mem
    simp at this
    exact this
  have hinv : be a + be a⁻¹ = 0 := by
    rw [← hbe a ha a⁻¹ (N.inv_mem ha)]; simp [h1]
  rw [hbe (a * b) (N.mul_mem ha hb) a⁻¹ (N.inv_mem ha), hbe a ha b hb]
  linear_combination hinv

theorem map_conj_mul_eq_of_additive_on_normal {G : Type} [Group G] (N : Subgroup G) [N.Normal] {r : ℕ}
    (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (x : G) (hx : x ∈ N) (g n : G) (hn : n ∈ N) :
    be ((g * n) * x * (g * n)⁻¹) = be (g * x * g⁻¹) := by
  have e : (g * n) * x * (g * n)⁻¹ = (g * n * g⁻¹) * (g * x * g⁻¹) * (g * n * g⁻¹)⁻¹ := by group
  rw [e]
  exact map_mul_mul_inv_eq_of_additive_on_subgroup N be hbe _ (Subgroup.Normal.conj_mem inferInstance n hn g) _
    (Subgroup.Normal.conj_mem inferInstance x hx g)

theorem finsum_quotient_character_conj_eq {G : Type} [Group G] (N : Subgroup G) [N.Normal] {r : ℕ}
    (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) (ζ : ℂ)
    (x : G) (hx : x ∈ N) (c : G) :
    ∑ᶠ ga : G ⧸ N, ζ ^ (be (ga.out * (c * x * c⁻¹) * ga.out⁻¹)).val =
      ∑ᶠ ga : G ⧸ N, ζ ^ (be (ga.out * x * ga.out⁻¹)).val := by
  have key : ∀ ga : G ⧸ N, be (ga.out * (c * x * c⁻¹) * ga.out⁻¹) =
      be ((ga * (QuotientGroup.mk c : G ⧸ N)).out * x * (ga * (QuotientGroup.mk c : G ⧸ N)).out⁻¹) := by
    intro ga
    have hq : (QuotientGroup.mk (ga.out * c) : G ⧸ N) = ga * (QuotientGroup.mk c : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    have hmem : (ga.out * c)⁻¹ * (ga * (QuotientGroup.mk c : G ⧸ N)).out ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', hq]
    obtain ⟨n, hn, hn'⟩ : ∃ n ∈ N, (ga * (QuotientGroup.mk c : G ⧸ N)).out = ga.out * c * n :=
      ⟨_, hmem, by group⟩
    rw [hn', map_conj_mul_eq_of_additive_on_normal N be hbe x hx (ga.out * c) n hn]
    congr 1; group
  simp_rw [key]
  exact finsum_comp_equiv (Equiv.mulRight (QuotientGroup.mk c : G ⧸ N))
    (f := fun ga : G ⧸ N => ζ ^ (be (ga.out * x * ga.out⁻¹)).val)

end G
end PadicSections
