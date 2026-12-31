import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenvectorStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CommonEigenvector
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Orthogonality

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem map_pow_of_map_mul {G Ω : Type} [Monoid G] [Field Ω] (c : G → Ω) (hc : ∀ a b, c (a * b) = c a * c b)
    (h1 : c 1 = 1) (g : G) (m : ℕ) : c (g ^ m) = c g ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ, hc, ih, pow_succ]

theorem exists_eq_character_pow_of_ker {Ω G : Type} [Field Ω] [CommGroup G] [Fintype G] (χ : G →* Ωˣ) (c : G → Ω)
    (hc : ∀ a b, c (a * b) = c a * c b) (hker : ∀ g, χ g = 1 → c g = 1) :
    ∃ b : ℕ, ∀ g, c g = ((χ g : Ωˣ) : Ω) ^ b := by
  have h1 : c 1 = 1 := hker 1 (map_one χ)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨g₀, hg₀⟩ := u.2
  have hou : orderOf (χ g₀) = orderOf u := by rw [hg₀, Subgroup.orderOf_coe]
  have hζ : IsPrimitiveRoot ((χ g₀ : Ωˣ) : Ω) (orderOf u) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hou]; exact IsPrimitiveRoot.orderOf _
  have hμ : c g₀ ^ orderOf u = 1 := by
    rw [← map_pow_of_map_mul c hc h1]
    apply hker
    rw [map_pow, ← hou, pow_orderOf_eq_one]
  haveI : NeZero (orderOf u) := ⟨(orderOf_pos u).ne'⟩
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one hμ
  refine ⟨b, fun g => ?_⟩
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hu ⟨χ g, g, rfl⟩)
  have hm' : χ g₀ ^ m = χ g := by
    have := congrArg Subtype.val hm
    simpa [hg₀] using this
  have hk : χ ((g₀ ^ m)⁻¹ * g) = 1 := by rw [map_mul, map_inv, map_pow, hm', inv_mul_cancel]
  have hcg : c g = c (g₀ ^ m) := by
    have := hc (g₀ ^ m) ((g₀ ^ m)⁻¹ * g)
    rw [mul_inv_cancel_left, hker _ hk, mul_one] at this
    exact this
  rw [hcg, map_pow_of_map_mul c hc h1, ← hb, ← pow_mul, mul_comm, pow_mul, ← hm', Units.val_pow_eq_pow_val]

end PadicSections.G.Mv
