import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.SylowConjugacy

namespace PadicSections
namespace G

theorem zpow_conj_mem_of_conj_mem {Γ : Type} [Group Γ] (P : Subgroup Γ) (y : Γ)
    (hyN : ∀ g ∈ P, y * g * y⁻¹ ∈ P ∧ y⁻¹ * g * y ∈ P) :
    ∀ j : ℤ, ∀ g ∈ P, y ^ j * g * (y ^ j)⁻¹ ∈ P := by
  intro j
  induction j using Int.induction_on with
  | zero => intro g hg; simpa using hg
  | succ i ih =>
      intro g hg
      have e : y ^ ((i : ℤ) + 1) * g * (y ^ ((i : ℤ) + 1))⁻¹ =
          y ^ (i : ℤ) * (y * g * y⁻¹) * (y ^ (i : ℤ))⁻¹ := by group
      rw [e]; exact ih _ (hyN g hg).1
  | pred i ih =>
      intro g hg
      have e : y ^ (-(i : ℤ) - 1) * g * (y ^ (-(i : ℤ) - 1))⁻¹ =
          y ^ (-(i : ℤ)) * (y⁻¹ * g * y) * (y ^ (-(i : ℤ)))⁻¹ := by group
      rw [e]; exact ih _ (hyN g hg).2

theorem sylow_exists_conj_eq_of_normalized_pGroup {Γ : Type} [Group Γ] [Finite Γ] {p r : ℕ} [hp : Fact p.Prime]
    [hr : Fact r.Prime] (hpr : p ≠ r) (P : Subgroup Γ) (hP : ∀ g ∈ P, ∃ m : ℕ, g ^ (p ^ m) = 1)
    (x y : Γ) (hyN : ∀ g ∈ P, y * g * y⁻¹ ∈ P ∧ y⁻¹ * g * y ∈ P)
    {a b : ℕ} (hx : x ^ (r ^ a) = 1) (hy : y ^ (r ^ b) = 1) (hxy : x * y⁻¹ ∈ P) :
    ∃ u ∈ P, u⁻¹ * x * u = y := by
  have hc := zpow_conj_mem_of_conj_mem P y hyN
  let H : Subgroup Γ :=
    { carrier := {g | ∃ q ∈ P, ∃ j : ℤ, g = q * y ^ j}
      one_mem' := ⟨1, P.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro g1 g2 ⟨q1, hq1, i, rfl⟩ ⟨q2, hq2, j, rfl⟩
        refine ⟨q1 * (y ^ i * q2 * (y ^ i)⁻¹), P.mul_mem hq1 (hc i q2 hq2), i + j, ?_⟩
        rw [zpow_add]; group
      inv_mem' := by
        rintro g ⟨q, hq, j, rfl⟩
        refine ⟨y ^ (-j) * q⁻¹ * (y ^ (-j))⁻¹, hc (-j) _ (P.inv_mem hq), -j, ?_⟩
        group }
  have hyH : y ∈ H := ⟨1, P.one_mem, 1, by simp⟩
  have hxH : x ∈ H := ⟨x * y⁻¹, hxy, 1, by simp⟩
  have hPn : (P.subgroupOf H).Normal := by
    refine ⟨fun n hn h => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨q, hq, j, hj⟩ := h.2
    have e : ((h * n * h⁻¹ : H) : Γ) = q * (y ^ j * (n : Γ) * (y ^ j)⁻¹) * q⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hj]; group
    rw [e]
    exact P.mul_mem (P.mul_mem hq (hc j _ hn)) (P.inv_mem hq)
  have hPp : IsPGroup p (P.subgroupOf H) := by
    rintro ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hg
    obtain ⟨m, hm⟩ := hP _ hg
    exact ⟨m, Subtype.ext (Subtype.ext (by simpa using hm))⟩
  have hgen : ∀ g : H, ∃ q ∈ P.subgroupOf H, ∃ j : ℤ, g = q * (⟨y, hyH⟩ : H) ^ j := by
    rintro ⟨g, q, hq, j, rfl⟩
    have hqH : q ∈ H := ⟨q, hq, 0, by simp⟩
    refine ⟨⟨q, hqH⟩, by rw [Subgroup.mem_subgroupOf]; exact hq, j, ?_⟩
    apply Subtype.ext; simp
  obtain ⟨u, hu, hux⟩ := sylow_exists_conj_eq_of_normal_pGroup hpr (P.subgroupOf H) hPn hPp ⟨x, hxH⟩ ⟨y, hyH⟩ hgen
    (a := a) (b := b) (Subtype.ext (by simpa using hx)) (Subtype.ext (by simpa using hy))
    (by rw [Subgroup.mem_subgroupOf]; simpa using hxy)
  refine ⟨u, by rwa [Subgroup.mem_subgroupOf] at hu, ?_⟩
  simpa using congrArg Subtype.val hux

end G
end PadicSections
