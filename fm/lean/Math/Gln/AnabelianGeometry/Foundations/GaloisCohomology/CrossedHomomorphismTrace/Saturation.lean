import Mathlib

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace SaturatedRange

variable {O M N : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  [AddCommGroup N] [Module O N]

def saturatedRange₂ (δ : N →ₗ[O] M) : Submodule O M where
  carrier := {z | ∃ m : O, m ≠ 0 ∧ m • z ∈ LinearMap.range δ}
  add_mem' := by
    rintro a b ⟨m1, h1, ha⟩ ⟨m2, h2, hb⟩
    refine ⟨m1 * m2, mul_ne_zero h1 h2, ?_⟩
    have e : (m1 * m2) • (a + b) = m2 • (m1 • a) + m1 • (m2 • b) := by
      rw [smul_add, mul_smul, mul_smul, smul_comm m1 m2 a]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c a ⟨m, hm, ha⟩
    refine ⟨m, hm, ?_⟩
    rw [smul_comm]
    exact Submodule.smul_mem _ c ha

theorem apply_mem_saturatedRange (δ : N →ₗ[O] M) (v : N) : δ v ∈ saturatedRange₂ δ :=
  ⟨1, one_ne_zero, by simp⟩

theorem isTorsionFree_quotient_saturatedRange (δ : N →ₗ[O] M) : Module.IsTorsionFree O (M ⧸ saturatedRange₂ δ) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r q hq
  induction q using Submodule.Quotient.induction_on with
  | H z =>
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨m, hm, h⟩ := hq
    exact ⟨m * r, mul_ne_zero hm hr, by rwa [mul_smul]⟩

theorem map_mem_saturatedRange (δ : N →ₗ[O] M) (f : M →ₗ[O] M) (g : N →ₗ[O] N)
    (hfg : ∀ v, f (δ v) = δ (g v)) : ∀ z ∈ saturatedRange₂ δ, f z ∈ saturatedRange₂ δ := by
  rintro z ⟨m, hm, v, hv⟩
  exact ⟨m, hm, g v, by rw [← hfg, hv, map_smul]⟩

theorem exists_smul_saturatedRange_mem_range [IsNoetherian O M] (δ : N →ₗ[O] M) :
    ∃ n : O, n ≠ 0 ∧ ∀ z ∈ saturatedRange₂ δ, ∃ v, δ v = n • z := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (saturatedRange₂ δ)
  have hsub : ∀ x ∈ s, x ∈ saturatedRange₂ δ := fun x hx => hs ▸ Submodule.subset_span hx
  let mf : M → O := fun x => if h : x ∈ saturatedRange₂ δ then Classical.choose h else 1
  have hmf : ∀ x ∈ s, mf x ≠ 0 ∧ mf x • x ∈ LinearMap.range δ := by
    intro x hx
    have h := hsub x hx
    simp only [mf, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨∏ x ∈ s, mf x, Finset.prod_ne_zero_iff.2 fun x hx => (hmf x hx).1, ?_⟩
  have hle : saturatedRange₂ δ ≤ (LinearMap.range δ).comap
      ((∏ x ∈ s, mf x) • LinearMap.id : M →ₗ[O] M) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← Finset.mul_prod_erase s mf hx, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (hmf x hx).2
  intro z hz
  obtain ⟨v, hv⟩ := hle hz
  exact ⟨v, by simpa using hv⟩

end SaturatedRange
end G
end PadicSections
