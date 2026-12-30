import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Filter Topology

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem eventually_apply_eq_of_krull_tendsto [Algebra.IsIntegral K L] {ι : Type} {F : Filter ι} {g : ι → L ≃ₐ[K] L}
    {g₀ : L ≃ₐ[K] L} (h : Tendsto g F (𝓝 g₀)) (x : L) : ∀ᶠ i in F, g i x = g₀ x := by
  have h1 : Tendsto (fun i => g₀⁻¹ * g i) F (𝓝 1) := by
    have : Tendsto (fun i => g₀⁻¹ * g i) F (𝓝 (g₀⁻¹ * g₀)) :=
      tendsto_const_nhds.mul h
    rwa [inv_mul_cancel] at this
  have hO := stabilizer_isOpen_of_isIntegral (K := K) x
  have hmem : (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)) ∈ 𝓝 1 :=
    hO.mem_nhds (MulAction.stabilizer (L ≃ₐ[K] L) x).one_mem
  filter_upwards [h1 hmem] with i hi
  have hi' : (g₀⁻¹ * g i) • x = x := hi
  have : g₀⁻¹ (g i x) = x := hi'
  calc g i x = g₀ (g₀⁻¹ (g i x)) := (AlgEquiv.apply_symm_apply g₀ _).symm
    _ = g₀ x := by rw [this]

theorem krull_tendsto_of_eventually_apply_eq {ι : Type} {F : Filter ι} {σ : ι → L ≃ₐ[K] L} {σ₀ : L ≃ₐ[K] L}
    (h : ∀ x, ∀ᶠ i in F, σ i x = σ₀ x) : Tendsto σ F (𝓝 σ₀) := by
  have h1 : Tendsto (fun i => σ₀⁻¹ * σ i) F (𝓝 1) := by
    intro s hs
    obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K L s).1 hs
    let b := Module.finBasis K E
    have hb : ∀ᶠ i in F, ∀ j, σ i (b j : L) = σ₀ (b j : L) :=
      Filter.eventually_all.2 (fun j => h _)
    rw [Filter.mem_map]
    filter_upwards [hb] with i hi
    show σ₀⁻¹ * σ i ∈ s
    apply hsub
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hlin : ((σ₀⁻¹ * σ i).toLinearMap ∘ₗ E.val.toLinearMap) = E.val.toLinearMap := by
      apply b.ext
      intro j
      show σ₀⁻¹ (σ i (b j : L)) = (b j : L)
      rw [hi j]; exact AlgEquiv.symm_apply_apply σ₀ _
    have := congrArg (fun f => f ⟨y, hy⟩) hlin
    exact this
  have h2 : Tendsto (fun i => σ₀ * (σ₀⁻¹ * σ i)) F (𝓝 (σ₀ * 1)) := tendsto_const_nhds.mul h1
  simpa using h2

end FamCut
end G
end PadicSections
