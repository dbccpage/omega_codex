import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem coords_unique_of_linearIndependent {ι : Type} [Fintype ι] {w : ι → V} (hw : LinearIndependent K w)
    {c c' : ι → K} (h : ∑ i, c i • w i = ∑ i, c' i • w i) : c = c' := by
  have h0 := Fintype.linearIndependent_iff.1 hw (c - c')
    (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext i
  exact sub_eq_zero.1 (h0 i)

theorem exists_linear_coords_of_le_span {ι : Type} [Fintype ι] {w : ι → V} (hw : LinearIndependent K w)
    (E : Submodule K V) (hE : E ≤ Submodule.span K (Set.range w)) :
    ∃ γ : E →ₗ[K] (ι → K), ∀ e : E, ∑ i, γ e i • w i = e := by
  have h : ∀ e : E, ∃ c : ι → K, ∑ i, c i • w i = e := fun e =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (hE e.2)
  choose c hc using h
  refine ⟨{ toFun := c, map_add' := ?_, map_smul' := ?_ }, hc⟩
  · intro x y
    apply coords_unique_of_linearIndependent hw
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, Submodule.coe_add]
  · intro r x
    apply coords_unique_of_linearIndependent hw
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum, hc,
      Submodule.coe_smul]

theorem exists_bijective_coord_projection {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {ι : Type} [Fintype ι] (γ : E →ₗ[K] (ι → K)) (hγ : Function.Injective γ) :
    ∃ (κ : Type) (_ : Fintype κ) (q : κ → ι),
      Function.Bijective (LinearMap.pi fun t => (LinearMap.proj (q t)).comp γ) := by
  let φ : ι → Module.Dual K E := fun i => (LinearMap.proj i).comp γ
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K φ
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let π : E →ₗ[K] (κ → K) := LinearMap.pi fun t => (LinearMap.proj (a t)).comp γ
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    apply hγ
    rw [map_zero]
    funext i
    have hs : Submodule.span K (Set.range (φ ∘ a)) ≤ LinearMap.ker (Module.Dual.eval K E e) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      simpa [LinearMap.mem_ker, φ, π] using congrFun he t
    have hi : φ i ∈ Submodule.span K (Set.range (φ ∘ a)) :=
      hsp ▸ Submodule.subset_span ⟨i, rfl⟩
    simpa [LinearMap.mem_ker, φ] using hs hi
  have h1 : Fintype.card κ ≤ finrank K E := by
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  have h2 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have heq : finrank K E = finrank K (κ → K) := by
    rw [Module.finrank_fintype_fun_eq_card]; omega
  exact ⟨κ, inferInstance, a, hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
