import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem exists_common_eigenvector₂ {Ω V ι : Type} [Field Ω] [IsAlgClosed Ω] [AddCommGroup V] [Module Ω V]
    (f : ι → V →ₗ[Ω] V) (hc : ∀ a b, (f a).comp (f b) = (f b).comp (f a)) :
    ∀ (n : ℕ) (S : Submodule Ω V), FiniteDimensional Ω S → Module.finrank Ω S = n → S ≠ ⊥ →
      (∀ a, ∀ x ∈ S, f a x ∈ S) → ∃ x ∈ S, x ≠ 0 ∧ ∀ a, ∃ c : Ω, f a x = c • x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hfd hn hne hS
  by_cases hsc : ∀ a, ∃ c : Ω, ∀ x ∈ S, f a x = c • x
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).mp hne
    refine ⟨x, hx, hx0, fun a => ?_⟩
    obtain ⟨c, hc'⟩ := hsc a
    exact ⟨c, hc' x hx⟩
  · push Not at hsc
    obtain ⟨a, ha⟩ := hsc
    have hnt : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨c, hcv⟩ := Module.End.exists_eigenvalue ((f a).restrict (hS a))
    obtain ⟨y, hy⟩ := hcv.exists_hasEigenvector
    set E : Submodule Ω V := S ⊓ LinearMap.ker (f a - c • LinearMap.id) with hE
    have hyE : (y : V) ∈ E := by
      refine ⟨y.2, ?_⟩
      have := hy.apply_eq_smul
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      have h2 := congrArg Subtype.val this
      simpa using h2
    have hy0 : (y : V) ≠ 0 := fun h => hy.2 (Subtype.ext h)
    have hEne : E ≠ ⊥ := (Submodule.ne_bot_iff E).mpr ⟨y, hyE, hy0⟩
    have le_preimage_slice_box : E ≤ S := inf_le_left
    have hElt : E < S := by
      refine lt_of_le_of_ne le_preimage_slice_box fun hES => ?_
      obtain ⟨x, hx, hxne⟩ := ha c
      have : x ∈ E := hES ▸ hx
      have h3 := this.2
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h3
      exact hxne h3
    haveI : FiniteDimensional Ω E := Submodule.finiteDimensional_of_le le_preimage_slice_box
    have hlt : Module.finrank Ω E < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hElt
    obtain ⟨x, hxE, hx0, hx⟩ := ih _ hlt E inferInstance rfl hEne (fun b x hx => by
      refine ⟨hS b x hx.1, ?_⟩
      have h4 := hx.2
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h4 ⊢
      have h5 := LinearMap.congr_fun (hc a b) x
      simp only [LinearMap.comp_apply] at h5
      rw [h5, h4, map_smul])
    exact ⟨x, le_preimage_slice_box hxE, hx0, hx⟩

end PadicSections.G.Mv
