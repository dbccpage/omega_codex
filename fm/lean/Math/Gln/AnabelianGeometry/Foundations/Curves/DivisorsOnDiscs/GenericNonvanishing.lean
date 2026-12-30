import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.DegreeOnDisc
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

theorem exists_forall_linearForm_ne_zero {K V ι : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (ℓ : ι → V →ₗ[K] K) (s : Finset ι) (hℓ : ∀ k ∈ s, ∃ v, ℓ k v ≠ 0) :
    ∃ v, ∀ k ∈ s, ℓ k v ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k0 s hk0 ih =>
    obtain ⟨v0, hv0⟩ := ih (fun k hk => hℓ k (Finset.mem_insert_of_mem hk))
    obtain ⟨g, hg⟩ := hℓ k0 (Finset.mem_insert_self _ _)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert k0 s).image (fun k => -(ℓ k v0) / ℓ k g))
    refine ⟨v0 + t • g, fun k hk => ?_⟩
    intro h0
    rw [map_add, map_smul, smul_eq_mul] at h0
    have hg0 : ℓ k g ≠ 0 := by
      intro hz
      rw [hz, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.1 hk with rfl | hk'
      · exact hg hz
      · exact hv0 k hk' h0
    apply ht
    refine Finset.mem_image.2 ⟨k, hk, ?_⟩
    rw [div_eq_iff hg0]
    linear_combination -h0
end PadicSections.G.LocalCurveModels
