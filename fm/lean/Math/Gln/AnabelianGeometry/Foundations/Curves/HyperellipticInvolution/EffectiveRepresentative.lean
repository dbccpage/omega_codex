import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DegreeAtLeastTwo

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace EffectiveRepresentative

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem div_inv {f : F} {E : HDiv k F} (h : IsDivOf k F f E) : IsDivOf k F f⁻¹ (-E) := by
  intro V t ht
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

theorem eff [IsAlgClosed k] (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F)
    (h1 : 1 ≤ Module.finrank k (LSp D)) :
    ∃ D' : HDiv k F, 0 ≤ D' ∧ D'.deg = D.deg ∧
      Module.finrank k (LSp D') = Module.finrank k (LSp D) := by
  haveI := (hg.1 D).1
  have hne : LSp D ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨f0, hf0m, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨E0, hE0⟩ := hdiv f0 hf0
  have hin := (K.mem_riemannRochSpace_iff_inL₇ D f0).1 hf0m
  refine ⟨D + E0, ?_, ?_, ?_⟩
  · intro V
    have := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hE0 D).1 hin V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    omega
  · have hp : HDiv.deg E0 = 0 :=
      V.principal_degree_zero_of_riemannRoch V.CBaseT_base K.riemannRoch_by_repartitions k F hF E0 ⟨f0, hf0, hE0⟩
    change degHom k F (D + E0) = degHom k F D
    rw [map_add]
    change HDiv.deg D + HDiv.deg E0 = HDiv.deg D
    rw [hp, add_zero]
  · haveI := (hg.1 (D + E0)).1
    have m1 : ∀ a ∈ LSp D, LinearMap.mulLeft k f0⁻¹ a ∈ LSp (D + E0) := by
      intro a ha
      rw [K.mem_riemannRochSpace_iff_inL₇] at ha ⊢
      have := (K.inL_sub_mul_iff_of_isDivOf f0⁻¹ (-E0) D a (div_inv hE0)).2 ha
      rwa [sub_neg_eq_add] at this
    have m2 : ∀ b ∈ LSp (D + E0), LinearMap.mulLeft k f0 b ∈ LSp D := by
      intro b hb
      rw [K.mem_riemannRochSpace_iff_inL₇] at hb ⊢
      have := (K.inL_sub_mul_iff_of_isDivOf f0 E0 (D + E0) b hE0).2 hb
      rwa [add_sub_cancel_right] at this
    have i1 : Function.Injective ((LinearMap.mulLeft k f0⁻¹).restrict m1) := by
      intro a b h
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact mul_left_cancel₀ (inv_ne_zero hf0) this
    have i2 : Function.Injective ((LinearMap.mulLeft k f0).restrict m2) := by
      intro a b h
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact mul_left_cancel₀ hf0 this
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective i2)
      (LinearMap.finrank_le_finrank_of_injective i1)

end EffectiveRepresentative

end PadicSections.G.Mv
