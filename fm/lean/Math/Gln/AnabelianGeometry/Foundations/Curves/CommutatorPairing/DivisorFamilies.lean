import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.Statement

noncomputable section

namespace PadicSections
namespace G
namespace DivisorFamilyProducts

open B V K UnramifiedGaloisCover

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem isDivOf_mul {f g : F'} {D E : HDiv k F'} (hf : IsDivOf k F' f D) (hg : IsDivOf k F' g E) :
    IsDivOf k F' (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv {f : F'} {D : HDiv k F'} (hf : IsDivOf k F' f D) : IsDivOf k F' f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem fam_mul {M M' : HDiv k F'} {h h' : (F' ≃ₐ[F] F') → F'} (hM : IsFam M h)
    (hM' : IsFam M' h') : IsFam (M + M') (h * h') := by
  intro σ
  refine ⟨mul_ne_zero (hM σ).1 (hM' σ).1, ?_⟩
  have e : HDiv.push (ConstantPreservingAut₄ σ) (M + M') - (M + M') =
      (HDiv.push (ConstantPreservingAut₄ σ) M - M) + (HDiv.push (ConstantPreservingAut₄ σ) M' - M') := by
    rw [map_add]; abel
  rw [e]
  exact isDivOf_mul (hM σ).2 (hM' σ).2

theorem fam_inv {M : HDiv k F'} {h : (F' ≃ₐ[F] F') → F'} (hM : IsFam M h) : IsFam (-M) h⁻¹ := by
  intro σ
  refine ⟨inv_ne_zero (hM σ).1, ?_⟩
  have e : HDiv.push (ConstantPreservingAut₄ σ) (-M) - -M = -(HDiv.push (ConstantPreservingAut₄ σ) M - M) := by
    rw [map_neg]; abel
  rw [e]
  exact isDivOf_inv (hM σ).2

theorem omega_mul (h h' : (F' ≃ₐ[F] F') → F') (σ τ : F' ≃ₐ[F] F') :
    omega (h * h') σ τ = omega h σ τ * omega h' σ τ := by
  simp only [omega, Pi.mul_apply, map_mul]
  ring

theorem omega_inv (h : (F' ≃ₐ[F] F') → F') (σ τ : F' ≃ₐ[F] F') :
    omega h⁻¹ σ τ = (omega h σ τ)⁻¹ := by
  simp only [omega, Pi.inv_apply, map_inv₀]
  field_simp

theorem commutatorMultiplicative_holds : CommutatorMultiplicative := by
  intro k F F' _ _ _ _ _ _ _ _ _ _ _ _ M M' h h' hM hM'
  exact ⟨fam_mul hM hM', omega_mul h h'⟩

theorem fam_sum {ι : Type} (s : Finset ι) (M : ι → HDiv k F') (h : ι → (F' ≃ₐ[F] F') → F')
    (hM : ∀ i ∈ s, IsFam (M i) (h i)) :
    IsFam (∑ i ∈ s, M i) (∏ i ∈ s, h i) ∧
      ∀ σ τ, omega (∏ i ∈ s, h i) σ τ = ∏ i ∈ s, omega (h i) σ τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun σ => ⟨by simp, ?_⟩, fun σ τ => ?_⟩
    · simp only [Finset.sum_empty, map_zero, sub_zero]
      intro V t ht
      simp
    · simp [omega]
  | insert a s ha ih =>
    have hM' : ∀ i ∈ s, IsFam (M i) (h i) := fun i hi => hM i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih1, ih2⟩ := ih hM'
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨fam_mul (hM a (Finset.mem_insert_self a s)) ih1, fun σ τ => ?_⟩
    rw [omega_mul, ih2, Finset.prod_insert ha]

end DivisorFamilyProducts
end G
end PadicSections
