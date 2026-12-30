import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.FrobeniusSpace

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusSpaceDimension

open FrobeniusVectorSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem lin_dat_bij (Dq : PsiSemilinearData.Dat K p) (hsi : ∀ x, Dq.si x = x ^ p) :
    Function.Bijective (lin (p := p) (fun i : Fin p => Dq.y ^ (i : ℕ))) := by
  have h := Dq.dec
  have he : (fun b : Fin p → K => ∑ i, Dq.si (b i) * Dq.y ^ (i : ℕ)) =
      un ∘ lin (p := p) (fun i : Fin p => Dq.y ^ (i : ℕ)) := by
    funext b; simp only [Function.comp, un_lin_eq_sum_pow_mul, hsi]
  rw [he] at h
  exact ⟨fun a b hab => h.1 (by simp only [Function.comp, hab]),
    fun x => by obtain ⟨b, hb⟩ := h.2 (un x); exact ⟨b, unwrap_injective hb⟩⟩

theorem fd (Dq : PsiSemilinearData.Dat K p) (hsi : ∀ x, Dq.si x = x ^ p) :
    FiniteDimensional K (FrV K p) ∧ Module.finrank K (FrV K p) = p := by
  let e := LinearEquiv.ofBijective _ (lin_dat_bij Dq hsi)
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_fin_fun]

theorem bij_of_inj (Dq : PsiSemilinearData.Dat K p) (hsi : ∀ x, Dq.si x = x ^ p) (f : (Fin p → K) →ₗ[K] FrV K p)
    (hf : Function.Injective f) : Function.Bijective f := by
  obtain ⟨h1, h2⟩ := fd Dq hsi
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h2, Module.finrank_fin_fun])).1 hf⟩

theorem bij_of_inj' (Dq : PsiSemilinearData.Dat K p) (hsi : ∀ x, Dq.si x = x ^ p) (f : FrV K p →ₗ[K] (Fin p → K))
    (hf : Function.Injective f) : Function.Bijective f := by
  obtain ⟨h1, h2⟩ := fd Dq hsi
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h2, Module.finrank_fin_fun])).1 hf⟩

end FrobeniusSpaceDimension
end G
end PadicSections
