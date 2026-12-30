import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.GroupRingAction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial Classical

variable (X : FrobeniusLevelData)

theorem galoisSumAction_invariant_mul [Fintype X.LevelGaloisGroup] {n : ℕ} (i : X.DeP → Fin n → X.Wk) (t b : X.A)
    (ht : ∀ de : X.LevelGaloisGroup, X.act de t = t) (c : Fin n) :
    X.galoisSumAction i (t * b) c = t * X.galoisSumAction i b c := by
  rw [galoisSumAction_apply, galoisSumAction_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  by_cases h : δ ∈ X.DeP
  · rw [dif_pos h, dif_pos h, map_mul, ht, mul_assoc]
  · rw [dif_neg h, dif_neg h, mul_zero]

theorem galoisSumAction_eq_sum_filter [Fintype X.LevelGaloisGroup] {n : ℕ} (i : X.DeP → Fin n → X.Wk) (F : X.LevelGaloisGroup → Fin n → X.Wk)
    (hF : ∀ δ (h : δ ∈ X.DeP) c, i ⟨δ, h⟩ c = F δ c) (b : X.A) (c : Fin n) :
    X.galoisSumAction i b c = ∑ δ ∈ Finset.univ.filter (· ∈ X.DeP), X.act δ b * algebraMap X.Wk X.A (F δ c) := by
  rw [galoisSumAction_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  by_cases h : δ ∈ X.DeP
  · rw [dif_pos h, if_pos h, hF δ h c]
  · rw [dif_neg h, if_neg h]

theorem exists_Dy_mul_mem_closure_of_mem_polynomialSaturation (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] (n0 : ℕ) (x0 : Fin X.t → ℕ) (hG : X.Good n0 x0)
    {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M)
    (Vs : Set (Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.Wk))
    (hsupp : ∀ v ∈ Vs, ∀ i j, v i ≠ 0 → v j ≠ 0 →
      X.ConjugateUnitInv hX x0 n i = X.ConjugateUnitInv hX x0 n j)
    (hVs : X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM) = Submodule.span (X.LocalizationAtP hX)
      ((fun v k => algebraMap X.Wk (X.LocalizationAtP hX) (v k)) '' Vs))
    (m : Fin n → X.A) (hm : m ∈ X.PolynomialSaturation M hM) :
    ∃ D : Polynomial X.Wk, X.NzP D ∧
      (fun c => X.EvalAtCoordinate D * m c) ∈ AddSubmonoid.closure {z | ∃ i : X.DeP → Fin n → X.Wk,
        (∀ a, ∃ D' : Polynomial X.Wk, X.NzP D' ∧ (fun c => X.EvalAtCoordinate D' * X.galoisSumAction i a c) ∈ M) ∧
        ∃ a, z = X.galoisSumAction i a} := by
  set H := Finset.univ.filter (· ∈ X.DeP) with hH
  obtain ⟨b0, hb0⟩ := exists_localized_trace_eq_one X hX H ⟨1, by simp [H, one_mem_scaling_subgroup]⟩
    (fun δ hδ γ hγ => by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hδ hγ ⊢
      exact scalingGalois_mul_mem X δ γ hδ hγ)
    (fun δ hδ => by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      exact scalingGalois_inv_mem X δ hδ)
  have hvm : X.GaloisOrbitVector hX m ∈ Submodule.span (X.LocalizationAtP hX)
      ((fun v k => algebraMap X.Wk (X.LocalizationAtP hX) (v k)) '' Vs) := by
    rw [← hVs]
    exact Submodule.subset_span ⟨m, hm, rfl⟩
  obtain ⟨r, f, gg, hsum⟩ := (Submodule.mem_span_set' (R := X.LocalizationAtP hX)).mp hvm
  have hgg : ∀ l, ∃ v ∈ Vs, (fun k => algebraMap X.Wk (X.LocalizationAtP hX) (v k)) = gg l :=
    fun l => (gg l).2
  choose v hvV hvv using hgg
  set i : Fin r → X.DeP → Fin n → X.Wk :=
    fun l δ c => v l ((X.ProdIndexEquiv n).symm ((δ : X.LevelGaloisGroup)⁻¹, c)) with hi
  have hI : ∀ l a, ∃ D' : Polynomial X.Wk, X.NzP D' ∧
      (fun c => X.EvalAtCoordinate D' * X.galoisSumAction (i l) a c) ∈ M := by
    intro l a
    have hv : (fun k => algebraMap X.Wk (X.LocalizationAtP hX) (v l k)) ∈
        X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM) := by
      rw [hVs]
      exact Submodule.subset_span ⟨v l, hvV l, rfl⟩
    exact galoisSumAction_mem_polynomialSaturation X hX n0 x0 hG M hM (v l) hv (hsupp _ (hvV l)) a
  have h1 : ∀ δ c, algebraMap X.A (X.LocalizationAtP hX) (X.act δ (m c)) =
      ∑ l, f l * algebraMap X.Wk (X.LocalizationAtP hX) (v l ((X.ProdIndexEquiv n).symm (δ, c))) := by
    intro δ c
    have := congrFun hsum ((X.ProdIndexEquiv n).symm (δ, c))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hvv, GaloisOrbitVector,
      Equiv.apply_symm_apply] at this
    exact this.symm
  have key : ∀ c, algebraMap X.A (X.LocalizationAtP hX) (m c) = ∑ l, ∑ δ ∈ H,
      X.LocalizedGaloisAction hX δ (b0 * f l) *
        algebraMap X.Wk (X.LocalizationAtP hX) (v l ((X.ProdIndexEquiv n).symm (δ⁻¹, c))) := by
    intro c
    have h2 : ∀ δ : X.LevelGaloisGroup, algebraMap X.A (X.LocalizationAtP hX) (m c) = ∑ l, X.LocalizedGaloisAction hX δ (f l) *
        algebraMap X.Wk (X.LocalizationAtP hX) (v l ((X.ProdIndexEquiv n).symm (δ⁻¹, c))) := by
      intro δ
      have e0 : algebraMap X.A (X.LocalizationAtP hX) (m c) =
          X.LocalizedGaloisAction hX δ (algebraMap X.A (X.LocalizationAtP hX) (X.act δ⁻¹ (m c))) := by
        rw [localizedGaloisAction_alg, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          AlgEquiv.one_apply]
      rw [e0, h1, map_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [map_mul, localizedGaloisAction_algebraMap_Wk]
    calc algebraMap X.A (X.LocalizationAtP hX) (m c)
        = ∑ δ ∈ H, X.LocalizedGaloisAction hX δ b0 * algebraMap X.A (X.LocalizationAtP hX) (m c) := by
          rw [← Finset.sum_mul, hb0, one_mul]
      _ = ∑ δ ∈ H, X.LocalizedGaloisAction hX δ b0 * ∑ l, X.LocalizedGaloisAction hX δ (f l) *
            algebraMap X.Wk (X.LocalizationAtP hX) (v l ((X.ProdIndexEquiv n).symm (δ⁻¹, c))) := by
          refine Finset.sum_congr rfl (fun δ _ => ?_)
          rw [← h2 δ]
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun δ _ => ?_))
          rw [map_mul]
          ring
  obtain ⟨τ, β, hτS, hτ, hβ⟩ := exists_invariant_common_denominator X hX (fun l => b0 * f l)
  have e2 : ∀ c, τ * m c = ∑ l, X.galoisSumAction (i l) (β l) c := by
    intro c
    apply algebraMap_localizationAtP_injective X hX
    rw [map_mul, key c, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [galoisSumAction_eq_sum_filter X (i l) (fun δ c => v l ((X.ProdIndexEquiv n).symm (δ⁻¹, c)))
      (fun δ h c => rfl), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    have ht : X.LocalizedGaloisAction hX δ (algebraMap X.A (X.LocalizationAtP hX) τ) =
        algebraMap X.A (X.LocalizationAtP hX) τ := by rw [localizedGaloisAction_alg, hτ]
    rw [← mul_assoc, ← ht, ← map_mul, hβ l, localizedGaloisAction_alg, map_mul,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨Q, P, hQ, hP, hQP⟩ := exists_primitive_mul_invariant_eq_evalAtCoordinate X hX τ hτ hτS
  refine ⟨P, hP, ?_⟩
  have e3 : (fun c => X.EvalAtCoordinate P * m c) = ∑ l, X.galoisSumAction (i l) (X.EvalAtCoordinate Q * β l) := by
    funext c
    rw [Finset.sum_apply, ← hQP, mul_assoc, e2 c, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [galoisSumAction_invariant_mul X (i l) _ _ (fun de => act_Dy_eq_Dy X hX de Q)]
  rw [e3]
  exact AddSubmonoid.sum_mem _ (fun l _ => AddSubmonoid.subset_closure ⟨i l, hI l, _, rfl⟩)

end FrobeniusLevelData
end Hzk
end G
end PadicSections
