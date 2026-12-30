import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_h2_h2g_atEveryPrime : openSubgroupFormScaledByCyclotomicAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL W hW g' a' b' hS'
  classical
  have hc : ∀ σ : H0, Continuous (ρ σ) := fun σ =>
    hGal.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  have hSF := hL.2.2.2.2.1
  obtain ⟨g0, a, b, hSab, y, hy0, hyF⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_good_all p (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p))
    (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) hGal.2.2.1 hSF W hW
  obtain ⟨H1, hH1o, hH1H0, hH1K, -⟩ := hGal.2.2.2.2.2 W hW
  obtain ⟨l0, m0, hl0, hm0, h01⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hSF
  obtain ⟨u, hu⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F W g0 g' a b a' b' hSab hS'.2.1
  refine ⟨H1, hH1o, hH1H0, hH1K, fun σ hσ l l' hl hl' => ?_⟩
  have hkeep : ∀ x : W, ρ σ (x : F) ∈ W := fun x => (hH1K σ hσ x).2 x.2
  let f : W →* W := MonoidHom.codRestrict ((ρ σ).toMonoidHom.comp W.subtype) W (fun x => hkeep x)
  have hrelf : (List.ofFn fun i => f (a i) * f (b i) * (f (a i))⁻¹ * (f (b i))⁻¹).prod = 1 := by
    have h1 := congrArg f hSab.2.1
    rw [map_one, map_list_prod, List.map_ofFn] at h1
    have e : (⇑f ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) =
        fun i => f (a i) * f (b i) * (f (a i))⁻¹ * (f (b i))⁻¹ := by
      funext i
      simp only [Function.comp_apply, map_mul, map_inv]
    rw [e] at h1
    exact h1
  obtain ⟨z, hz⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F W g0 g0 a b (fun i => f (a i)) (fun i => f (b i))
    hSab hrelf
  have hcompW : ∀ {m : F → ℤ_[p]}, IsHom p W m → IsHom p W (fun x => m (ρ σ x)) := by
    intro m hm
    refine ⟨hm.1.comp (hc σ).continuousOn (fun x hx => (hH1K σ hσ x).2 hx), fun x hx y hy => ?_⟩
    simp only [map_mul]
    exact hm.2 _ ((hH1K σ hσ x).2 hx) _ ((hH1K σ hσ y).2 hy)
  have hzom : ∀ m m', IsHom p W m → IsHom p W m' →
      om p a b (fun x => m (ρ σ x)) (fun x => m' (ρ σ x)) = z * om p a b m m' :=
    fun m m' hm hm' => hz m m' hm hm'
  have hzχ : z = ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) := by
    have e1 := hzom l0 m0 (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p hl0) (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p hm0)
    rw [hyF _ _ (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p (hc σ) hl0) (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p (hc σ) hm0),
      intersection_form_action_eq_cyclotomic_mul p ρ hL σ hl0 hm0, hyF _ _ hl0 hm0, h01] at e1
    have e2 : z * y = ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * y := by
      linear_combination -e1
    exact mul_right_cancel₀ hy0 e2
  rw [hu _ _ (hcompW hl) (hcompW hl'), hzom l l' hl hl', hu l l' hl hl', hzχ]
  ring

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
