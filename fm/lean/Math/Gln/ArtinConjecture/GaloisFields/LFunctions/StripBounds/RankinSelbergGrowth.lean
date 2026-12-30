import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.BoundednessTempered
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.IdentityTheorem
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.PolynomialGrowth
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.StripExponentialBound
open ArtinGalois.Par

theorem exists_rankinSelberg_finitePart (hRS : ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFinitePart) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) (η : Fam F) (hf : ArtinGalois.Aut.Sph f.φ)
    (hg : ArtinGalois.Aut.Sph g.φ) (hη : ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r f g η) :
    ∃ (P E : ℂ → ℂ), Differentiable ℂ P ∧ (∃ T : ℝ, ∀ s : ℂ, T ≤ |s.im| → 1 ≤ ‖P s‖) ∧
      ArtinGalois.AutomorphicAnalyticInputs.IsFin η P E ∧ ArtinGalois.AutomorphicAnalyticInputs.FinOrd E := by
  have h := hRS a ε r hL F f g η hf hg hη
  by_cases ht : ∃ y, ArtinGalois.AutomorphicAnalyticInputs.Tw f g y
  · obtain ⟨y, hy⟩ := ht
    obtain ⟨E, hE, hO, -⟩ := h.2 y hy
    refine ⟨fun s => s - 1 - y * Complex.I, E, by fun_prop, ⟨|y| + 1, fun s hs => ?_⟩, hE, hO⟩
    have h1 : |(s - 1 - y * Complex.I).im| ≤ ‖s - 1 - y * Complex.I‖ := Complex.abs_im_le_norm _
    have h2 : (s - 1 - y * Complex.I).im = s.im - y := by simp
    rw [h2] at h1
    have h3 : |s.im| - |y| ≤ |s.im - y| := abs_sub_abs_le_abs_sub _ _
    linarith
  · push Not at ht
    obtain ⟨E, hE, hO, -⟩ := h.1 ht
    exact ⟨fun _ => 1, E, by fun_prop, ⟨0, fun s _ => by simp⟩, hE, hO⟩

theorem growth_of_match (hRS : ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFinitePart) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] {m : ℕ} (f g : Fin m → RamanujanSelberg.Form F) (η : Fin m → Fam F)
    (hfg : ∀ i, ArtinGalois.Aut.Sph (f i).φ ∧ ArtinGalois.Aut.Sph (g i).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (f i) (g i) (η i))
    (SKp : Finset (RamanujanSelberg.Pl F)) (Φ : (v : RamanujanSelberg.Pl F) → (LocalCorrespondence.lf v).W) (hΦ : IsGeometricFrobeniusFamily Φ) (G Ls : ℂ → ℂ)
    (hG : Differentiable ℂ G) (hGL : ∀ u : ℂ, 1 < u.re → G u = Ls u)
    (hM : ∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl F => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        Ls u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))) :
    ∀ a b : ℝ, PolyStrip G a b := by
  have hp := fun i => exists_rankinSelberg_finitePart hRS hL (f i) (g i) (η i) (hfg i).1 (hfg i).2.1 (hfg i).2.2
  choose P E hPd hPT hIF hFO using hp
  choose T hT using hPT
  set H : ℂ → ℂ := fun u => ∏ i, (E i (1 / 2 + u) * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u)) with hH
  set Pf : ℂ → ℂ := fun u => ∏ i, P i (1 / 2 + u) with hPf
  have heq : ∀ u : ℂ, 1 < u.re → Pf u * G u = H u := by
    intro u hu
    obtain ⟨x, hx, hLs⟩ := hM u hu
    have hre : 1 < (1 / 2 + u).re := by simp; linarith
    have hE : ∀ i, E i (1 / 2 + u) = P i (1 / 2 + u) * x i := by
      intro i
      obtain ⟨x', hx', hEx⟩ := (hIF i).2 Φ hΦ (1 / 2 + u) hre
      rw [hEx, hx'.unique (hx i)]
    rw [hGL u hu, hLs, hPf, hH]
    simp only
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hE i]; ring
  have hdP : Differentiable ℂ Pf := by
    rw [hPf]
    exact Differentiable.fun_finsetProd fun i _ => (hPd i).comp (by fun_prop)
  have hdH : Differentiable ℂ H := by
    rw [hH]
    refine Differentiable.fun_finsetProd fun i _ => ?_
    refine Differentiable.mul (((hIF i).1).comp (by fun_prop)) ?_
    exact Differentiable.fun_finsetProd fun v _ =>
      (ArtinGaloisProofs.FunctionalEquationGammaDivision.differentiable_inverseLFactor₂ ((η i).fin v) (Φ v)).comp (by fun_prop)
  have hall := eq_of_re_gt (hdP.mul hG) hdH heq
  intro a b
  refine polyStrip_of_mul hG.continuous (fun u => congrFun hall u) (T₀ := ∑ i, |T i|) ?_ ?_
  · intro u hu
    rw [hPf]; simp only
    rw [norm_prod]
    calc (1 : ℝ) = ∏ _i : Fin m, (1 : ℝ) := by simp
      _ ≤ ∏ i, ‖P i (1 / 2 + u)‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hT i (1 / 2 + u) ?_
        have h1 : T i ≤ ∑ j, |T j| :=
          (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |T j|) (fun j _ => abs_nonneg _)
            (Finset.mem_univ i))
        simpa using h1.trans hu
  · refine polyStrip_prod Finset.univ fun i _ => polyStrip_mul (polyStrip_shift (hFO i) a b) ?_
    refine polyStrip_prod SKp fun v _ => polyStrip_of_bd ?_
    obtain ⟨C, hC⟩ := norm_invLocalFactor_bdd_halfPlane ((η i).fin v) (Φ v) (1 / 2 + a)
    exact ⟨C, fun u hu => hC _ (by simp; linarith)⟩

end ArtinGaloisProofs.StripExponentialBound
