import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.GammaMeasurable
import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedGamma.RankinSelbergGamma
import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedGamma.Measurability
import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedGamma.DualWeilDeligne
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix Polynomial
open scoped Classical
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGaloisProofs.UnramifiedGammaFactor₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability.uGamSt2_holds : ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability.UGamSt2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability.UGamSt2
  intro hL hG hNG k _ _ w N hN ψ t hψ hT Ω _ e hS he τ W hW D r σ s
  have he0 : ∀ o i, e o i ≠ 0 := fun o i h => by have := he o i; rw [h, norm_zero] at this; exact zero_ne_one this
  by_cases hgen : σ.Generic
  swap
  · exact measurable_const' fun o o' => hNG _ D N r (τ o) (τ o') σ hgen s
  by_cases hrN : r ≤ N
  swap
  · exact measurable_const' fun o o' => rankinSelbergGamma_eq_of_lt D (τ o) (τ o') σ (by omega) s
  obtain ⟨a, ε, rr, hI⟩ := hL.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 (LocalCorrespondence.lf w)).2.2
  obtain ⟨c₀, e', f, hc⟩ := hG a ε rr hI (LocalCorrespondence.lf w) D r σ hgen
  set V := rr (LocalCorrespondence.lf w) r σ with hV
  obtain ⟨p, hp⟩ := detOn_poly (V.ρ Φ) V.inertiaInvariantsKerMonodromy (((LocalCorrespondence.lf w).q : ℂ) ^ (-s))
  obtain ⟨p', hp'⟩ := detOn_poly ((dualWeilDeligne₄ V).ρ Φ) (dualWeilDeligne₄ V).inertiaInvariantsKerMonodromy (((LocalCorrespondence.lf w).q : ℂ) ^ (-(1 - s)))
  have key : ∀ o, rankinSelbergGamma D (τ o) σ s = c₀ ^ N * (∏ i, (e o i - 0)) ^ e' * ((LocalCorrespondence.lf w).q : ℂ) ^ (((N : ℤ) * f : ℤ) * s) *
      (∏ i, p.eval (e o i)) / ∏ i, p'.eval (e o i)⁻¹ := by
    intro o
    have hcard : (Finset.univ.val.map (e o)).card = N := by simp
    have hnz : ∀ u ∈ Finset.univ.val.map (e o), u ≠ 0 := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hu
      exact he0 o i
    have hps : psum (Finset.univ.val.map (e o)) = fun m => ∑ i, e o i ^ m := by
      funext j
      simp only [psum, Multiset.map_map]
      rfl
    have h := hc N (τ o) (Finset.univ.val.map (e o)) hrN hcard hnz ((hW o).2.2.2.2 a ε rr hI) (hps ▸ (hW o).2.2.2.1)
    rw [h.2.1 Φ hΦ (dualWeilDeligne₄ V) (isDual_dualWeilDeligne₂ V) s, h.1 s]
    have h1 : frobeniusDetProduct V Φ (Finset.univ.val.map (e o)) s = ∏ i, p.eval (e o i) := by
      rw [frobeniusDetProduct, Multiset.map_map]
      exact Finset.prod_congr rfl fun i _ => hp _ (he0 o i)
    have h2 : dualFrobeniusDetProduct (dualWeilDeligne₄ V) Φ (Finset.univ.val.map (e o)) s = ∏ i, p'.eval (e o i)⁻¹ := by
      rw [dualFrobeniusDetProduct, Multiset.map_map]
      exact Finset.prod_congr rfl fun i _ => hp' _ (inv_ne_zero (he0 o i))
    have h3 : (Finset.univ.val.map (e o)).prod = ∏ i, (e o i - 0) := by
      simp only [sub_zero]; rfl
    rw [h1, h2, h3]
  simp_rw [key]
  exact ((((measurable_const.mul ((meas_prod_sub e hS 0).pow_const e')).mul measurable_const).mul
    (meas_prod_eval e hS p)).div (meas_prod_eval_inv e hS he0 p'))
