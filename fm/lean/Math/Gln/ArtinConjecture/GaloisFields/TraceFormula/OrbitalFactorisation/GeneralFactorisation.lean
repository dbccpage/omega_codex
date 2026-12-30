import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.BadPlaces
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem factGen_of (hAm : AntiInvariantAdelicFubini) (hCay : Cayley) (hS : IntegralSupportOfNeZero) : FactGen := by
  intro hC k _ _ g n
  obtain ⟨C, c', T₀', hC0, hc'0, hnorm, hmain⟩ := hAm hC k g (QL.Tri (2 * n + 1))
  obtain ⟨Sψ, hψ⟩ := exists_finset_addChar_eq_one_of_integral g
  obtain ⟨S2, hS2⟩ := two_S (k := k)
  let Tb := badV hC g (Sψ ∪ S2)
  let c : (places k).V → ℂ := fun v => if h : (places k).split v then
    c' v * ((cayleyConstant hCay g n v h / ((splitQuotientMeasureScale g v h : ℝ) ^ Fintype.card (QL.Tri (2 * n + 1))) : ℝ) : ℂ) else c' v
  have hgood : ∀ v : (places k).V, v ∉ Tb →
      ‖(2 : v.1.adicCompletion k)‖ = 1 ∧ v.1 ∉ Sψ ∧ conjOf v.1 ∉ Sψ := fun v hvb => by
    obtain ⟨hb1, hb2⟩ := not_mem_of_not_mem_badPlaces hC g _ v hvb
    exact ⟨hS2 _ fun h => hb1 (Finset.mem_union_right _ h), fun h => hb1 (Finset.mem_union_left _ h),
      fun h => hb2 (Finset.mem_union_left _ h)⟩
  refine ⟨C, c, T₀' ∪ Tb, hC0, fun v => ?_, fun D v hv hT hstd => ?_, fun Φa Φ D T hT0 hA hΦ hTest hStd => ?_⟩
  · by_cases h : (places k).split v
    · simp only [c, dif_pos h]
      refine mul_ne_zero (hc'0 v) ?_
      have : 0 < cayleyConstant hCay g n v h / ((splitQuotientMeasureScale g v h : ℝ) ^ Fintype.card (QL.Tri (2 * n + 1))) :=
        div_pos (cayleyConstant_spec hCay g n v h).1 (pow_pos (NNReal.coe_pos.mpr (splitQuotientMeasureScale_pos g v h)) _)
      exact_mod_cast this.ne'
    · simp only [c, dif_neg h]; exact hc'0 v
  · have hv' : v ∉ T₀' := fun h => hv (Finset.mem_union_left _ h)
    have hvb : v ∉ Tb := fun h => hv (Finset.mem_union_right _ h)
    obtain ⟨h2, hvS⟩ := hgood v hvb
    show c v * LocalWhittakerValueAtOne g n D v = 1
    rw [const_mul_localOrbital_eq_const_mul_localIntegral hC hCay g D c' v, localIntegral_standard_eq_indicator hS hC g D v hstd h2 Sψ hψ hvS]
    exact hnorm v hv'
  · have hT' : T₀' ⊆ T := fun v hv => hT0 (Finset.mem_union_left _ hv)
    have hTb : ∀ v ∉ T, ‖(2 : v.1.adicCompletion k)‖ = 1 ∧ v.1 ∉ Sψ ∧ conjOf v.1 ∉ Sψ :=
      fun v hv => hgood v fun h => hv (hT0 (Finset.mem_union_right _ h))
    haveI := sigmaFinite_antiFixed_haarMeasure g
    rw [hZero k g (2 * n + 1) Φ, int_reindex g.μm (2 * n + 1)]
    let f : (QL.Tri (2 * n + 1) → AntiInvariantAdeles g.c) → ℂ := fun b =>
      Φ (g.act 1 (ux fun a => (b a).1)) * ((g.Z (2 * n + 1)).χ (ux fun a => (b a).1) : ℂ)⁻¹
    have hf : ∀ b : QL.Tri (2 * n + 1) → AntiInvariantAdeles g.c, f b = if ∀ v ∉ T, ∀ a, IsIntegralAbovePlace v (b a).1 then
        fI g Φa (fun a => ((b a).1.1, 0)) * ∏ v ∈ T, fv g n D v (fun a => componentAbovePlace v (b a).1) else 0 :=
      fun b => decomp hS hC g D Φa Φ T Sψ hψ hTb hA hΦ hStd (fun a => (b a).1)
        (fun a => (mem_am g.c _).mp (b a).2)
    have hmeasS := fun v (hv : v ∈ T) (h : (places k).split v) => meas_split hC g D v h (hTest v hv)
    have hmeasI := fun v (hv : v ∈ T) (h : ¬ (places k).split v) => meas_inert hC g D v h (hTest v hv)
    have hm := hmain T f (fI g Φa) (fv g n D) hT' hmeasS hmeasI hf
    have hG : ∫ b : QL.Tri (2 * n + 1) → AntiInvariantAdeles g.c, Φ (g.act 1 (uM g (2 * n + 1) fun p => b (eTr (2 * n + 1) p))) *
        ((g.Z (2 * n + 1)).χ (uM g (2 * n + 1) fun p => b (eTr (2 * n + 1) p)) : ℂ)⁻¹ ∂Measure.pi (fun _ => g.μm) =
        ∫ b, f b ∂Measure.pi (fun _ => g.μm) := rfl
    rw [hG, hm]
    have hAI : ArchimedeanIdentityIntegral g (2 * n + 1) Φa = ∫ r : QL.Tri (2 * n + 1) → InfinitePlace k → ℝ, fI g Φa (fun a => iInf (r a)) := by
      unfold ArchimedeanIdentityIntegral
      exact int_reindex (volume : Measure (InfinitePlace k → ℝ)) (2 * n + 1) _
    rw [hAI, mul_assoc, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun v _ => (const_mul_localOrbital_eq_const_mul_localIntegral hC hCay g D c' v).symm

end ArtinGaloisProofs.LocalOrbitalIntegrals
