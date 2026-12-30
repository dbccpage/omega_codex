import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.IntegralBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet (Mx ex0 muM hh)

theorem realModulus_pos (t : ℝˣ) : 0 < md t.val := by unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _

theorem md_inv_rpow_neg (t : ℝˣ) (σ : ℝ) : md (t⁻¹).val ^ (-σ) = md t.val ^ σ := by
  have e : md (t⁻¹).val = (md t.val)⁻¹ := by unfold md; rw [Units.val_inv_eq_inv_val, norm_inv, inv_pow]
  rw [e, Real.inv_rpow (realModulus_pos t).le, Real.rpow_neg (realModulus_pos t).le, inv_inv]

theorem main : ArchimedeanWhittakerIntegrals.St_gi → JacquetFunctionals.St_hint → ModerateGrowthAlongRealPlace → GodementJacquet.St_ht → EntireKernelIntegralOfFamily := by
  intro hgi hint hlg ht k _ _ _ _ A n τ R Θ K Ψ g ρ _ hs hKd hKc hKb
  obtain ⟨C, r, hC⟩ := hs.mg
  have H := ht k n
  have h0 : ∀ y : G k n, 0 ≤ hh y ^ r := fun y => pow_nonneg (zero_le_one.trans (H.one y).1) r
  have hw : GodementJacquet.LG (jA A τ) (fun y : G k n => ((hh y ^ r : ℝ) : ℂ)) := hlg k A n τ r _
    ⟨Complex.continuous_ofReal.comp (H.cont.pow r), 1, fun y => by rw [Complex.norm_real, Real.norm_of_nonneg (h0 y), one_mul]⟩
  obtain ⟨σ, -, q1, q2, -⟩ := hgi ℝ volume inferInstance n (G k n) (jA A τ) _ hw ρ Ψ g
  have hz : ∀ z : ℂ, |z.re| ≤ R → GodementJacquet.LG (jA A τ) (fun y => Θ y z) := fun z hz => hlg k A n τ r _
    ⟨continuousOn_univ.1 (hs.cont.comp (f := fun y : G k n => (y, z)) (by fun_prop) fun _ _ => hz), C, fun y => hC y z hz⟩
  have hkd : ∀ z : ℂ, |z.re| ≤ R → IsRapidDecayAtZeroAndInfinity (K z) := fun z hz => ⟨hKc z, fun σ => (hKb σ).imp fun _ h => h z hz⟩
  have hm := fun (z : ℂ) (hz' : |z.re| ≤ R) =>
    (hgi ℝ volume inferInstance n (G k n) (jA A τ) _ (hz z hz') ρ Ψ g).choose_spec.2.2.2 (K z) (hkd z hz')
  have hc : ∀ y : G k n, ContinuousOn (Θ y) {z | |z.re| ≤ R} := fun y =>
    hs.cont.comp (f := fun z : ℂ => (y, z)) (by fun_prop) fun _ h => h
  obtain ⟨C1, hC1⟩ := hKb σ
  obtain ⟨C2, hC2⟩ := hKb (-σ)
  exact ⟨side hint n R (fun x => Ψ x.val) (fun x z => Θ (g * jA A τ x) z) (fun x z => K z (dt x)) (fun x => hh (g * jA A τ x) ^ r)
      (fun x => md (dt x).val) ρ σ C C1 (fun x => realModulus_pos _) (fun x => h0 _) q1 (fun z h => (hm z h).1) (fun x => hc _) (fun x => hs.hol _)
      (fun x => hKd _) (fun x z h => hC _ z h) (fun x z h => hC1 z h _),
    side hint n R (fun x => Ψ x.val) (fun x z => Θ (g * jA A τ x⁻¹) z) (fun x z => K z (dt x)⁻¹) (fun x => hh (g * jA A τ x⁻¹) ^ r)
      (fun x => md (dt x).val) ρ σ C C2 (fun x => realModulus_pos _) (fun x => h0 _) q2 (fun z h => (hm z h).2) (fun x => hc _) (fun x => hs.hol _)
      (fun x => hKd _) (fun x z h => hC _ z h) (fun x z h => by rw [← md_inv_rpow_neg]; exact hC2 z h _)⟩

end GeneralLinearForms.Proofs₂.HolomorphicIntegral
