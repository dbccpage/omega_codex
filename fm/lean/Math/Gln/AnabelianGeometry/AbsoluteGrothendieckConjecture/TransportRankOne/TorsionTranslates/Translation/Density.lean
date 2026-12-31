import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.LogarithmsAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TaylorIdentity

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.TransportRankOne MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem Hd_add₂ {h : ℕ} {f g : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) (hg : ConvergesOnOpenPolydisc₂ p g) : ConvergesOnOpenPolydisc₂ p (f + g) :=
  fun r hr => add_mem (hf r hr) (hg r hr)
theorem Hd_mul₂ {h : ℕ} {f g : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) (hg : ConvergesOnOpenPolydisc₂ p g) : ConvergesOnOpenPolydisc₂ p (f * g) :=
  fun r hr => mul_mem (hf r hr) (hg r hr)
theorem Hd_neg₂ {h : ℕ} {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) : ConvergesOnOpenPolydisc₂ p (-f) :=
  fun r hr => neg_mem (hf r hr)
theorem Hd_X {h : ℕ} (j : Fin h) : ConvergesOnOpenPolydisc₂ p (X j : padicComplexPowerSeries p h) := fun r _ => X_mem_tateAlgebraEqualRadius₃ r j

section
variable {h h' : ℕ} (Φ Ψ : padicComplexPowerSeries p h → padicComplexPowerSeries p h')
  (hadd : ∀ f g, ConvergesOnOpenPolydisc₂ p f → ConvergesOnOpenPolydisc₂ p g → Φ (f + g) = Φ f + Φ g ∧ Ψ (f + g) = Ψ f + Ψ g)
  (hmul : ∀ f g, ConvergesOnOpenPolydisc₂ p f → ConvergesOnOpenPolydisc₂ p g → Φ (f * g) = Φ f * Φ g ∧ Ψ (f * g) = Ψ f * Ψ g)
  (hC : ∀ a, Φ (C a) = Ψ (C a)) (hX : ∀ j, Φ (X j) = Ψ (X j))

def convergentAgreementSubring : Subring (padicComplexPowerSeries p h) where
  carrier := {f | ConvergesOnOpenPolydisc₂ p f ∧ Φ f = Ψ f}
  mul_mem' := fun {f g} hf hg => ⟨Hd_mul₂ hf.1 hg.1, by
    rw [(hmul f g hf.1 hg.1).1, (hmul f g hf.1 hg.1).2, hf.2, hg.2]⟩
  one_mem' := ⟨by rw [← map_one C]; exact Hd_C 1, by rw [← map_one C]; exact hC 1⟩
  add_mem' := fun {f g} hf hg => ⟨Hd_add₂ hf.1 hg.1, by
    rw [(hadd f g hf.1 hg.1).1, (hadd f g hf.1 hg.1).2, hf.2, hg.2]⟩
  zero_mem' := ⟨by rw [← map_zero C]; exact Hd_C 0, by rw [← map_zero C]; exact hC 0⟩
  neg_mem' := fun {f} hf => by
    have e : -f = C (-1) * f := by rw [map_neg, map_one, neg_one_mul]
    refine ⟨Hd_neg₂ hf.1, ?_⟩
    rw [e, (hmul _ _ (Hd_C _) hf.1).1, (hmul _ _ (Hd_C _) hf.1).2, hC, hf.2]

theorem mem_agreementLocus {f : padicComplexPowerSeries p h} (h1 : ConvergesOnOpenPolydisc₂ p f) (h2 : Φ f = Ψ f) :
    f ∈ convergentAgreementSubring Φ Ψ hadd hmul hC := by
  show ConvergesOnOpenPolydisc₂ p f ∧ Φ f = Ψ f
  exact ⟨h1, h2⟩

theorem Hd_and_eq_of_mem_agreementLocus {f : padicComplexPowerSeries p h} (hf : f ∈ convergentAgreementSubring Φ Ψ hadd hmul hC) : ConvergesOnOpenPolydisc₂ p f ∧ Φ f = Ψ f := hf

include hX in
theorem sum_monomial_mem_agreementLocus (F : Finset (Fin h →₀ ℕ)) (c : (Fin h →₀ ℕ) → ℂ_[p]) :
    (∑ I ∈ F, monomial I (c I)) ∈ convergentAgreementSubring Φ Ψ hadd hmul hC := by
  refine sum_mem fun I _ => ?_
  rw [monomial_eq_C_mul_prod_X_pow₃]
  exact mul_mem (mem_agreementLocus Φ Ψ hadd hmul hC (Hd_C _) (hC _))
    (prod_mem fun j _ => pow_mem (mem_agreementLocus Φ Ψ hadd hmul hC (Hd_X j) (hX j)) _)

include hadd hmul hC hX in
theorem eq_on_convergent_of_gaussNorm_bounded {r : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p)
    (hb : ∀ f, ConvergesOnOpenPolydisc₂ p f → (Φ f ∈ tateAlgebraEqualRadius ℂ_[p] h' r ∧
        polyradiusGaussNorm (fun _ => r) (Φ f) ≤ polyradiusGaussNorm (fun _ => r) f) ∧
      (Ψ f ∈ tateAlgebraEqualRadius ℂ_[p] h' r ∧ polyradiusGaussNorm (fun _ => r) (Ψ f) ≤ polyradiusGaussNorm (fun _ => r) f))
    {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) : Φ f = Ψ f := by
  have hr0 := rs_pos hr
  ext I
  have hpos : 0 < r ^ multiIndexTotalDegree I := pow_pos hr0 _
  have hsmall : ∀ ε > 0, ‖coeff I (Φ f) - coeff I (Ψ f)‖ * r ^ multiIndexTotalDegree I ≤ ε := by
    intro ε hε
    obtain ⟨F, hF⟩ := exists_gaussNorm_sub_sum_monomial_le (hf r hr) hε
    have hP := Hd_and_eq_of_mem_agreementLocus Φ Ψ hadd hmul hC (sum_monomial_mem_agreementLocus Φ Ψ hadd hmul hC hX F (fun I => coeff I f))
    have hg : ConvergesOnOpenPolydisc₂ p (f - ∑ I ∈ F, monomial I (coeff I f)) := by
      rw [sub_eq_add_neg]; exact Hd_add₂ hf (Hd_neg₂ hP.1)
    have e : f = (f - ∑ I ∈ F, monomial I (coeff I f)) + ∑ I ∈ F, monomial I (coeff I f) := by ring
    have hΦ := (hadd _ _ hg hP.1).1
    have hΨ := (hadd _ _ hg hP.1).2
    rw [← e] at hΦ hΨ
    rw [hΦ, hΨ, hP.2, map_add, map_add, add_sub_add_right_eq_sub]
    obtain ⟨⟨h1, h1g⟩, ⟨h2, h2g⟩⟩ := hb _ hg
    have b1 := (norm_coeff_mul_pow_le_polyradiusGaussNorm₂ h1 I).trans (h1g.trans hF)
    have b2 := (norm_coeff_mul_pow_le_polyradiusGaussNorm₂ h2 I).trans (h2g.trans hF)
    calc ‖coeff I (Φ _) - coeff I (Ψ _)‖ * r ^ multiIndexTotalDegree I
        ≤ max ‖coeff I (Φ (f - ∑ I ∈ F, monomial I (coeff I f)))‖
            ‖coeff I (Ψ (f - ∑ I ∈ F, monomial I (coeff I f)))‖ * r ^ multiIndexTotalDegree I := by
          gcongr
          rw [sub_eq_add_neg, ← norm_neg (coeff I (Ψ _))]
          exact IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ε := by
          rw [max_mul_of_nonneg _ _ hpos.le]
          exact max_le b1 b2
  have h0 : ‖coeff I (Φ f) - coeff I (Ψ f)‖ * r ^ multiIndexTotalDegree I ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε => by simpa using hsmall ε hε
  have h00 : ‖coeff I (Φ f) - coeff I (Ψ f)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (coeff I (Φ f) - coeff I (Ψ f))]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h00)

end

end
end AbsoluteGrothendieck.TransportRankOne.Res
