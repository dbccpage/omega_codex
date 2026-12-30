import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.Defs
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO

open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

section gen
open ArtinGaloisProofs.SplitLatticeFubini
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ}
variable {Z P : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
variable (ν : Measure Z) [SFinite ν] (π : Measure P) [SFinite π]
variable (B : Z → x.G r → x.G r → P → ℂ) (W₁ W₂ : x.G r → ℂ) (ψz : Z → ℂ) (c : ℂ)

def WeightedIwasawaIntegrand (w : Z × (IwasawaIndex x r × IwasawaIndex x r)) : ℂ :=
  dl w.2.1 * dl w.2.2 * g3 π B W₁ W₂ ψz c w.1 (ptG D w.2.1.1 w.2.1.2) (ptG D w.2.2.1 w.2.2.2)

theorem dl_eq_wt (i : IwasawaIndex x r) : dl i = wt x i.1 := rfl

theorem weightedIwasawaIntegrand_eq (w : Z × (IwasawaIndex x r × IwasawaIndex x r)) : WeightedIwasawaIntegrand D π B W₁ W₂ ψz c w =
    wt x w.2.1.1 * wt x w.2.2.1 * g3 π B W₁ W₂ ψz c w.1 (ptG D w.2.1.1 w.2.1.2) (ptG D w.2.2.1 w.2.2.2) := by
  unfold WeightedIwasawaIntegrand
  rw [dl_eq_wt, dl_eq_wt]

theorem lint_νI [SFinite (D.dk r)] (f : IwasawaIndex x r → ℝ≥0∞) : ∫⁻ i, f i ∂νI D r ≤ ∑' μ, ∫⁻ k, f (μ, k) ∂D.dk r := by
  have h := lintegral_prod_le (μ := (Measure.count : Measure (Fin r → ℤ))) (ν := D.dk r)
    (f : (Fin r → ℤ) × RamanujanSelberg.KO x.v r → ℝ≥0∞)
  rw [lintegral_count] at h
  exact h

theorem measurable_weightedIwasawaIntegrand (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hψ : Continuous ψz) :
    Measurable (WeightedIwasawaIntegrand D π B W₁ W₂ ψz c) := by
  have hFg : Measurable (fun q : ((Fin r → ℤ) × (Fin r → ℤ)) × (Z × (RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r)) =>
      wt x q.1.1 * wt x q.1.2 * g3 π B W₁ W₂ ψz c q.2.1 (ptG D q.1.1 q.2.2.1) (ptG D q.1.2 q.2.2.2)) :=
    measurable_from_prod_countable_right fun m => by
      show Measurable fun y : Z × (RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r) =>
        wt x m.1 * wt x m.2 * g3 π B W₁ W₂ ψz c y.1 (ptG D m.1 y.2.1) (ptG D m.2 y.2.2)
      exact measurable_const.mul
        (measurable_integrand_comp_iwasawaPoint D π B W₁ W₂ ψz c hB hW₁ hW₂ hψ m.1 m.2 measurable_fst measurable_snd.fst measurable_snd.snd)
  have he : Measurable (fun w : Z × (IwasawaIndex x r × IwasawaIndex x r) =>
      (((w.2.1.1, w.2.2.1), (w.1, (w.2.1.2, w.2.2.2))) :
        ((Fin r → ℤ) × (Fin r → ℤ)) × (Z × (RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r)))) := by
    have a1 : Measurable fun w : Z × (IwasawaIndex x r × IwasawaIndex x r) => w.2.1 := measurable_snd.fst
    have a2 : Measurable fun w : Z × (IwasawaIndex x r × IwasawaIndex x r) => w.2.2 := measurable_snd.snd
    have b1 : Measurable fun i : IwasawaIndex x r => i.1 := measurable_fst (α := Fin r → ℤ) (β := RamanujanSelberg.KO x.v r)
    have b2 : Measurable fun i : IwasawaIndex x r => i.2 := measurable_snd (α := Fin r → ℤ) (β := RamanujanSelberg.KO x.v r)
    exact ((b1.comp a1).prodMk (b1.comp a2)).prodMk (measurable_fst.prodMk ((b2.comp a1).prodMk (b2.comp a2)))
  have e : WeightedIwasawaIntegrand D π B W₁ W₂ ψz c = (fun q : ((Fin r → ℤ) × (Fin r → ℤ)) × (Z × (RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r)) =>
      wt x q.1.1 * wt x q.1.2 * g3 π B W₁ W₂ ψz c q.2.1 (ptG D q.1.1 q.2.2.1) (ptG D q.1.2 q.2.2.2)) ∘
      (fun w : Z × (IwasawaIndex x r × IwasawaIndex x r) => (((w.2.1.1, w.2.2.1), (w.1, (w.2.1.2, w.2.2.2))) :
        ((Fin r → ℤ) × (Fin r → ℤ)) × (Z × (RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r)))) := funext fun w => weightedIwasawaIntegrand_eq D π B W₁ W₂ ψz c w
  rw [e]
  exact hFg.comp he

theorem integrable_weightedIwasawaIntegrand (hB : Continuous fun q : Z × x.G r × x.G r × P => B q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hψ : Continuous ψz) (hψ1 : ∀ z, ‖ψz z‖ = 1) [SFinite (D.dk r)]
    (hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν < ⊤) :
    Integrable (WeightedIwasawaIntegrand D π B W₁ W₂ ψz c) (ν.prod ((νI D r).prod (νI D r))) := by
  refine ⟨(measurable_weightedIwasawaIntegrand D π B W₁ W₂ ψz c hB hW₁ hW₂ hψ).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have mE : ∀ (z : Z) (μ₁ μ₂ : Fin r → ℤ), Measurable fun k₁ : RamanujanSelberg.KO x.v r =>
      ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r := fun z μ₁ μ₂ =>
    (measurable_iteratedBoundIntegrand_comp D π B W₁ W₂ c hB hW₁ hW₂ μ₁ μ₂ (T := RamanujanSelberg.KO x.v r × RamanujanSelberg.KO x.v r) (zf := fun _ => z) (f₁ := Prod.fst)
      (f₂ := Prod.snd) measurable_const measurable_fst measurable_snd).lintegral_prod_right'
  have pt_le : ∀ z μ₁ k₁ μ₂ k₂, ‖WeightedIwasawaIntegrand D π B W₁ W₂ ψz c (z, ((μ₁, k₁), (μ₂, k₂)))‖ₑ ≤ IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ := by
    intro z μ₁ k₁ μ₂ k₂
    rw [weightedIwasawaIntegrand_eq, enorm_mul, enorm_mul]
    exact enorm_le_iteratedBoundIntegrand D π B W₁ W₂ ψz c hψ1 z μ₁ k₁ μ₂ k₂
  calc ∫⁻ w, ‖WeightedIwasawaIntegrand D π B W₁ W₂ ψz c w‖ₑ ∂(ν.prod ((νI D r).prod (νI D r)))
      ≤ ∫⁻ z, ∫⁻ i, ‖WeightedIwasawaIntegrand D π B W₁ W₂ ψz c (z, i)‖ₑ ∂((νI D r).prod (νI D r)) ∂ν := lintegral_prod_le _
    _ ≤ ∫⁻ z, ∑' μ₁, ∫⁻ k₁, ∑' μ₂, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν := by
      refine lintegral_mono fun z => ?_
      refine (lintegral_prod_le _).trans ?_
      refine (lintegral_mono fun i₁ => lint_νI D _).trans ?_
      refine (lint_νI D _).trans ?_
      exact ENNReal.tsum_le_tsum fun μ₁ => lintegral_mono fun k₁ => ENNReal.tsum_le_tsum fun μ₂ =>
        lintegral_mono fun k₂ => pt_le z μ₁ k₁ μ₂ k₂
    _ = ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand D π B W₁ W₂ c z μ₁ k₁ μ₂ k₂ ∂D.dk r ∂D.dk r ∂ν := by
      refine lintegral_congr fun z => tsum_congr fun μ₁ => ?_
      exact lintegral_tsum fun μ₂ => (mE z μ₁ μ₂).aemeasurable
    _ < ⊤ := hN

end gen


variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem integrable_unfoldedIwasawaIntegrand (Q : QS G) (m r' : ℕ) (hmr : 2 * (r' + 1) < m + 1) (hK : IsCompactMeasureNormalized Q.D) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)} {W₁ W₂ : Q.x.G (r' + 1) → ℂ} (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹)
    (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) (s : ℂ) (hB : UnfoldingAbsoluteIntegral Q m r' Φ W₁ W₂ s < ⊤) :
    Integrable (UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s) (μR Q (r' + 1)) := by
  open ArtinGaloisProofs.SplitLatticeFubini in
  have hr : r' + 1 ≤ m + 1 := by omega
  have := sFinite_om Q (m + 1) (r' + 1)
  have := sFinite_zm Q r'
  have := pt_borel Q (m + 1) (r' + 1)
  have : IsFiniteMeasure (Q.D.dk (r' + 1)) := ⟨by rw [hK]; exact ENNReal.ofReal_lt_top⟩
  set c : ℂ := s - ρc (m + 1) (r' + 1) with hc
  have hcre : c.re = s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2 := by
    rw [hc, ρc]; simp
  have hBc : Continuous fun q : TT Q (m + 1) r' => translatedOrbitalIntegrand Q (m + 1) r' Φ q.2.1.val q.2.2.1.val q.1 q.2.2.2 :=
    continuous_orbitalIntegrand Q (m + 1) r' hr Φ hΦ.1
  have hW₁c := continuous_of_mem_whittaker σ₁ Q.D.ψ⁻¹ W₁ hW₁
  have hW₂c := continuous_of_mem_whittaker σ₂ Q.D.ψ W₂ hW₂
  have hψ := continuous_pairChar Q r'
  have hψ1 := norm_pairChar Q r'
  have hN : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1))
      (fun z (a₁ a₂ : Q.x.G (r' + 1)) p => translatedOrbitalIntegrand Q (m + 1) r' Φ a₁.val a₂.val z p) W₁ W₂ c z μ₁ k₁ μ₂ k₂
      ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) ∂(zm Q r') < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hB
    refine lintegral_congr fun z => tsum_congr fun μ₁ => tsum_congr fun μ₂ => lintegral_congr fun k₁ =>
      lintegral_congr fun k₂ => ?_
    simp only [IteratedBoundIntegrand, hcre]
    erw [ev_pt' Q.D W₁ μ₁ k₁, ev_pt' Q.D W₂ μ₂ k₂]
    rfl
  have hI := integrable_weightedIwasawaIntegrand Q.D (zm Q r') (om Q (m + 1) (r' + 1))
    (fun z (a₁ a₂ : Q.x.G (r' + 1)) p => translatedOrbitalIntegrand Q (m + 1) r' Φ a₁.val a₂.val z p) W₁ W₂ (lastCoordinateWeightCharacter Q) c
    hBc hW₁c hW₂c hψ hψ1 hN
  have e : UnfoldedIwasawaIntegrand Q (m + 1) r' Φ W₁ W₂ s = WeightedIwasawaIntegrand Q.D (om Q (m + 1) (r' + 1))
      (fun z (a₁ a₂ : Q.x.G (r' + 1)) p => translatedOrbitalIntegrand Q (m + 1) r' Φ a₁.val a₂.val z p) W₁ W₂ (lastCoordinateWeightCharacter Q) c := by
    funext w
    have a1 : TranslatedOrbitalIntegral Q (m + 1) r' Φ w.1 (IwasawaMatrix Q.D w.2.1) (IwasawaMatrix Q.D w.2.2) = ∫ p, translatedOrbitalIntegrand Q (m + 1) r' Φ
        (ptG Q.D w.2.1.1 w.2.1.2).val (ptG Q.D w.2.2.1 w.2.2.2).val w.1 p ∂om Q (m + 1) (r' + 1) := rfl
    have a2 : ee (IwasawaMatrix Q.D w.2.1) (IwasawaMatrix Q.D w.2.2) = ‖(ptG Q.D w.2.1.1 w.2.1.2).val.det‖ * ‖(ptG Q.D w.2.2.1 w.2.2.2).val.det‖ := rfl
    have a3 : ψz Q r' w.1 = lastCoordinateWeightCharacter Q w.1 := rfl
    have a5 : ev W₁ (IwasawaMatrix Q.D w.2.1) = W₁ (ptG Q.D w.2.1.1 w.2.1.2) := ev_pt' Q.D W₁ _ _
    have a6 : ev W₂ (IwasawaMatrix Q.D w.2.2) = W₂ (ptG Q.D w.2.2.1 w.2.2.2) := ev_pt' Q.D W₂ _ _
    unfold UnfoldedIwasawaIntegrand WeightedIwasawaIntegrand g3
    rw [a1, a2, a3, a5, a6, ← hc]
    ring
  rw [e]
  exact hI

end ArtinGaloisProofs.SplitUnfoldingIwasawa
