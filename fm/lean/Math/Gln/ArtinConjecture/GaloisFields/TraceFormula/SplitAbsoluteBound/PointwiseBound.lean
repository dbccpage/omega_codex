import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitAbsoluteBound.RealBounds
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitAbsoluteBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem nn_eq (z : ℂ) : (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]

def supNormBox (K : Type) [Norm K] (ι : Type) (R : ℝ) : Set (ι → K) := {f | ∀ t, ‖f t‖ ≤ R}

theorem measurableSet_supNormBox {G : Glob F k} (Q : QS G) (ι : Type) [Fintype ι] (R : ℝ) : MeasurableSet (supNormBox Q.x.K ι R) := by
  have : BorelSpace Q.x.K := ⟨rfl⟩
  have : supNormBox Q.x.K ι R = Set.univ.pi fun _ => {a | ‖a‖ ≤ R} := by ext; simp [supNormBox]
  rw [this]
  exact MeasurableSet.univ_pi fun _ => measurableSet_le continuous_norm.measurable measurable_const

def aa {r' : ℕ} (μ₁ μ₂ : Fin (r' + 1) → ℤ) : ℕ := ∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs

def gg (γ' : ℝ) (κ β a : ℕ) : ℝ≥0∞ := ENNReal.ofReal (γ' ^ (κ * a + β + 1))

def PBs {G : Glob F k} (Q : QS G) (m r' : ℕ) (R : ℝ) :
    Set ((QL.TA (m + 1) (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) :=
  supNormBox Q.x.K _ R ×ˢ ((supNormBox Q.x.K _ R ×ˢ supNormBox Q.x.K _ R) ×ˢ (supNormBox Q.x.K _ R ×ˢ supNormBox Q.x.K _ R))

def PowerVolumeProduct (qc : ℝ) (g : ℝ≥0∞) (cA cB cZ : ℕ) : ℝ≥0∞ := (ENNReal.ofReal qc * g) ^ cA * ((g ^ cB * g ^ cZ) * (g ^ cB * g ^ cZ))

set_option synthInstance.maxHeartbeats 400000 in
theorem volume_product_box_bound {G : Glob F k} (Q : QS G) (m r' : ℕ) (R : ℝ) (g : ℝ≥0∞) (hR : Q.D.dx {a | ‖a‖ ≤ R} ≤ g) :
    Q.SplitOrbitalMeasure (m + 1) (r' + 1) (PBs Q m r' R) ≤ PowerVolumeProduct (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) g
      (Fintype.card (QL.TA (m + 1) (r' + 1))) (Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)))
      (Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1))) := by
  have := Q.D.haar
  have : SigmaFinite Q.D.dx := inferInstance
  have : SigmaFinite Q.splitQuotientMeasure := SMul.sigmaFinite (μ := Q.D.dx) (Real.toNNReal _)
  rw [QS.SplitOrbitalMeasure, PBs, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, PowerVolumeProduct]
  have hq : Q.splitQuotientMeasure {a | ‖a‖ ≤ R} ≤ ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) * g := by
    rw [QS.splitQuotientMeasure, Measure.smul_apply, smul_eq_mul]; gcongr
  gcongr
  · exact pi_box _ R _ hq
  all_goals exact pi_box _ R _ hR

def Gd (m r' c₁ c₂ β : ℕ) (μ₁ μ₂ : Fin (r' + 1) → ℤ) : Prop :=
  (∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ₁ j - (c₁ : ℤ) ≤ μ₁ i) ∧
  (∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ₂ j - (c₂ : ℤ) ≤ μ₂ i) ∧
  ∑ i, μ₁ i - ∑ i, μ₂ i ≤ (m + 1 : ℤ) * μ₁ (Fin.last r') + β ∧
  ∑ i, μ₂ i - ∑ i, μ₁ i ≤ (m + 1 : ℤ) * μ₂ (Fin.last r') + β

def PointwiseMajorant {G : Glob F k} (Q : QS G) (m r' κ β : ℕ) (B C₁ C₂ γ' σ : ℝ) (μ₁ μ₂ : Fin (r' + 1) → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Q.x.q : ℝ) ^ ((r' + 1) * aa μ₁ μ₂)) *
  (ENNReal.ofReal B * PowerVolumeProduct (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) (gg γ' κ β (aa μ₁ μ₂))
      (Fintype.card (QL.TA (m + 1) (r' + 1))) (Fintype.card (QL.UpperTriangularTailIndex (m + 1) (r' + 1)))
      (Fintype.card (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1)))) *
  ENNReal.ofReal (C₁ * ((Q.x.q : ℝ) ^ (2 * (r' + 1))) ^ ∑ i, (μ₁ i).natAbs) *
  ENNReal.ofReal (C₂ * ((Q.x.q : ℝ) ^ (2 * (r' + 1))) ^ ∑ i, (μ₂ i).natAbs) *
  ENNReal.ofReal ((Q.x.q : ℝ) ^ (-(((∑ i, μ₁ i + ∑ i, μ₂ i : ℤ)) : ℝ) * σ))

theorem pt {G : Glob F k} (Q : QS G) (m r' κ β c₁ c₂ : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ) (B C₁ C₂ γ' σ : ℝ)
    (hσd : σ = s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2) (hσ0 : 0 ≤ σ) (hB : ∀ s, ‖Φ s‖ ≤ B)
    (hball : ∀ j : ℕ, Q.D.dx {a : Q.x.K | ‖a‖ ≤ (Q.x.q : ℝ) ^ j} ≤ ENNReal.ofReal (γ' ^ (j + 1)))
    (hg₁ : (∀ (μ : Fin (r' + 1) → ℤ) (k₁ : RamanujanSelberg.KO Q.x.v (r' + 1)),
      (LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ i).val) * k₁.1.val) ≠ 0 → ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - (c₁ : ℤ) ≤ μ i) ∧
      ‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ i).val) * k₁.1.val)‖ ≤ C₁ * (((Q.x.q : ℝ)) ^ (2 * (r' + 1))) ^ ∑ i, (μ i).natAbs)) (hg₂ : (∀ (μ : Fin (r' + 1) → ℤ) (k₁ : RamanujanSelberg.KO Q.x.v (r' + 1)),
      (LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ i).val) * k₁.1.val) ≠ 0 → ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - (c₂ : ℤ) ≤ μ i) ∧
      ‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ i).val) * k₁.1.val)‖ ≤ C₂ * (((Q.x.q : ℝ)) ^ (2 * (r' + 1))) ^ ∑ i, (μ i).natAbs))
    (hS : ∀ (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (μ₁ μ₂ : Fin (r' + 1) → ℤ) (k₁ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1))
    (p : (QL.TA (m + 1) (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))),
    Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
      (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p ≠ 0 →
    ∑ i, μ₁ i - ∑ i, μ₂ i ≤ (m + 1 : ℤ) * μ₁ (Fin.last r') + β ∧
    ∑ i, μ₂ i - ∑ i, μ₁ i ≤ (m + 1 : ℤ) * μ₂ (Fin.last r') + β ∧
    let R : ℝ := (Q.x.q : ℝ) ^ (κ * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs) + β)
    (∀ i, ‖z.1 i‖ ≤ R ∧ ‖z.2 i‖ ≤ R) ∧ (∀ t, ‖p.1 t‖ ≤ R) ∧ (∀ t, ‖p.2.1.1 t‖ ≤ R) ∧ (∀ t, ‖p.2.1.2 t‖ ≤ R) ∧
      (∀ t, ‖p.2.2.1 t‖ ≤ R) ∧ (∀ t, ‖p.2.2.2 t‖ ≤ R))
    (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (μ₁ μ₂ : Fin (r' + 1) → ℤ) :
    (∫⁻ k₁ : RamanujanSelberg.KO Q.x.v (r' + 1), ∫⁻ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1), (‖(∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₁ i)) * ∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₂ i)‖₊ : ENNReal) *
          (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal)
            ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val)‖₊ : ENNReal) * (‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val)‖₊ : ENNReal) *
          ENNReal.ofReal ((‖(diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val).det‖ * ‖(diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val).det‖) ^ (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2)) ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1)) ≤
      (supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) ×ˢ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β))).indicator
        (fun _ => if Gd m r' c₁ c₂ β μ₁ μ₂ then Q.D.dk (r' + 1) Set.univ * Q.D.dk (r' + 1) Set.univ *
          PointwiseMajorant Q m r' κ β B C₁ C₂ γ' σ μ₁ μ₂ else 0) z := by
  by_cases hex : ∃ (k₁ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1)) (p : _), Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p ≠ 0
  · obtain ⟨ka, kb, pa, hne⟩ := hex
    obtain ⟨c1, c2, hz1, -⟩ := hS z μ₁ μ₂ ka kb pa hne
    by_cases hw : (∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ₁ j - (c₁ : ℤ) ≤ μ₁ i) ∧
        (∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ₂ j - (c₂ : ℤ) ≤ μ₂ i)
    · have hG : Gd m r' c₁ c₂ β μ₁ μ₂ := ⟨hw.1, hw.2, c1, c2⟩
      have hz : z ∈ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) ×ˢ supNormBox Q.x.K (Fin (r' + 1)) ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) :=
        ⟨fun i => (hz1 i).1, fun i => (hz1 i).2⟩
      rw [Set.indicator_of_mem hz, if_pos hG]
      have key : ∀ k₁ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1), (‖(∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₁ i)) * ∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₂ i)‖₊ : ENNReal) *
          (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal)
            ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val)‖₊ : ENNReal) * (‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val)‖₊ : ENNReal) *
          ENNReal.ofReal ((‖(diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val).det‖ * ‖(diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val).det‖) ^ (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2)) ≤ PointwiseMajorant Q m r' κ β B C₁ C₂ γ' σ μ₁ μ₂ := by
        intro k₁ k₂
        have hq := q_gt Q.x
        have hq1 : 1 ≤ Q.x.q := by exact_mod_cast hq.le
        unfold PointwiseMajorant
        refine mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ ?_) ?_) ?_) ?_
        · rw [nn_eq]; exact ENNReal.ofReal_le_ofReal (mod_le _ hq1 r' μ₁ μ₂)
        · calc (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal) ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1))
              ≤ ∫⁻ p, (PBs Q m r' ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β))).indicator (fun _ => ENNReal.ofReal B) p ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) := by
                refine lintegral_mono fun p => ?_
                by_cases hp : Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p = 0
                · rw [hp, nnnorm_zero, ENNReal.coe_zero]; exact bot_le
                · obtain ⟨-, -, hR⟩ := hS z μ₁ μ₂ k₁ k₂ p hp
                  have hmem : p ∈ PBs Q m r' ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β)) :=
                    ⟨hR.2.1, ⟨hR.2.2.1, hR.2.2.2.1⟩, ⟨hR.2.2.2.2.1, hR.2.2.2.2.2⟩⟩
                  rw [Set.indicator_of_mem hmem, nn_eq]
                  exact ENNReal.ofReal_le_ofReal (norm_splitOrbitalIntegrand_le Q _ _ _ B (fun s => hB _) _ _ p)
            _ ≤ ENNReal.ofReal B * Q.SplitOrbitalMeasure (m + 1) (r' + 1) (PBs Q m r' ((Q.x.q : ℝ) ^ (κ * aa μ₁ μ₂ + β))) := lintegral_indicator_const_le _ _
            _ ≤ _ := by
                gcongr
                exact volume_product_box_bound Q m r' _ _ (hball _)
        · rw [nn_eq]; exact ENNReal.ofReal_le_ofReal (hg₁ μ₁ k₁).2
        · rw [nn_eq]; exact ENNReal.ofReal_le_ofReal (hg₂ μ₂ k₂).2
        · refine ENNReal.ofReal_le_ofReal ?_
          rw [← hσd]
          have hq0 : (0 : ℝ) < Q.x.q := by linarith
          calc _ ≤ ((Q.x.q : ℝ) ^ (-∑ i, μ₁ i) * (Q.x.q : ℝ) ^ (-∑ i, μ₂ i)) ^ σ :=
                Real.rpow_le_rpow (by positivity)
                  (mul_le_mul (norm_det Q.D μ₁ k₁) (norm_det Q.D μ₂ k₂) (norm_nonneg _) (by positivity)) hσ0
            _ = _ := by
                rw [← zpow_add₀ hq0.ne', ← Real.rpow_intCast, ← Real.rpow_mul hq0.le]
                push_cast; ring_nf
      calc _ ≤ ∫⁻ k₁ : RamanujanSelberg.KO Q.x.v (r' + 1), ∫⁻ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1), PointwiseMajorant Q m r' κ β B C₁ C₂ γ' σ μ₁ μ₂
            ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) := lintegral_mono fun k₁ => lintegral_mono fun k₂ => key k₁ k₂
        _ = _ := by rw [lintegral_const, lintegral_const]; ring
    · have h0 : ∀ (k₁ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1)),
          (‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val)‖₊ : ENNReal) *
            (‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val)‖₊ : ENNReal) = 0 := by
        intro k₁ k₂
        rw [not_and_or] at hw
        rcases hw with hw | hw
        · have : LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) = 0 := by
            by_contra hc; exact hw ((hg₁ μ₁ k₁).1 hc)
          rw [this, nnnorm_zero, ENNReal.coe_zero, zero_mul]
        · have : LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) = 0 := by
            by_contra hc; exact hw ((hg₂ μ₂ k₂).1 hc)
          rw [this, nnnorm_zero, ENNReal.coe_zero, mul_zero]
      have : ∀ (k₁ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1)), (‖(∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₁ i)) * ∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₂ i)‖₊ : ENNReal) *
          (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal)
            ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val)‖₊ : ENNReal) * (‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val)‖₊ : ENNReal) *
          ENNReal.ofReal ((‖(diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val).det‖ * ‖(diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val).det‖) ^ (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2)) = 0 := by
        intro k₁ k₂
        rw [mul_assoc _ (‖LocalCorrespondence.ev W₁ _‖₊ : ENNReal), h0, mul_zero, zero_mul]
      simp only [this, lintegral_zero]
      exact bot_le
  · push Not at hex
    have h0 : ∀ (k₁ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1)), (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal)
          ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) = 0 := by
      intro k₁ k₂
      have : ∀ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal) = 0 := fun p => by
        rw [hex k₁ k₂ p, nnnorm_zero, ENNReal.coe_zero]
      exact (lintegral_congr this).trans lintegral_zero
    simp only [h0, mul_zero, zero_mul, lintegral_zero]
    exact bot_le

end ArtinGaloisProofs.SplitAbsoluteBound
